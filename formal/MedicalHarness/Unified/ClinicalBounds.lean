import MedicalHarness.Unified.Irredundance
import MedicalHarness.Unified.Safety
import MedicalHarness.Unified.TrialEvidence

/-! 先对同一批人补表，再判断目标有多少种答案。抽样覆盖率另作条件，
    不能把置信区间内的所有数当作相容的原始记录。 -/
namespace MedicalHarness.Unified.ClinicalBounds

section Bounds
variable {X A Y Ω Θ : Type}

/-- 完整资料上的输出集合逐点取并集，保留至少有一张相容表支持的每个取值。 -/
def envelope (T : X → Prop) (p : X → A) (C : X → Θ → Prop) (a : A) (t : Θ) :=
  ∃ x, T x ∧ p x = a ∧ C x t

theorem point (T : X → Prop) (p : X → A) (q : X → Y) :
    envelope T p (fun x y => q x = y) = Core.answers T p q := rfl

/-- 任意从公开值出发的集合若须包含所有相容表给出的集合，恰须包含这个并集。 -/
theorem least (T : X → Prop) (p : X → A) (C : X → Θ → Prop) (B : A → Θ → Prop) :
    (∀ a t, envelope T p C a t → B a t) ↔ ∀ x, T x → ∀ t, C x t → B (p x) t := by
  constructor
  · exact fun h x tx t c => h _ _ ⟨x,tx,rfl,c⟩
  · rintro h _ t ⟨x,tx,rfl,c⟩
    exact h x tx t c

/-- small 可取“在指定抽样机制下概率不超过 α”。不要求不同补表之间独立。
    覆盖成立需每次实际完整资料都在 T 内，原方法也已有该覆盖保证。 -/
theorem coverage (T : X → Prop) (p : X → A) (C : X → Θ → Prop)
    (sample : Ω → X) (truth : Θ) (small : (Ω → Prop) → Prop)
    (down : ∀ a b, (∀ w, a w → b w) → small b → small a)
    (admissible : ∀ w, T (sample w))
    (valid : small (fun w => ¬C (sample w) truth)) :
    small (fun w => ¬envelope T p C (p (sample w)) truth) := by
  apply down _ _ _ valid
  exact fun w miss hit => miss ⟨_,admissible w,rfl,hit⟩

/-- 给定公开记录。只要求端点可达，中间允许有空隙。 -/
def sharp (T : X → Prop) (p : X → A) (q : X → Int) (a : A) (l h : Int) :=
  Core.answers T p q a l ∧ Core.answers T p q a h ∧
  ∀ t, Core.answers T p q a t → l ≤ t ∧ t ≤ h

theorem sharp_iff {T : X → Prop} {p : X → A} {q : X → Int} {a : A} {l h : Int}
    (ok : sharp T p q a l h) (t : Int) :
    ((∃ u, ∀ v, Core.answers T p q a v ↔ v = u) ↔ l = h) ∧
    ((∀ v, Core.answers T p q a v → v > t) ↔ l > t) ∧
    ((∀ v, Core.answers T p q a v → v ≤ t) ↔ h ≤ t) := by
  refine ⟨⟨?_,?_⟩,⟨fun f => f _ ok.1,?_⟩,⟨fun f => f _ ok.2.1,?_⟩⟩
  · rintro ⟨u,s⟩
    exact ((s l).mp ok.1).trans ((s h).mp ok.2.1).symm
  · intro e
    refine ⟨l,fun v => ⟨fun r => ?_,?_⟩⟩
    · have := ok.2.2 v r
      omega
    · rintro rfl; exact ok.1
  · intro z v r
    have := ok.2.2 v r
    omega
  · intro z v r
    have := ok.2.2 v r
    omega

/-- 二元真值的两种解释均可与同一公开判断相容时，真值无法读取。
    更一般地，没有配对金标准时须另给限制，才能由相容性断言真值。 -/
theorem hidden {T : X → Prop} {p : X → A} {q : X → Y} {u v : X}
    (tu : T u) (tv : T v) (same : p u = p v) (different : q u ≠ q v) :
    ¬Core.Determines T p q :=
  fun h => different ((Core.unique_iff T p q).mp h _ _ _ ⟨u,tu,rfl,rfl⟩ ⟨v,tv,same.symm,rfl⟩)

end Bounds

section Diagnosis
/-- Ko 的五类按原同判人数顺序排列。 -/
structure Counts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def total (s : Counts) := s.a+s.b+s.c+s.d+s.e

/-- z 为补入后新增同判人数，w 为原有及新增分歧中各个次评类别的人数。
    仅固定原报对角线时，可以给每个分歧另选一个不同的首评。 -/
def gain (extra : Nat) (diff : Int) :=
  ∃ z w : Counts, ∃ top : Nat, total z ≤ extra ∧ total z + total w = 176+extra ∧
    147+z.a+w.a ≤ top ∧ 158+z.b+w.b ≤ top ∧ 80+z.c+w.c ≤ top ∧
    66+z.d+w.d ≤ top ∧ 1+z.e+w.e ≤ top ∧
    (147+z.a+w.a = top ∨ 158+z.b+w.b = top ∨ 80+z.c+w.c = top ∨
     66+z.d+w.d = top ∨ 1+z.e+w.e = top) ∧ 452 + (total z : Int) - top = diff

/-- 与始终回答次评最频繁类别相比，照抄首评增加的同判人数。 -/
theorem gain_iff (extra : Nat) (cap : extra ≤ 30) (diff : Int) :
    gain extra diff ↔ 118-(extra : Int) ≤ diff ∧ diff ≤ 294+(extra : Int) := by
  constructor
  · rintro ⟨x,y,t,h⟩
    unfold total at h
    omega
  · intro h
    let z := (diff-294).toNat
    let w := (294-diff).toNat
    let left := 176+extra-z-w
    refine ⟨⟨0,0,z,0,0⟩,⟨0,w,left-157,0,min 157 left⟩,158+w,?_⟩
    have bound : left ≤ 206 := by omega
    have spread : left - 157 ≤ 49 := by omega
    have eq : left - 157 + min 157 left = left := by omega
    have use : z+w+left=176+extra := by omega
    have net : (452:Int)+z-(158+w)=diff := by omega
    have hz : z ≤ extra := by omega
    have count : z + (w+(left-157)+min 157 left) = 176 + extra := by omega
    simp [total,count,net,hz]
    omega

theorem ko (d : Int) :
    (gain 0 d ↔ 118 ≤ d ∧ d ≤ 294) ∧ (gain 30 d ↔ 88 ≤ d ∧ d ≤ 324) := by
  rw [gain_iff 0 (by decide),gain_iff 30 (by decide)]
  omega

/-- 仅知两人不同的 m 次，真值可取首评、次评或另一个类别。
    同判位置的对错在两人正确数之差中抵消。 -/
theorem correct_difference (m : Nat) (d : Int) :
    (∃ x y z : Nat, x+y+z=m ∧ (x : Int)-y=d) ↔ -(m : Int) ≤ d ∧ d ≤ m :=
  ⟨by rintro ⟨_,_,_,_⟩; omega,fun _ => ⟨d.toNat,(-d).toNat,m-d.toNat-(-d).toNat,by omega⟩⟩

end Diagnosis

section Trials

/-- 成功者中没有发生所定义事件的人数。两列均指同一臂同一批人。
    报告事件本身可取误差为零，询问实际事件要另设漏报与冗余限额。 -/
def positive (s : Safety.Register) (success j : Nat) :=
  ∃ k, Safety.Possible s k ∧ Validation.joint s.n success (s.n-k) j

theorem positive_iff (s : Safety.Register) (success j : Nat) :
    positive s success j ↔ (∃ k, Safety.Possible s k) ∧ success ≤ s.n ∧
      success - Safety.hi s ≤ j ∧ j ≤ min success (s.n - Safety.lo s) := by
  rw [positive,Safety.feasible_iff]
  simp only [Safety.count_iff,Validation.joint_iff,Safety.hi,Safety.lo]
  constructor
  · rintro ⟨k,h⟩; omega
  · intro h
    exact ⟨max (s.r-s.f) (success-j),by omega⟩

/-- 两列可用整数范围若能独立补回，所有差值形成一整段。 -/
theorem difference {p q : Nat → Prop} {a b c d : Nat}
    (ha : a ≤ b) (hc : c ≤ d)
    (hp : ∀ i, p i ↔ a ≤ i ∧ i ≤ b) (hq : ∀ j, q j ↔ c ≤ j ∧ j ≤ d)
    (x : Int) :
    (∃ i j, p i ∧ q j ∧ (i : Int)-j=x) ↔ (a : Int)-d ≤ x ∧ x ≤ (b : Int)-c := by
  rw [←show (a : Int)-c-(d-c: Int) ≤ x ∧ x ≤ (a : Int)-c+(b-a: Int) ↔
    (a : Int)-d ≤ x ∧ x ≤ (b : Int)-c by omega,
    ←TrialEvidence.complete_iff (by omega : (0 : Int) ≤ b-a) (by omega : (0 : Int) ≤ d-c)]
  simp only [hp,hq,TrialEvidence.Complete]
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨(i:Int)-a,(j:Int)-c,by omega⟩
  · rintro ⟨i,j,h⟩
    exact ⟨(a+i).toNat,(c+j).toNat,by omega⟩

/-- Li 等按成功 174、172 和至少一次报告不良事件 26、39 的四个边际。
    u、v 只针对从“报告”改问“实际发生”时另许的漏报人数。 -/
def cleanGap (u v : Nat) (d : Int) :=
  ∃ i j, positive ⟨189,26,0,u,0⟩ 174 i ∧ positive ⟨189,39,0,v,0⟩ 172 j ∧ (i:Int)-j=d

theorem clean_iff (u v : Nat) (d : Int) :
    cleanGap u v d ↔ ((148-u : Nat) : Int)-150 ≤ d ∧ d ≤ 163-((133-v : Nat) : Int) := by
  unfold cleanGap
  apply difference (a:=148-u) (b:=163) (c:=133-v) (d:=150) (by omega) (by omega)
  · intro i
    rw [positive_iff,Safety.feasible_iff]
    simp only [Safety.lo,Safety.hi]
    omega
  · intro j
    rw [positive_iff,Safety.feasible_iff]
    simp only [Safety.lo,Safety.hi]
    omega

theorem trial_span (d : Int) :
    (cleanGap 0 0 d ↔ -2 ≤ d ∧ d ≤ 30) ∧
    (cleanGap 163 150 d ↔ -150 ≤ d ∧ d ≤ 163) ∧
    (TrialEvidence.Complete 13 10 2 1 d ↔ 2 ≤ d ∧ d ≤ 5) := by
  rw [clean_iff,clean_iff,TrialEvidence.pilot]
  omega

end Trials
end MedicalHarness.Unified.ClinicalBounds

/-! 资料可以是一张完整交叉表，答案可以是一整套判读办法。一条可行读法、
    读法的全部可行域，以及给定误差额后还能保留的读法，是不同的恢复目标。 -/
namespace MedicalHarness.Unified.ClinicalBounds.Choice

section Regions
variable {X A B I K : Type}

/-- 每一份完整资料 x 都规定哪些回答可取。T 只收纳候选资料，p 为已见资料。 -/
def chooses (T : X → Prop) (p : X → A) (good : X → B → Prop) :=
  ∃ f : A → B, ∀ x, T x → good x (f (p x))

def common (T : X → Prop) (p : X → A) (good : X → B → Prop) (a : A) (b : B) :=
  ∀ x, T x → p x = a → good x b

/-- 一个可用回答看交集。和保留所有可能答案的并集互为否定。 -/
theorem common_iff (T : X → Prop) (p : X → A) (good : X → B → Prop) (a : A) (b : B) :
    common T p good a b ↔ ¬ClinicalBounds.envelope T p (fun x y => ¬good x y) a b := by
  classical
  simp [common,ClinicalBounds.envelope]

theorem chooses_iff (T : X → Prop) (p : X → A) (good : X → B → Prop) :
    chooses T p good ↔ ∀ a, ∃ b, common T p good a b := by
  rw [←Core.fixed (fun a b => common T p good a b)]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,by rintro _ x u rfl; exact h _ u⟩
  · rintro ⟨f,h⟩
    exact ⟨f,fun x t => h _ x t rfl⟩

theorem point_iff [Nonempty B] (T : X → Prop) (p : X → A) (q : X → B) :
    chooses T p (fun x b => b = q x) ↔ Core.Determines T p q :=
  Core.recover_iff T p q

/-- 恢复完整区域恰要求实见资料下的并集等于交集。给空的区域保留原样，
    没有相容表的读数不参与这项比较。 -/
theorem exact_iff (T : X → Prop) (p : X → A) (good : X → B → Prop) :
    (∃ f : A → B → Prop, ∀ x, T x → f (p x) = good x) ↔
    ∀ a, Core.image T p a → ClinicalBounds.envelope T p good a = common T p good a := by
  rw [Core.recover_iff]
  constructor
  · intro h a live
    funext b
    apply propext
    constructor
    · rintro ⟨x,u,e,ok⟩ y v k
      exact h x y u v (e.trans k.symm) ▸ ok
    · obtain ⟨x,u,e⟩ := live
      exact fun ok => ⟨x,u,e,ok x u e⟩
  · intro h x y u v e
    funext b
    have inheritance : ∀ i j, T i → T j → p i = p j → good i b → good j b := by
      intro i j w z t ok
      have a : ClinicalBounds.envelope T p good (p i) b := ⟨i,w,rfl,ok⟩
      rw [h (p i) ⟨i,w,rfl⟩] at a
      exact a j z t.symm
    exact propext ⟨inheritance x y u v e,inheritance y x v u e.symm⟩

/-- 补问的充要条件。每种候选回答 b 各举一份拒绝 b 的相容资料。
    同一批反例中必须有一项新增观察不恒定。有限候选时，至多每项一份反例。 -/
theorem separates [Nonempty B] {V : I → Type} (T : X → Prop) (p : X → A)
    (good : X → B → Prop) (o : (i : I) → X → V i) (ask : I → Prop) :
    chooses T (fun x => (p x, fun i : {i // ask i} => o i.val x)) good ↔
    ∀ a (w : B → X), (∀ b, T (w b) ∧ p (w b) = a ∧ ¬good (w b) b) →
      ∃ i, ask i ∧ ∃ b c, o i (w b) ≠ o i (w c) := by
  classical
  constructor
  · rintro ⟨f,h⟩ a w bad
    obtain ⟨b⟩ : Nonempty B := inferInstance
    let u := f (a,fun i => o i.val (w b))
    apply Classical.byContradiction
    intro none
    have e : (p (w u),fun i : {i // ask i} => o i.val (w u)) =
        (a,fun i : {i // ask i} => o i.val (w b)) := by
      refine Prod.ext (bad u).2.1 (funext fun i => ?_)
      exact Classical.byContradiction fun k => none ⟨_,i.property,u,b,k⟩
    have g := h _ (bad u).1
    change good (w u) (f (p (w u),fun i => o i.val (w u))) at g
    rw [e] at g
    exact (bad u).2.2 g
  · intro split
    rw [chooses_iff]
    rintro ⟨a,z⟩
    apply Classical.byContradiction
    intro n
    have conflict : ∀ b, ∃ x, T x ∧
        (p x,fun i : {i // ask i} => o i.val x) = (a,z) ∧ ¬good x b :=
      fun b => Classical.byContradiction fun ok => n ⟨b,(common_iff _ _ _ _ _).mpr ok⟩
    obtain ⟨w,bad⟩ := (Core.fixed _).mpr conflict
    obtain ⟨i,hi,b,c,ne⟩ := split a w (fun b =>
      ⟨(bad b).1,(Prod.mk.inj (bad b).2.1).1,(bad b).2.2⟩)
    have same (u) : o i (w u) = z ⟨i,hi⟩ :=
      congrFun (Prod.mk.inj (bad u).2.1).2 ⟨i,hi⟩
    exact ne ((same b).trans (same c).symm)

/-- 两两都能选到一个共同回答，三份资料仍可没有共同回答。 -/
theorem not_pairwise :
    (∀ x y : Fin 3, ∃ b : Fin 3, b ≠ x ∧ b ≠ y) ∧
    ¬chooses (fun _ => True) (fun _ : Fin 3 => ()) (fun x b : Fin 3 => b ≠ x) := by
  exact ⟨by decide,fun ⟨f,h⟩ => h (f ()) trivial rfl⟩

/-- 若额外资料可自由选成 K 中一值，恰须对每个原读数备好一套可覆盖全域的候选答法。
    这一步只限编码值个数，不宣称已经有某一种现实检查能给出该编码。 -/
theorem extra_iff [Nonempty K] (T : X → Prop) (p : X → A) (good : X → B → Prop) :
    (∃ s : X → K, chooses T (fun x => (p x,s x)) good) ↔
    ∀ a, ∃ menu : K → B, ∀ x, T x → p x = a → ∃ i, good x (menu i) := by
  classical
  constructor
  · rintro ⟨s,f,h⟩ a
    exact ⟨fun i => f (a,i),by rintro x u rfl; exact ⟨s x,h x u⟩⟩
  · intro h
    obtain ⟨menu,m⟩ := (Core.fixed _).mpr h
    have pick : ∀ x, ∃ i, T x → good x (menu (p x) i) := by
      intro x
      by_cases u : T x
      · obtain ⟨i,v⟩ := m _ x u rfl
        exact ⟨i,fun _ => v⟩
      · exact ⟨Classical.choice inferInstance,fun e => (u e).elim⟩
    obtain ⟨s,hits⟩ := (Core.fixed _).mpr pick
    exact ⟨s,fun a => menu a.1 a.2,hits⟩

/-- 若有一批资料两两不容共用同一个回答，所需的补充取值数至少是这批资料数。 -/
theorem separated_bound (good : X → B → Prop) (sample : List X) (menu : List B)
    (nd : sample.Nodup) (apart : ∀ x ∈ sample, ∀ y ∈ sample, ∀ b, good x b → good y b → x = y)
    (covers : ∀ x, ∃ b ∈ menu, good x b) : sample.length ≤ menu.length :=
  Irredundance.count nd good (fun x _ => covers x) apart


/-- 对整数目标允许双向 e 个单位的误差。实见资料下若端点可达，
    最小可保证误差由极差决定。e 为零时与单值恢复一致。 -/
theorem tolerance_iff (T : X → Prop) (p : X → A) (q : X → Int) (e : Nat)
    (ends : ∀ a, Core.image T p a → ∃ l h, ClinicalBounds.sharp T p q a l h) :
    chooses T p (fun x i => q x - e ≤ i ∧ i ≤ q x + e) ↔
      ∀ x y, T x → T y → p x = p y → q x ≤ q y + 2 * (e : Int) := by
  classical
  rw [chooses_iff]
  constructor
  · intro h x y u v hxy
    obtain ⟨a,g⟩ := h (p x)
    have l := g _ u rfl
    have r := g _ v hxy.symm
    omega
  · intro h a
    by_cases seen : Core.image T p a
    · obtain ⟨l,r,hits⟩ := ends a seen
      obtain ⟨x,u,lx,fx⟩ := hits.1
      obtain ⟨y,v,ry,fy⟩ := hits.2.1
      have gap := h y x v u (ry.trans lx.symm)
      refine ⟨l + e,?_⟩
      intro z w j
      have both := hits.2.2 _ ⟨z,w,j,rfl⟩
      omega
    · exact ⟨0,fun x hx f => (seen ⟨x,hx,f⟩).elim⟩

end Regions

section Binary

/-- 两项边际 x、y 和同判数 s 必须来自同一批有效配对。
    这里用无减法的四格约束，遇到不合格的转录不会给出伪交集。 -/
def binary (n x y s a b c d : Nat) :=
  a+b=x ∧ a+c=y ∧ a+d=s ∧ a+b+c+d=n

theorem binary_iff (n x y s a b c d : Nat) :
    binary n x y s a b c d ↔ n+2*a=x+y+s ∧ a+b=x ∧ a+c=y ∧ a+d=s := by
  unfold binary
  omega

theorem binary_unique {n x y s a b c d i j k l : Nat}
    (u : binary n x y s a b c d) (v : binary n x y s i j k l) :
    a=i ∧ b=j ∧ c=k ∧ d=l := by
  unfold binary at u v
  omega

/-- 只比较首项判入、未判入两组。m 人缺配，h 人在判入行，
    其中 u 人对照判入；另一行 v 人对照判入。p 是漏报代价，q 是误报代价。 -/
def copyWins (p q a b c d m l r : Nat) :=
  ∀ h u v : Nat, l≤h → h≤r → u≤h → v≤m-h →
    q*(b+h-u)+p*(c+v) < p*(a+u)+p*(c+v) ∧
    q*(b+h-u)+p*(c+v) < q*(b+h-u)+q*(d+(m-h)-v)

theorem copy_iff (p q a b c d m l r : Nat) (lr : l≤r) (rm : r≤m) :
    copyWins p q a b c d m l r ↔ q*(b+r) < p*a ∧ p*(c+(m-l)) < q*d := by
  constructor
  · intro wins
    have x := (wins r 0 0 lr (by omega) (by omega) (by omega)).1
    have y := (wins l 0 (m-l) (by omega) lr (by omega) (by omega)).2
    simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_cancel,Nat.add_lt_add_iff_left,
      Nat.add_lt_add_iff_right] at x y
    exact ⟨x,y⟩
  · rintro ⟨x,y⟩ h u v lh hr uh vh
    have i := Nat.mul_le_mul_left q (by omega : b+h-u ≤ b+r)
    have j := Nat.mul_le_mul_left p (by omega : a ≤ a+u)
    have k := Nat.mul_le_mul_left p (by omega : c+v ≤ c+(m-l))
    have t := Nat.mul_le_mul_left q (by omega : d ≤ d+(m-h)-v)
    omega

end Binary

namespace Five

/-- Ko 原对角数与以下额外假设的边际相容。只在第四、第五行与第一、第二列
    留下错判。其余三行每行只有一个非零格，单值最优时只能原样报出。 -/
abbrev Table := Fin 89
abbrev Policy := Fin 5 × Fin 5

theorem only_one (a b c d : Nat) (margin : a+b=88 ∧ c+d=88 ∧ a+c=88 ∧ b+d=88) :
    ∃ t : Table, a=t.val ∧ b=88-t.val ∧ c=88-t.val ∧ d=t.val := by
  refine ⟨⟨a,by omega⟩,rfl,?_⟩
  change b=88-a ∧ c=88-a ∧ d=a
  omega

def fourth (t : Table) (i : Fin 5) :=
  if i=0 then t.val else if i=1 then 88-t.val else if i=3 then 66 else 0

def fifth (t : Table) (i : Fin 5) :=
  if i=0 then 88-t.val else if i=1 then t.val else if i=4 then 1 else 0

def loss (t : Table) (p : Policy) := 243 - (fourth t p.1 + fifth t p.2)
def optimum (t : Table) := let w := max t.val (88-t.val); 243 - (max 66 w + w)
def regret (t : Table) (p : Policy) := loss t p - optimum t

set_option maxHeartbeats 2500000 in
theorem exact_minimum :
    (∀ t, (∀ i j, optimum t ≤ loss t (i,j)) ∧ (∃ i j, optimum t = loss t (i,j))) ∧
    (∀ t, 67 ≤ optimum t ∧ optimum t ≤ 133) ∧ optimum 0 = 67 ∧ optimum 44 = 133 := by decide

/-- 允许至多 n 份候选规则，每张补表使用其中一份。 -/
def works (cost : Table → Policy → Nat) (n d : Nat) :=
  ∃ menu : List Policy, menu.length ≤ n ∧ ∀ t, ∃ p ∈ menu, cost t p ≤ d

private theorem from_witnesses (c : Table → Policy → Nat)
    (menu : List Policy) (sample : List Table) (n k : Nat)
    (enough : menu.length ≤ n ∧ ∀ t, ∃ p ∈ menu, c t p ≤ k)
    (many : n < sample.length ∧ sample.Nodup)
    (block : ∀ x ∈ sample, ∀ y ∈ sample, ∀ i j,
      x=y ∨ k ≤ c x (i,j) ∨ k ≤ c y (i,j)) (d : Nat) :
    works c n d ↔ k ≤ d := by
  constructor
  · rintro ⟨choices,l,uses⟩
    apply Classical.byContradiction
    intro h
    have m : sample.length ≤ choices.length := by
      apply separated_bound (fun x b => c x b ≤ d) sample choices many.2 _ uses
      rintro x a y b ⟨i,j⟩ u v
      exact (block x a y b i j).resolve_right (by omega)
    exact Nat.not_le_of_gt many.1 (Nat.le_trans m l)
  · intro h
    exact ⟨menu,enough.1,fun t => (enough.2 t).imp fun _ g => ⟨g.1,Nat.le_trans g.2 h⟩⟩

set_option maxRecDepth 4096 in
theorem one_rule (d : Nat) : works loss 1 d ↔ 155 ≤ d :=
  from_witnesses loss [(0,0)] [0,88] 1 155 (by decide) (by decide) (by decide) d

theorem two_rules (d : Nat) : works loss 2 d ↔ 133 ≤ d := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨⟨i,j⟩,_,val⟩ := h 44
    exact Nat.le_trans ((exact_minimum.1 44).1 i j) val
  · intro h
    have hit : ∀ t, ∃ p ∈ ([(3,0),(3,1)] : List Policy), loss t p ≤ 133 := by decide
    exact ⟨_,by decide,fun t => (hit t).imp fun _ g => ⟨g.1,Nat.le_trans g.2 h⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem regret_budget (d : Nat) :
    (works regret 1 d ↔ 88 ≤ d) ∧ (works regret 2 d ↔ 22 ≤ d) ∧
    (works regret 3 d ↔ 14 ≤ d) ∧ works regret 4 d := by
  have hit : ∀ t, ∃ p ∈ ([(1,0),(0,1),(3,0),(3,1)] : List Policy), regret t p ≤ 0 := by decide
  exact ⟨from_witnesses regret [(0,0)] [0,88] 1 88 (by decide) (by decide) (by decide) d,
    from_witnesses regret [(1,0),(0,1)] [0,44,88] 2 22 (by decide) (by decide) (by decide) d,
    from_witnesses regret [(1,0),(0,1),(3,0)] [0,36,52,88] 3 14 (by decide) (by decide) (by decide) d,
    ⟨_,by decide,fun t => (hit t).imp fun _ g => ⟨g.1,Nat.le_trans g.2 (Nat.zero_le d)⟩⟩⟩

end Five
end MedicalHarness.Unified.ClinicalBounds.Choice

namespace MedicalHarness.Unified.ClinicalBounds.Choice.Five

def optimal (t : Table) (p : Policy) := loss t p = optimum t

def kind (t : Table) : Nat :=
  if t.val < 22 then 0 else if t.val = 22 then 1 else if t.val < 44 then 2
  else if t.val = 44 then 3 else if t.val < 66 then 4 else if t.val = 66 then 5 else 6

/-- 左右两段各自选择不同的多数类别。22、44、66 三处另有并列最优。 -/
def region (z : Nat) (p : Policy) :=
  (p=(1,0) ∧ (z=0 ∨ z=1)) ∨ (p=(3,0) ∧ (z=1 ∨ z=2 ∨ z=3)) ∨
  (p=(3,1) ∧ (z=3 ∨ z=4 ∨ z=5)) ∨ (p=(0,1) ∧ (z=5 ∨ z=6))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem regions : ∀ t, optimal t = region (kind t) := by
  have all : ∀ t i j, loss t (i,j)=optimum t ↔
      (((i,j)=(1,0) ∧ (kind t=0 ∨ kind t=1)) ∨
       ((i,j)=(3,0) ∧ (kind t=1 ∨ kind t=2 ∨ kind t=3)) ∨
       ((i,j)=(3,1) ∧ (kind t=3 ∨ kind t=4 ∨ kind t=5)) ∨
       ((i,j)=(0,1) ∧ (kind t=5 ∨ kind t=6))) := by decide
  exact fun t => funext fun p => propext (all t p.1 p.2)

private noncomputable def read (g : Policy → Prop) : Nat := by
  classical
  exact if g (1,0) then (if g (3,0) then 1 else 0)
    else if g (3,0) then (if g (3,1) then 3 else 2)
    else if g (3,1) then (if g (0,1) then 5 else 4) else 6

theorem same_region (x y : Table) : optimal x = optimal y ↔ kind x = kind y := by
  rw [regions,regions]
  constructor
  · intro eq
    have back (i : Table) : read (region (kind i)) = kind i := by
      have h : ∀ t, kind t=0 ∨ kind t=1 ∨ kind t=2 ∨ kind t=3 ∨ kind t=4 ∨ kind t=5 ∨ kind t=6 :=
        by decide
      rcases h i with a|a|a|a|a|a|a <;> simp [a,read,region]
    exact (back x).symm.trans ((congrArg read eq).trans (back y))
  · exact congrArg region

/-- 取回全部并列最优的答案恰须分清七种区域。 -/
theorem read_all_iff {C : Type} (k : Table → C) :
    (∃ f : C → Policy → Prop, ∀ t, f (k t) = optimal t) ↔
      ∀ x y, k x = k y → kind x = kind y := by
  have r := Core.recover_iff (fun _ => True) k optimal
  simpa only [Core.Determines, true_implies, same_region] using r

set_option maxRecDepth 4096 in
theorem seven :
    (∀ t, kind t ∈ [0,1,2,3,4,5,6]) ∧
    (∃ f : Nat → Policy → Prop, ∀ t, f (kind t) = optimal t) ∧
    ∀ (C : Type) (k : Table → C) (names : List C), (∀ t, k t ∈ names) →
    (∃ f : C → Policy → Prop, ∀ t, f (k t) = optimal t) → 7 ≤ names.length := by
  refine ⟨by decide,⟨region,fun t => (regions t).symm⟩,?_⟩
  intro C k names covered recover
  let l := [0,1,2,3,4,5,6]
  have used : ∀ i ∈ l, ∃ t, kind t = i := by unfold l; decide
  change l.length ≤ names.length
  refine Irredundance.count (by unfold l; decide : l.Nodup) (fun i v => ∃ t, kind t=i ∧ k t=v) ?_ ?_
  · intro i h
    obtain ⟨t,rfl⟩ := used i h
    exact ⟨k t,covered t,t,rfl,rfl⟩
  · rintro _ _ _ _ _ ⟨t,rfl,rfl⟩ ⟨u,rfl,e⟩
    exact (read_all_iff k).mp recover t u e.symm

/-- 知道精确最少错误数也不保证能挑到一个最优方案。 -/
theorem loss_not_enough : ¬chooses (fun _ => True) optimum optimal := by
  rintro ⟨f,h⟩
  have u := h 0 trivial
  have v := h 88 trivial
  rw [regions,show optimum 0=67 by decide,show kind 0=0 by decide] at u
  rw [regions,show optimum 88=67 by decide,show kind 88=6 by decide] at v
  simp [region] at u v
  exact (by decide : (1,0) ≠ ((0,1) : Policy)) (u.symm.trans v)

end MedicalHarness.Unified.ClinicalBounds.Choice.Five
