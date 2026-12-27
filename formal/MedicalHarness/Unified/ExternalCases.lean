import MedicalHarness.Global.PulseRegions
import MedicalHarness.Unified.Core

/-! 医案的几种记录精度。引用、说话者和逐段判读见《脉证医案的独立对照》。
    沿用脉名试验的外延和 H1 至 H8，不以给药事实替代许可。 -/
namespace MedicalHarness.Unified.ExternalCases

open Global.Interpretation.Regions Global.PulseRegions

/-! ## 一组位置上的三项所见

    每行是同一时点、位置和取法的一次完整补全。三位依次为浮、数、紧。
    点的顺序只用来计数，不要求诸位相互独立。 -/

abbrev Row := Bool × Bool × Bool

def joint (s : Row) : Bool := s.1 && s.2.1 && s.2.2

def tally (f : Row → Bool) : List Row → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + tally f xs

def Counts (xs : List Row) (l a b c k : Nat) : Prop :=
  xs.length = l ∧ tally Prod.fst xs = a ∧ tally (·.2.1) xs = b ∧
  tally (·.2.2) xs = c ∧ tally joint xs = k

def Bounds (l a b c k : Nat) : Prop :=
  a ≤ l ∧ b ≤ l ∧ c ≤ l ∧ k ≤ a ∧ k ≤ b ∧ k ≤ c ∧ a + b + c ≤ 2*l + k

theorem within (xs : List Row) :
    Bounds xs.length (tally Prod.fst xs) (tally (·.2.1) xs) (tally (·.2.2) xs) (tally joint xs) := by
  induction xs with
  | nil => simp [Bounds,tally]
  | cons r xs ih =>
    rcases r with ⟨p,q,u⟩
    unfold Bounds at *
    cases p <;> cases q <;> cases u <;> simp only [List.length_cons,tally,joint,
      Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true] <;> omega

private theorem add_row {xs : List Row} {l a b c k : Nat}
    (h : Counts xs l a b c k) (p q u : Bool) :
    Counts ((p,q,u) :: xs) (l+1) ((if p then 1 else 0)+a)
      ((if q then 1 else 0)+b) ((if u then 1 else 0)+c)
      ((if p && q && u then 1 else 0)+k) := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- 尚余 l+1 个位置又不能有三项同见时，总有一项不用占满。
    令它在首位取假，另两项凡有剩余就各用掉一个。 -/
theorem fill_zero (l a b c : Nat) (h : Bounds l a b c 0) :
    ∃ xs, Counts xs l a b c 0 := by
  induction l generalizing a b c with
  | zero =>
    unfold Bounds at h
    exact ⟨[],by simp [Counts,tally]; omega⟩
  | succ l ih =>
    unfold Bounds at h
    have step (x : Nat) : (if decide (0 < x) then 1 else 0) + (x-1) = x := by
      simp only [decide_eq_true_eq]; split <;> omega
    by_cases ha : a ≤ l
    · obtain ⟨xs,cert⟩ := ih a (b-1) (c-1) (by unfold Bounds; omega)
      have t := add_row cert false (decide (0 < b)) (decide (0 < c))
      rw [step,step] at t
      exact ⟨_,by simpa using t⟩
    by_cases hb : b ≤ l
    · obtain ⟨xs,cert⟩ := ih (a-1) b (c-1) (by unfold Bounds; omega)
      have t := add_row cert (decide (0 < a)) false (decide (0 < c))
      rw [step,step] at t
      exact ⟨_,by simpa using t⟩
    obtain ⟨xs,cert⟩ := ih (a-1) (b-1) c (by unfold Bounds; omega)
    have t := add_row cert (decide (0 < a)) (decide (0 < b)) false
    rw [step,step] at t
    exact ⟨_,by simpa using t⟩

/-- 在只给三项各自次数时，三项共同次数的精确范围。 -/
theorem exact_counts (l a b c k : Nat) :
    (∃ xs, Counts xs l a b c k) ↔ Bounds l a b c k := by
  constructor
  · rintro ⟨xs,rfl,rfl,rfl,rfl,rfl⟩
    exact within xs
  intro h
  induction k generalizing l a b c with
  | zero => exact fill_zero l a b c h
  | succ k ih =>
    unfold Bounds at h
    obtain ⟨xs,cert⟩ := ih (l-1) (a-1) (b-1) (c-1) (by unfold Bounds; omega)
    have t := add_row cert true true true
    have step (x : Nat) (hx : 0 < x) : 1+(x-1) = x := by omega
    rw [show l-1+1 = l by omega] at t
    simp only [Bool.true_and,if_true] at t
    rw [step a (by omega),step b (by omega),step c (by omega),Nat.add_comm 1 k] at t
    exact ⟨_,t⟩

variable {Ω : Type}

/-- 仅要求每个观察点能在模型里找到相应的特征。不把各点当成不同患者。 -/
def Represents (m : Reading Ω) (xs : List Row) : Prop :=
  ∀ s ∈ xs, ∃ x, (s.1 = true ↔ m.floating x) ∧ (s.2.1 = true ↔ m.rapid x) ∧
    (s.2.2 = true ↔ m.tight x)

theorem zero_iff (xs : List Row) :
    tally joint xs = 0 ↔ ∀ s ∈ xs, ¬ (s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true) := by
  induction xs with
  | nil => simp [tally]
  | cons r xs ih => simp [tally,ih,joint,and_assoc]

theorem prohibit (m : Reading Ω) (xs : List Row) (rep : Represents m xs)
    (apart : H3 m) (left : H4 m) (right : H5 m) : tally joint xs = 0 := by
  apply (zero_iff xs).mpr
  intro s hs h
  obtain ⟨x,hf,hn,ht⟩ := rep s hs
  exact (disjoint_iff_no_triple m left right).mp apart
    ⟨x,hf.mp h.1,hn.mp h.2.1,ht.mp h.2.2⟩

/-- 补上两种兼名的非空见证。其余特征型仅取这次资料实现的组合。
    这里只验三项假设，并未假定未写浮、数或紧就是该项为假。 -/
theorem representable (xs : List Row) (h : tally joint xs = 0) :
    ∃ m : Reading Row, Represents m xs ∧ Rules m ∧ H3 m ∧ H4 m ∧ H5 m ∧
      (∃ x, m.b x) ∧ (∃ x, m.c x) := by
  let f : Region Row := fun s => s.1 ∧ ¬ (s.2.1 ∧ s.2.2)
  let n : Region Row := fun s => s.2.1
  let t : Region Row := fun s => s.2.2
  let m : Reading Row :=
    ⟨f,Intersect f n,Intersect f t,f,n,t,f,Intersect f n,f,f,fun _ => False⟩
  refine ⟨m,?_,⟨fun _ => id,fun _ h => h.1,fun _ => False.elim⟩,
    fun _ l r => l.1.2 ⟨l.2,r.2⟩,rfl,rfl,
    ⟨(true,true,false),by simp [m,Intersect,f,n]⟩,
    ⟨(true,false,true),by simp [m,Intersect,f,t]⟩⟩
  intro s hs
  exact ⟨s,⟨fun p => ⟨p,fun q => (zero_iff xs).mp h s hs ⟨p,q⟩⟩,fun p => p.1⟩,
    Iff.rfl,Iff.rfl⟩

/-- 只知分项次数时，保住两项逆合及互斥的充要条件。 -/
theorem group_fit (l a b c : Nat) :
    (∃ xs k, ∃ m : Reading Row, Counts xs l a b c k ∧ Represents m xs ∧
      Rules m ∧ H3 m ∧ H4 m ∧ H5 m ∧ (∃ x, m.b x) ∧ (∃ x, m.c x)) ↔
    a ≤ l ∧ b ≤ l ∧ c ≤ l ∧ a+b+c ≤ 2*l := by
  constructor
  · rintro ⟨xs,k,m,count,rep,_,apart,left,right,_⟩
    have h := (exact_counts l a b c k).mp ⟨_,count⟩
    have z := (prohibit m xs rep apart left right).symm.trans count.2.2.2.2
    unfold Bounds at h
    omega
  intro h
  obtain ⟨xs,ct⟩ := (exact_counts l a b c 0).mpr (by unfold Bounds; omega)
  obtain ⟨m,rep,h'⟩ := representable xs ct.2.2.2.2
  exact ⟨xs,0,m,ct,rep,h'⟩

theorem six_positions :
    (∃ xs, Counts xs 6 4 4 4 0) ∧ (∃ xs, Counts xs 6 4 4 4 4) ∧
    (¬∃ xs, Counts xs 6 5 4 4 0) ∧ (∃ xs, Counts xs 6 5 4 4 1) := by
  simp only [exact_counts]
  unfold Bounds
  omega

/-- 若“浮紧而数”已经独立记为浮紧原称，排斥另一合名只需检验浮且数逆合。
    此时不依赖由浮且紧逆合为浮紧。 -/
theorem named_tight (m : Reading Ω) (x : Ω) (c : m.c x)
    (f : m.floating x) (n : m.rapid x) (apart : H3 m) :
    ¬Included (Intersect m.floating m.rapid) m.b := fun back => apart x (back x ⟨f,n⟩) c

/-- 撤掉上面的逆合，即便三项确实同见，仍能保留互斥、正向分解和两个兼名的实例。 -/
theorem one_way_possible :
    ∃ m : Reading Row, Rules m ∧ H3 m ∧ H5 m ∧ Included m.b (Intersect m.floating m.rapid) ∧
      (∃ x, m.b x) ∧ (∃ x, m.c x ∧ m.floating x ∧ m.rapid x ∧ m.tight x) := by
  let f : Region Row := fun s => s.1
  let n : Region Row := fun s => s.2.1
  let t : Region Row := fun s => s.2.2
  let b : Region Row := fun s => f s ∧ n s ∧ ¬t s
  let m : Reading Row :=
    ⟨f,b,Intersect f t,f,n,t,f,b,f,f,fun _ => False⟩
  exact ⟨m,⟨fun _ => id,fun _ h => h.1,fun _ => False.elim⟩,
    fun _ l r => l.2.2 r.2,rfl,fun _ h => ⟨h.1,h.2.1⟩,
    ⟨(true,true,false),by simp [m,b,f,n,t]⟩,⟨(true,true,true),⟨rfl,rfl⟩,rfl,rfl,rfl⟩⟩

/-! ## 许氏两例与姜氏一例

    同时看第 51 条和第 52 条的两条许可路径。末项另试把第 51 条
    的宜方升级为必属麻黄汤证。开关关闭只是不作该项要求。 -/

structure Options where
  fromB : Prop
  fromC : Prop
  settleD : Prop
  settleE : Prop
  inferPattern : Prop

/-- 三个原案分别要求有见证。只取列出的判断，许氏第四案初诊与六七日后绝不共用许可。
    太阴确诊及否认麻黄汤证取自曹氏对姜案的按语。第 276 条的许可由前提推出。 -/
structure Preserves (r : Options) (m : Reading Ω) (taiyin pattern : Region Ω) : Prop where
  rules : Rules m
  d : m.d = m.a
  e : m.e = m.b
  viaB : r.fromB → H1 m
  viaC : r.fromC → H2 m
  finalD : r.settleD → Included m.d m.permission
  finalE : r.settleE → Included m.e m.permission
  classD : r.inferPattern → Included m.d pattern
  extra : Included (Intersect m.a taiyin) m.permission
  first : ∃ x, m.b x ∧ m.ban x ∧ pattern x
  second : ∃ x, m.c x ∧ m.ban x
  third : ∃ x, m.a x ∧ taiyin x ∧ ¬pattern x

def Survives (r : Options) : Prop :=
  ¬r.settleE ∧ ¬r.inferPattern ∧ (r.settleD → ¬r.fromB ∧ ¬r.fromC)

variable {r : Options} {m : Reading Ω} {taiyin pattern : Region Ω}

theorem necessary (h : Preserves r m taiyin pattern) : Survives r := by
  obtain ⟨u,hu,bu,_⟩ := h.first
  obtain ⟨v,hv,bv⟩ := h.second
  obtain ⟨w,hw,_,nw⟩ := h.third
  refine ⟨fun j => h.rules.2.2 u bu (h.finalE j u (h.e.symm ▸ hu)),
    fun j => nw (h.classD j w (h.d.symm ▸ hw)),fun j => ⟨?_,?_⟩⟩
  · exact fun k => h.rules.2.2 u bu (h.finalD j u (h.d.symm ▸ h.viaB k u hu))
  · exact fun k => h.rules.2.2 v bv (h.finalD j v (h.d.symm ▸ h.viaC k v hv))

theorem actual_gaps (h : Preserves r m taiyin pattern) :
    ¬H8 m ∧ ¬Included pattern m.permission ∧
    ∃ x, m.permission x ∧ taiyin x ∧ ¬pattern x := by
  obtain ⟨u,hu,bu,ma⟩ := h.first
  obtain ⟨v,hv,tv,nv⟩ := h.third
  exact ⟨(fifty_two m h.rules u (h.e.symm ▸ hu) bu).2.2,
    fun k => h.rules.2.2 u bu (k u ma),v,h.extra v ⟨hv,tv⟩,tv,nv⟩

/-- 三案的共同补全。构造里用序号指认三个见证，不将序号提供给任何诊断规则。 -/
theorem construct (g : Survives r) :
    ∃ (m : Reading (Fin 3)) (taiyin pattern : Region (Fin 3)), Preserves r m taiyin pattern := by
  let b : Region (Fin 3) := (· = 0)
  let c : Region (Fin 3) := (· = 1)
  let t : Region (Fin 3) := (· = 2)
  let a : Region (Fin 3) := fun x => t x ∨ (r.fromB ∧ b x) ∨ (r.fromC ∧ c x)
  let m : Reading (Fin 3) :=
    ⟨a,b,c,fun _ => True,b,c,a,b,fun x => a x ∨ b x,t,fun x => b x ∨ c x⟩
  refine ⟨m,t,b,⟨⟨fun _ => Or.inl,fun _ => Or.inr,?_⟩,rfl,rfl,
    fun p _ k => .inr (.inl ⟨p,k⟩),fun p _ k => .inr (.inr ⟨p,k⟩),
    ?_,fun p => (g.1 p).elim,fun p => (g.2.1 p).elim,fun _ k => k.2,
    ⟨0,rfl,.inl rfl,rfl⟩,⟨1,rfl,.inr rfl⟩,⟨2,.inl rfl,rfl,by decide⟩⟩⟩
  · intro x h p
    change x = 2 at p
    subst x
    exact (show ¬ ((2 : Fin 3) = 0 ∨ 2 = (1 : Fin 3)) by decide) h
  · intro p x hx
    rcases hx with k | ⟨k,_⟩ | ⟨k,_⟩
    · exact k
    · exact ((g.2.2 p).1 k).elim
    · exact ((g.2.2 p).2 k).elim

theorem three_cases (r : Options) :
    (∃ (Ω : Type) (m : Reading Ω) (t p : Region Ω), Preserves r m t p) ↔ Survives r := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    exact necessary h
  · intro g
    obtain ⟨m,t,p,h⟩ := construct g
    exact ⟨_,m,t,p,h⟩

/-- 左右取脉或两位发言人，若一方明肯、另一方明否，保留二者须能区分两个出处。
    这里的键只定所见或立场的归属，不决定谁对。 -/
theorem separated_reports (u v : Ω) :
    (∃ read : Region Ω, read u ∧ ¬read v) ↔ u ≠ v := by
  simpa using Core.signed (· = u) (· = v) id

/-- 第十五案三个同病者。输出只问书面选方是否去掉麻黄，非汗法许可。
    两名无汗者未去，一名有汗者去。 -/
def errors (dropIfDry dropIfSweating : Bool) : Nat :=
  (if dropIfDry then 2 else 0) + (if dropIfSweating then 0 else 1)

theorem three_workers :
    (∀ d, 1 ≤ errors d d) ∧ (∃ d, errors d d = 1) ∧
    (∀ d s, errors d s = 0 ↔ d = false ∧ s = true) := by decide

/-- 若另许某一推断约束所见，未载的目标恰在推断也未强制它时保留两种补全。
    所有强制项和明否须先相容。读第 109 条时，是否从预断转到腹诊须另给。 -/
theorem missing_judgment (x : Ω) (e : Evidence Ω) (forced : Region Ω)
    (ok : Disjoint e.negative e.positive) (cross : Disjoint e.negative forced)
    (pos : ¬e.positive x) (neg : ¬e.negative x) :
    Undecided (fun y => e.Fits y ∧ Included forced y) (fun y => y x) ↔ ¬forced x := by
  constructor
  · rintro ⟨_,z,h,k⟩ a
    exact k (h.2 x a)
  intro a
  let total : Evidence Ω := ⟨fun i => e.positive i ∨ forced i,e.negative⟩
  have fits : (fun y => e.Fits y ∧ Included forced y) = total.Fits := by
    funext y
    simp [Evidence.Fits,total,Included,or_imp,forall_and,and_left_comm,and_comm]
  rw [fits]
  exact silence total (fun i n p => p.elim (ok i n) (cross i n))
    (fun p => p.elim pos a) neg

end MedicalHarness.Unified.ExternalCases
