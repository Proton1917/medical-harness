import MedicalHarness.Global.Coverage
import MedicalHarness.Unified.Core
import MedicalHarness.Unified.NormFree

/-! 分类、脉证、腹诊和处置语气同表试验。每个开关控制一组固定规则，
    仅在基础读法不再变动后才按加入约束的方向比较。 -/
namespace MedicalHarness.Unified.JointTrials
open Global Global.Joint

section Switches
variable {I X M : Type}

/-- M 可以是一族共享参数下的整列赋值。x 标记预先给定的输入，i 选择一组附加条件。 -/
def accepts (base : X → M → Prop) (test : I → X → M → Prop)
    (s : I → Prop) (x : X) (m : M) := base x m ∧ ∀ i, s i → test i x m

variable {base : X → M → Prop} {test : I → X → M → Prop}
variable {s t : I → Prop} {x : X}

theorem restrict (sub : Within s t) :
    Possible (accepts base test t x) → Possible (accepts base test s x) :=
  fun ⟨m,h,k⟩ => ⟨m,h,fun i a => k i (sub i a)⟩

/-- 每个已知阻断组有直接反证，每个未命中点都被一个通过回代的较大点覆盖。
    这两个方向合起来才是判定，不能只拿极小反例计数。 -/
theorem boundary (cuts : (I → Prop) → Prop)
    (fail : ∀ c, cuts c → ¬Possible (accepts base test c x))
    (pass : ∀ u, ¬Covered cuts u → ∃ v, Within u v ∧ Possible (accepts base test v x)) :
    Possible (accepts base test s x) ↔ ¬Covered cuts s :=
  ⟨fun ok ⟨c,k,h⟩ => fail c k (restrict h ok),
   fun no => let ⟨_,sub,h⟩ := pass _ no; restrict sub h⟩

/-- 相容性保守只要求每份原来有解释的资料仍有某个解释。 -/
def conservative (domain : X → Prop) (base : X → M → Prop)
    (test : I → X → M → Prop) (s : I → Prop) :=
  ∀ x, domain x → Possible (base x) → Possible (accepts base test s x)

/-- 对每个不在上界中的单项给出一份排除旧输入的反例，
    并对整个上界同时给出延拓，即得唯一最大范围。 -/
theorem greatest (domain : X → Prop) (good : conservative domain base test t)
    (outside : ∀ i, ¬t i → ∃ y, domain y ∧ Possible (base y) ∧
       ∀ m, base y m → ¬test i y m) :
    conservative domain base test s ↔ Within s t := by
  -- 在固定基础上增加约束，空开关组正好给出原输入的可补性。
  let solve := fun u y => Possible (accepts base test u y)
  have empty (y) : solve (fun _ => False) y ↔ Possible (base y) := by
    simp [solve,Possible,accepts]
  have same (u) : conservative domain base test u ↔
      NormFree.agree domain solve u (fun _ => False) :=
    ⟨fun h y hy => ⟨restrict (fun _ => False.elim),fun k => h y hy ((empty y).mp k)⟩,
     fun h y hy k => (h y hy).mpr ((empty y).mpr k)⟩
  rw [same]
  refine NormFree.greatest domain solve t (fun _ _ sub _ => restrict sub)
    ((same t).mp good) ?_ s
  intro i no
  obtain ⟨y,hy,k,block⟩ := outside i no
  exact ⟨y,hy,(empty y).mpr k,fun ⟨m,h,a⟩ => block m h (a i rfl)⟩

end Switches

section Guard
variable {A : Type} {R : Law A → Prop} {m s : A → Prop}

/-- 先清除没有输入要求的试验坐标，再置真无后继的输出。
    B 可以放共用量、正反约束和真析取，须独立检查变更后仍满足 B。 -/
def revise (on off : A → Prop) (m : A → Prop) (x : A) :=
  on x ∨ (m x ∧ ¬off x)

theorem repair (on off : A → Prop)
    (seed : ∀ x, s x → ¬off x)
    (safe : ∀ r, R r → (∀ x ∈ r.needs, ¬on x) ∧
       ∀ y, r.gives = some y → off y → ∃ x ∈ r.needs, off x ∧ ¬on x)
    (ok : fits R s m) : fits R s (revise on off m) := by
  refine ⟨fun x h => .inr ⟨ok.1 x h,seed x h⟩,?_⟩
  intro r hr active
  obtain ⟨y,e,k⟩ := ok.2 r hr fun x hx =>
    ((active x hx).resolve_left ((safe r hr).1 x hx)).1
  refine ⟨y,e,.inr ⟨k,?_⟩⟩
  intro h
  obtain ⟨x,hx,n,b⟩ := (safe r hr).2 y e h
  exact ((active x hx).resolve_left b).2 n

/-- 辅助条件的检查不能省略。保留了所有局部列不自动保证新赋值仍可拼合。 -/
theorem simultaneous_repair (on off : A → Prop) (B : (A → Prop) → Prop)
    (hb : B (revise on off m))
    (seed : ∀ x, s x → ¬off x)
    (safe : ∀ r, R r → (∀ x ∈ r.needs, ¬on x) ∧
       ∀ y, r.gives = some y → off y → ∃ x ∈ r.needs, off x ∧ ¬on x)
    (extra : Law A → Prop) (add : ∀ r, extra r → obey (revise on off m) r)
    (ok : fits R s m) :
    ∃ v, fits (fun r => R r ∨ extra r) s v ∧ B v := by
  have h := repair on off seed safe ok
  exact ⟨_,⟨h.1,fun r hr => hr.elim (h.2 r) (add r)⟩,hb⟩

/-- 在固定给证与同一背景下消去无来源的前件和无后继的正项。
    这是可补性分组的充分方向。只取不会读取被改各项的问题；
    问宜方和部位时，这一步通常不能使用。 -/
theorem terminal_projection {Y : Type} (on off : A → Prop) (B : (A → Prop) → Prop)
    (extra : Law A → Prop) (q : (A → Prop) → Y)
    (seed : ∀ x, s x → ¬off x)
    (safe : ∀ r, R r → (∀ x ∈ r.needs, ¬on x) ∧
       ∀ y, r.gives = some y → off y → ∃ x ∈ r.needs, off x ∧ ¬on x)
    (rest : ∀ r, extra r →
      (∃ x ∈ r.needs, off x ∧ ¬on x) ∨ ∃ y, r.gives = some y ∧ on y)
    (stable : ∀ v, B v → B (revise on off v))
    (forget : ∀ v, q (revise on off v) = q v) :
    ExactProjection (Core.image (fun v => fits R s v ∧ B v) q)
      (fun v => fits (fun r => R r ∨ extra r) s v ∧ B v) q := by
  apply Core.projection
  · exact fun v h => ⟨v,⟨⟨h.1.1,fun r k => h.1.2 r (.inl k)⟩,h.2⟩,rfl⟩
  · rintro _ ⟨v,⟨h,b⟩,rfl⟩
    refine ⟨revise on off v,⟨⟨(repair on off seed safe h).1,?_⟩,stable v b⟩,forget v⟩
    rintro r (a | a)
    · exact (repair on off seed safe h).2 r a
    · intro hit
      rcases rest r a with ⟨x,e,g,n⟩ | ⟨y,e,hp⟩
      · exact False.elim (((hit x e).resolve_left n).2 g)
      · exact ⟨y,e,.inl hp⟩

end Guard

section Case
/-- 固定已经给出的同位浮数紧特征、阳明温病、太阴病、腹痛及第109条前件。
    这里只列可能互相影响的七项，不自动把另一个人的同词观察移来。 -/
structure Reading where
  warm : Prop
  exam : Prop
  rapidToFloat : Prop
  tightToFloat : Prop
  joinRapid : Prop
  joinTight : Prop
  exclusive : Prop

structure State where
  rapidLabel : Prop
  tightLabel : Prop
  floating : Prop
  warm : Prop
  abdomen : Prop
  maySweat : Prop
  noSweat : Prop
  advisePurge : Prop
  noPurge : Prop

def localRules (r : Reading) (v : State) :=
  (r.warm → v.warm) ∧ (r.exam → v.abdomen) ∧
  (r.joinRapid → v.rapidLabel) ∧ (r.joinTight → v.tightLabel) ∧
  (r.rapidToFloat → v.rapidLabel → v.floating) ∧
  (r.tightToFloat → v.tightLabel → v.floating) ∧
  (v.floating → v.maySweat) ∧ (v.warm → v.noSweat) ∧
  (v.floating → v.noPurge) ∧ (v.abdomen → v.advisePurge) ∧
  (v.noSweat → ¬v.maySweat) ∧ (v.noPurge → ¬v.advisePurge) ∧
  (r.exclusive → v.rapidLabel → ¬v.tightLabel)

def floats (r : Reading) :=
  (r.rapidToFloat ∧ r.joinRapid) ∨ (r.tightToFloat ∧ r.joinTight)

def obstacle (r : Reading) :=
  ((r.warm ∨ r.exam) ∧ floats r) ∨ (r.exclusive ∧ r.joinRapid ∧ r.joinTight)

/-- 无须借助特定求解器。保留同一组正向判断和相斥要求的任何扩展都受此限制。 -/
theorem local_exact (r : Reading) : Possible (localRules r) ↔ ¬obstacle r := by
  constructor
  · rintro ⟨v,w,d,n,t,b,c,p,x,y,q,e,f,z⟩
    have k : floats r → v.floating := fun h =>
      h.elim (fun a => b a.1 (n a.2)) (fun a => c a.1 (t a.2))
    rintro (⟨h|h,g⟩|⟨a,u,i⟩)
    · exact e (x (w h)) (p (k g))
    · exact f (y (k g)) (q (d h))
    · exact z a (n u) (t i)
  · intro h
    exact ⟨⟨r.joinRapid,r.joinTight,floats r,r.warm,r.exam,floats r,r.warm,r.exam,floats r⟩,
      id,id,id,id,fun b n => .inl ⟨b,n⟩,fun c t => .inr ⟨c,t⟩,id,id,id,id,
      fun w k => h (.inl ⟨.inl w,k⟩),fun k d => h (.inl ⟨.inr d,k⟩),
      fun z n t => h (.inr ⟨z,n,t⟩)⟩

/-- 即使局部的五种障碍已知，整表仍须有正例。 -/
theorem full_iff {M : Type} (r : Reading) (full : M → Prop)
    (project : ∀ m, full m → Possible (localRules r))
    (witness : ¬obstacle r → Possible full) :
    Possible full ↔ ¬obstacle r :=
  ⟨fun ⟨m,h⟩ => (local_exact r).mp (project m h), witness⟩

/-- 从低位到高位依次为 w、d、B、C、n、t、x。 -/
def reading (s : Fin 7 → Prop) : Reading :=
  ⟨s 0,s 1,s 2,s 3,s 4,s 5,s 6⟩

def mask (k : Nat) : Reading := reading (fun i => k.testBit i.val)

def allowed (k : Nat) :=
  let bit := k.testBit
  !(((bit 0 || bit 1) && ((bit 2 && bit 4) || (bit 3 && bit 5))) ||
    (bit 6 && bit 4 && bit 5))

theorem bridge (k : Nat) : allowed k = true ↔ Possible (localRules (mask k)) := by
  rw [local_exact]
  have neg (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> decide
  simp only [allowed,obstacle,mask,reading,floats,neg,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
  rfl

def top (k : Nat) :=
  allowed k && (List.range 7).all (fun j => k.testBit j || !(allowed (k ||| (1 <<< j))))

/-- 七项条件只加强固定表。程序逐项试开所得的极大点，恰好没有更大的可行组。 -/
theorem top_iff (k : Nat) :
    let on := fun i : Fin 7 => k.testBit i.val = true
    top k ↔ Possible (localRules (mask k)) ∧
      ∀ t, Within on t → Possible (localRules (reading t)) → Within t on := by
  intro on
  let P := fun t => Possible (localRules (reading t))
  have down (s t) (sub : Within s t) : P t → P s := by
    simp only [P,local_exact]
    apply mt
    simp only [obstacle,floats,reading]
    exact Or.imp (And.imp (Or.imp (sub 0) (sub 1))
      (Or.imp (And.imp (sub 2) (sub 4)) (And.imp (sub 3) (sub 5))))
      (And.imp (sub 6) (And.imp (sub 4) (sub 5)))
  have add (i : Fin 7) : P (fun j => on j ∨ j = i) ↔ allowed (k ||| (1 <<< i.val)) := by
    rw [bridge]
    have eq : (fun j => on j ∨ j = i) =
        (fun j : Fin 7 => (k ||| (1 <<< i.val)).testBit j.val = true) := by
      funext j
      simp only [on,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq,Fin.ext_iff]
      exact propext (or_congr Iff.rfl eq_comm)
    rw [eq]
    rfl
  refine Iff.trans ?_ (Core.maximal_iff P down on).symm
  simp only [top,Bool.and_eq_true,List.all_eq_true,List.mem_range,add,Bool.or_eq_true]
  refine and_congr (bridge k) ⟨?_,?_⟩
  · intro h i n
    have off := (h i.val i.isLt).resolve_left n
    simpa using off
  · intro h j hj
    have v := h ⟨j,hj⟩
    simp [on] at v
    simp
    grind

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem counts :
    ((List.range 128).filter allowed).length = 79 ∧
    (List.range 128).filter top = [51,60,79,91,92,103,108] := by
  decide

end Case

section Recovery
variable {A D : Type}

/-- 保留旧赋值，新增坐标借用原后件。每条新律或因缺独立标记而不触发，
    或在回译后已经把后件写在前件中，或由一条旧律逐项保证。 -/
theorem pullback (decode : D → A) (old : Law A → Prop) (current : Law D → Prop)
    (s : A → Prop) (t : D → Prop) (m : A → Prop)
    (ok : fits old s m) (seed : ∀ x, t x → s (decode x))
    (check : ∀ q, current q →
      (∃ x ∈ q.needs, ¬m (decode x)) ∨
      (∃ x ∈ q.needs, ∃ y, q.gives = some y ∧ decode x = decode y) ∨
      ∃ r, old r ∧ (∀ x ∈ r.needs, ∃ y ∈ q.needs, decode y = x) ∧
        (∀ a, r.gives = some a → ∃ d, q.gives = some d ∧ decode d = a)) :
    fits current t (m ∘ decode) := by
  refine ⟨fun x h => ok.1 _ (seed x h),?_⟩
  intro q h live
  rcases check q h with ⟨x,hx,n⟩ | ⟨x,hx,y,e,z⟩ | ⟨r,hr,b,g⟩
  · exact (n (live x hx)).elim
  · exact ⟨y,e,show m (decode y) from z ▸ (show m (decode x) from live x hx)⟩
  · have body : contains m r.needs := by
      intro x hx
      obtain ⟨y,k,eq⟩ := b x hx
      exact eq ▸ (show m (decode y) from live y k)
    obtain ⟨a,hg,ha⟩ := ok.2 r hr body
    obtain ⟨d,dd,z⟩ := g a hg
    exact ⟨d,dd,show m (decode d) from z.symm ▸ ha⟩

/-- 最强试设仍容许违反旧必然判断的赋值时，任何较弱开关也无法精确恢复。
    不要求新旧理论使用同一赋值空间。 -/
theorem no_recovery {I M N : Type} (old : M → Prop) (newBase : N → Prop)
    (adds : I → N → Prop) (project : N → M) (ask : M → Prop)
    (forcedOld : Forced old ask)
    (counter : ∃ n, newBase n ∧ (∀ i, adds i n) ∧ ¬ask (project n))
    (s : I → Prop) :
    ¬ExactProjection old (fun n => newBase n ∧ ∀ i, s i → adds i n) project := by
  obtain ⟨n,h,a,no⟩ := counter
  exact fun exactness => no (((Core.forall_iff exactness ask).mp forcedOld.2) n
    ⟨h,fun i _ => a i⟩)
end Recovery
end MedicalHarness.Unified.JointTrials
