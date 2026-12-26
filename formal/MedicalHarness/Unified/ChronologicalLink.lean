import MedicalHarness.Global.Semantics.Scope

/-! 时间窗、观察所指、病史接续。日序和诊次是两个量。
    只在有独立依据的连续段内传递所见，不给将然到实见的通则。 -/
namespace MedicalHarness.Unified.ChronologicalLink
open MedicalHarness.Global

namespace Timing

variable {X : Type}

/-- 边 (x,y,k) 指 y 不早于 x 后 k 个单位。上界用反向边。 -/
abbrev Bounds (X : Type) := X → X → Int → Prop

inductive Chain (r : Bounds X) : Bounds X where
  | stay (x : X) : Chain r x x 0
  | append {x y z : X} {i j : Int} : Chain r x y i → r y z j → Chain r x z (i+j)

def Schedule (r : Bounds X) (t : X → Int) :=
  ∀ ⦃x y k⦄, r x y k → t x + k ≤ t y

variable {r : Bounds X} {x y z : X} {i j : Int}

theorem chain_join (a : Chain r x y i) (b : Chain r y z j) :
    Chain r x z (i+j) := by
  induction b with
  | stay => simpa
  | @append u v w m n p h ih =>
    rw [← Int.add_assoc]
    exact .append (ih a) h

theorem follows {t : X → Int} (h : Schedule r t) (p : Chain r x y i) :
    t x + i ≤ t y := by
  induction p with
  | stay => simp
  | append p e ih =>
    have := h e
    omega

/-- 只用整数有上界时取最大元。 -/
private theorem attained (p : Int → Prop) (u : Int) (cap : ∀ i, p i → i ≤ u)
    (a : Int) (ha : p a) : ∃ b, p b ∧ ∀ i, p i → i ≤ b := by
  suffices aux : ∀ n : Nat, ∀ j, p j → u - j ≤ n → ∃ b, p b ∧ ∀ i, p i → i ≤ b from
    aux (u - a).toNat a ha (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj small
    exact ⟨j,hj,fun i hi => by have := cap i hi; omega⟩
  | succ n ih =>
    intro j hj small
    by_cases yes : ∃ i, p i ∧ j < i
    · obtain ⟨i,hi,e⟩ := yes
      exact ih i hi (by omega)
    · exact ⟨j,hj,fun i hi => Int.le_of_not_gt fun h => yes ⟨i,hi,h⟩⟩

/-- 只要求各节点和选定原点互有有界路径，无须给时间轴设总长度。 -/
def Anchored (r : Bounds X) (o : X) :=
  ∀ x, (∃ i, Chain r o x i) ∧ (∃ j, Chain r x o j)

def Clear (r : Bounds X) (o : X) := ∀ k, Chain r o o k → k ≤ 0

theorem earliest (a : Anchored r x) (h : Clear r x) :
    ∃ t, Schedule r t ∧ t x = 0 ∧ (∀ y, Chain r x y (t y)) ∧
      ∀ s, Schedule r s → ∀ y, s x + t y ≤ s y := by
  have maxes : ∀ y, ∃ i, Chain r x y i ∧ ∀ j, Chain r x y j → j ≤ i := by
    intro y
    obtain ⟨⟨i,hi⟩,j,hj⟩ := a y
    refine attained (Chain r x y) (-j) ?_ i hi
    intro k hk
    have := h _ (chain_join hk hj)
    omega
  let t := fun y => Classical.choose (maxes y)
  have pick (y) : Chain r x y (t y) ∧ ∀ j, Chain r x y j → j ≤ t y :=
    Classical.choose_spec (maxes y)
  refine ⟨t,?_,?_,fun y => (pick y).1,fun _ hs y => follows hs (pick y).1⟩
  · intro u v k edge
    exact (pick v).2 _ (.append (pick u).1 edge)
  · exact Int.le_antisymm (h _ (pick x).1) ((pick x).2 _ (.stay x))

theorem feasible (a : Anchored r x) : (∃ t, Schedule r t) ↔ Clear r x := by
  constructor
  · rintro ⟨t,h⟩ k p
    have := follows h p
    omega
  · intro h
    obtain ⟨t,ht,_⟩ := earliest a h
    exact ⟨t,ht⟩

/-- 若一项先后在每个相容排法中成立，必有实路径把它强制出来。 -/
theorem bound_iff (a : Anchored r x) (ok : Clear r x) (y : X) (k : Int) :
    (∀ t, Schedule r t → t x + k ≤ t y) ↔ ∃ j, Chain r x y j ∧ k ≤ j := by
  constructor
  · intro h
    obtain ⟨t,ht,hx,c,_⟩ := earliest a ok
    exact ⟨t y,c y,by have := h t ht; omega⟩
  · rintro ⟨j,p,h⟩ t ht
    have := follows ht p
    omega

/-- 先后可换时点的反见证。若反向下界不足，最早排法给出反例。 -/
theorem reversibility (a : Anchored r x) (ok : Clear r x) (y : X) :
    (∃ t, Schedule r t ∧ t y < t x) ↔ ¬∃ j, Chain r x y j ∧ 0 ≤ j := by
  rw [← bound_iff a ok]
  constructor
  · rintro ⟨t,h,lt⟩ f
    have := f t h
    omega
  · intro h
    obtain ⟨t,ht,hx,c,_⟩ := earliest a ok
    refine ⟨t,ht,?_⟩
    apply Int.lt_of_not_ge
    intro e
    apply h
    intro s hs
    have := follows hs (c y)
    omega

end Timing

namespace Evidence

/-- 按同一发作内的时点展开。一格可按模型所用精度为日、时或诊。
    没有变更依据不能自动当成相邻两格之间有连续性证据。 -/
def Reaches (start next : Nat → Prop) (r : Nat) :=
  ∃ s, start s ∧ s ≤ r ∧ ∀ t, s ≤ t → t < r → next t

def Fits (start next denied v : Nat → Prop) :=
  (∀ t, start t → v t) ∧ (∀ t, v t → next t → v (t+1)) ∧
  (∀ t, denied t → ¬ v t)

variable {start next denied v : Nat → Prop}

theorem lower (h : Fits start next denied v) {r} (p : Reaches start next r) : v r := by
  obtain ⟨s,hs,sr,links⟩ := p
  induction sr with
  | refl => exact h.1 s hs
  | @step i a ih =>
    exact h.2.1 i (ih fun j sj ji => links j sj (by omega)) (links i a (by omega))

theorem least (safe : ∀ t, denied t → ¬ Reaches start next t) :
    Fits start next denied (Reaches start next) := by
  refine ⟨fun t h => ⟨t,h,Nat.le_refl _,fun _ _ _ => by omega⟩,?_,safe⟩
  rintro t ⟨s,hs,st,path⟩ link
  refine ⟨s,hs,by omega,?_⟩
  intro j sj jt
  by_cases e : j = t
  · exact e.symm ▸ link
  · exact path j sj (by omega)

theorem consistent_iff :
    (∃ v, Fits start next denied v) ↔ ∀ t, denied t → ¬ Reaches start next t :=
  ⟨fun ⟨_,h⟩ t no a => h.2.2 t no (lower h a),fun h => ⟨_,least h⟩⟩

theorem forced_iff (ok : ∃ v, Fits start next denied v) (r : Nat) :
    (∀ v, Fits start next denied v → v r) ↔ Reaches start next r :=
  ⟨fun h => h _ (least (consistent_iff.mp ok)),fun p _ h => lower h p⟩

/-- 允许多处已有记录。新增来源真正改变必然判断，恰在覆盖至接收时点而无别路。 -/
theorem gain_iff (s r : Nat)
    (ok : ∃ v, Fits (fun t => start t ∨ t = s) next denied v) :
    ((∀ v, Fits (fun t => start t ∨ t = s) next denied v → v r) ∧
     (∃ v, Fits start next denied v ∧ ¬ v r)) ↔
      s ≤ r ∧ (∀ j, s ≤ j → j < r → next j) ∧ ¬ Reaches start next r := by
  have weak : ∃ v, Fits start next denied v := by
    obtain ⟨w,u,a,b⟩ := ok
    exact ⟨w,fun t e => u t (.inl e),a,b⟩
  rw [forced_iff ok]
  constructor
  · rintro ⟨⟨x,h,p,q⟩,_,f,n⟩
    have no : ¬ Reaches start next r := fun e => n (lower f e)
    rcases h with a | rfl
    · exact False.elim (no ⟨_,a,p,q⟩)
    · exact ⟨p,q,no⟩
  · rintro ⟨p,q,n⟩
    exact ⟨⟨s,.inr rfl,p,q⟩,_,least (consistent_iff.mp weak),n⟩

/-- 第三日与六七日以后。即使首尾和每条其他边都给足，缺一格仍不能保证连续。 -/
theorem one_gap (r hole : Nat) (left : 3 ≤ hole) (right : hole < r) :
    (∃ v, Fits (· = 3) (· ≠ hole) (fun _ => False) v ∧ ¬v r) ∧
    (∀ v, Fits (· = 3) (fun _ => True) (fun _ => False) v → v r) := by
  exact ⟨⟨(· ≤ hole), ⟨fun _ eq => by omega,fun _ le ne => by omega,by simp⟩,by omega⟩,
    fun _ h => lower h ⟨3,rfl,by omega,by simp⟩⟩

end Evidence

/-- 同日不决定事件先后，更不决定给药号。 -/
theorem two_orders (x y : Event) (same : x.episode = y.episode) (ne : x ≠ y) :
    (∃ d, Event.DayGap d x y 0) ∧ (∃ t, Event.Before t x y) ∧ (∃ t, Event.Before t y x) := by
  refine ⟨⟨fun _ => 3,same,rfl⟩,⟨fun z => if z = x then 0 else 1,same,?_⟩,
    ⟨fun z => if z = y then 0 else 1,same.symm,?_⟩⟩
  · simp [Ne.symm ne]
  · simp [ne]

theorem day_three (x y : Event) (d : Event → Nat) (hx : d x = 3) (hy : 6 ≤ d y) :
    ¬ Event.Simultaneous d x y := fun h => by have := h.2; omega

/-- 同一起点计日，两目候不能在同日，间距 3 至 5 日，每一差值都能达到。 -/
theorem eyes (gap : Nat) :
    (∃ a b : Nat, 3 ≤ a ∧ a ≤ 4 ∧ 7 ≤ b ∧ b ≤ 8 ∧ a + gap = b) ↔
    3 ≤ gap ∧ gap ≤ 5 := by
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro h
    by_cases g : gap = 3
    · exact ⟨4,7,by omega⟩
    · exact ⟨3,3 + gap,by omega⟩

namespace Sequence
variable {E : Type}

/-- 一步同时限制发作、先后、日差、剂次和后一个节点须有的记录。 -/
abbrev Step (E : Type) := E → E → Prop

def Connect : List (Step E) → E → E → Prop
  | [],x,y => x = y
  | r :: rs,x,y => ∃ z, r x z ∧ Connect rs z y

def scan : List (Step E) → (E → Prop) → E → Prop
  | [],seen => seen
  | r :: rs,seen => scan rs fun y => ∃ x, seen x ∧ r x y

theorem scan_exact (w : List (Step E)) (seen : E → Prop) (y : E) :
    scan w seen y ↔ ∃ x, seen x ∧ Connect w x y := by
  induction w generalizing seen with
  | nil => simp [scan,Connect]
  | cons r rs ih =>
    rw [scan,ih]
    constructor
    · rintro ⟨z,⟨x,h,u⟩,v⟩
      exact ⟨x,h,z,u,v⟩
    · rintro ⟨x,h,z,u,v⟩
      exact ⟨z,⟨x,h,u⟩,v⟩

/-- 再长的记录亦可分段。分界上的事件本身要相同，不能只保留两段各可行。 -/
theorem split (p q : List (Step E)) (x y : E) :
    Connect (p++q) x y ↔ ∃ z, Connect p x z ∧ Connect q z y := by
  induction p generalizing x with
  | nil => simp [Connect]
  | cons r rs ih =>
    simp only [List.cons_append,Connect]
    constructor
    · rintro ⟨a,u,v⟩
      obtain ⟨z,b,c⟩ := (ih a).mp v
      exact ⟨z,⟨a,u,b⟩,c⟩
    · rintro ⟨z,⟨a,u,b⟩,c⟩
      exact ⟨a,u,(ih a).mpr ⟨z,b,c⟩⟩

/-- 同方两服标识不同，左段只到第一服而右段只从第二服开始。 -/
theorem dose_mismatch (a x y b : E) (h : x ≠ y) :
    (∃ z, Connect [fun _ v => v = x] a z) ∧ (∃ z, Connect [fun u _ => u = y] z b) ∧
    ¬ Connect [fun _ v => v = x, fun u _ => u = y] a b := by
  simp [Connect,h]

end Sequence

/-- 在同一病程内，若违针不早于病第一天，“后五日”所指不能充当前一目候日。
    后一窗有可行排法。仅比较预断的目标日，不把气必至当成气已至。 -/
theorem fifth_day :
    (∀ a b : Nat, 1 ≤ a → a + 5 = b → ¬ (3 ≤ b ∧ b ≤ 4)) ∧
    (∀ b : Nat, 7 ≤ b → b ≤ 8 → ∃ a, 1 ≤ a ∧ a + 5 = b) := by
  constructor
  · omega
  · intro b lo hi
    exact ⟨b-5,by omega⟩

/-- 第10.3条同一个腹满程度，零表不满。复如故须有原样可比。 -/
theorem same_fullness (a b c : Nat) (less : b < a) (back : c = a) : 0 < c := by
  omega

theorem small_change (a b : Nat) (mild : a - b < a) : 0 < b := by
  omega

/-- 只给不减，没有原来已满这一项，零到零亦可。 -/
theorem no_baseline : ∃ a b : Nat, a ≤ b ∧ ¬ 0 < b := ⟨0,0,by decide⟩

namespace Reading

/-- 208条本条后件的其他完整前件已含前句的全部依据。
    因而逐项容许实见或前句可压成全用实见、全用前句两路。 -/
theorem inside {I : Type} (c : Prop) (actual said : I → Prop)
    (earlier : c → ∀ i, said i) :
    (c ∧ ∀ i, actual i ∨ said i) ↔
      (c ∧ ∀ i, actual i) ∨ (c ∧ ∀ i, said i) := by
  constructor
  · intro h
    exact .inr ⟨h.1,earlier h.1⟩
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact ⟨h,fun i => .inl (e i)⟩
    · exact ⟨h,fun i => .inr (e i)⟩

/-- 保留预测、撤去对实见的全局强制，同时给本句后段增加一条内部承接。
    每个旧模型仍可用。外部接收若另有实见仍可推断。 -/
theorem inner_only (m c q external a b : Prop)
    (global : m → a) (old : c → a → q) (other : external → a → b) :
    (c → m → q) ∧ (external → a → b) :=
  ⟨fun h v => old h (global v),other⟩

/-- 第334条未止支。预断一、预断二及便脓血的兑现分开。
    保留未止和三项判断，便脓血另可有实录。 -/
def Passage (first second third record stopped occurred spared : Prop) :=
  ¬ stopped ∧ (first → stopped) ∧ (second → stopped) ∧
    (third → occurred) ∧ (record → occurred) ∧ (occurred → spared)

theorem live (a b c note : Prop) :
    (∃ s o q, Passage a b c note s o q) ↔ ¬a ∧ ¬b := by
  constructor
  · rintro ⟨_,_,_,no,h,k,_⟩
    exact ⟨fun x => no (h x), fun y => no (k y)⟩
  · rintro ⟨ha,hb⟩
    exact ⟨False,c ∨ note,c ∨ note,id,ha,hb,Or.inl,Or.inr,id⟩

theorem throat (c note : Prop) :
    (∀ s o q, Passage False False c note s o q → q) ↔ c ∨ note := by
  constructor
  · intro h
    exact h False (c ∨ note) (c ∨ note) ⟨id,id,id,Or.inl,Or.inr,id⟩
  · rintro h _ _ _ ⟨_,_,_,u,v,w⟩
    exact w (h.elim u v)

end Reading

namespace Boundary

/-- 在同一个外给域中比较两套表。极小按包含关系判，旧反例若继续冲突必仍极小。 -/
abbrev Cases (X : Type) := (X → Prop) → Prop

variable {X : Type}

def Part (a b : X → Prop) := ∀ x, a x → b x

def Minimal (bad : Cases X) (s : X → Prop) :=
  bad s ∧ ∀ t, Part t s → bad t → Part s t

variable {old new : Cases X}

theorem retained (weaker : ∀ t, new t → old t) {s : X → Prop} (m : Minimal old s) :
    Minimal new s ↔ new s :=
  ⟨And.left,fun n => ⟨n,fun t a b => m.2 t a (weaker t b)⟩⟩

/-- 沿用已经检查的旧极小集覆盖。每个新出现的极小组严格包含某个刚消失的旧组。 -/
theorem replacement (weaker : ∀ t, new t → old t)
    (cover : ∀ t, old t → ∃ u, Part u t ∧ Minimal old u)
    {s : X → Prop} (m : Minimal new s) (changed : ¬ Minimal old s) :
    ∃ u, Part u s ∧ ¬ Part s u ∧ Minimal old u ∧ ¬ new u := by
  obtain ⟨u,sub,small⟩ := cover s (weaker s m.1)
  have ne : ¬ Part s u := by
    intro su
    have eq : s = u := funext fun x => propext ⟨su x,sub x⟩
    exact changed (eq.symm ▸ small)
  exact ⟨u,sub,ne,small,fun f => ne (m.2 u sub f)⟩

end Boundary
end MedicalHarness.Unified.ChronologicalLink
