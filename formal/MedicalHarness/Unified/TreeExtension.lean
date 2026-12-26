import MedicalHarness.Global.Semantics.Theory
import MedicalHarness.Global.Semantics.Judgment
import MedicalHarness.Studies.X10

/-! 理论间的联系沿树给出时，逐边核对全部局部模型的可扩充性。
    节点可以代表一组理论、整段病程或同一参数下的全部病例。 -/
namespace MedicalHarness.Unified.TreeExtension
open MedicalHarness.Global

universe u v w
variable {I : Type u} {X : I → Type v}

/-- 根的父节点不用。每个节点到根只需有限步，深度没有统一上界，分支数不限。 -/
structure Tree (I : Type u) where
  root : I
  parent : I → I
  depth : I → Nat
  smaller : ∀ i, i ≠ root → depth (parent i) < depth i

variable (t : Tree I)
abbrev Link (X : I → Type v) := ∀ i, X (t.parent i) → X i → Prop

def Fits (R : Link t X) (s : ∀ i, X i) :=
  ∀ i, i ≠ t.root → R i (s (t.parent i)) (s i)

def Down (R : Link t X) :=
  ∀ i, i ≠ t.root → ∀ x, ∃ y, R i x y

def Up (R : Link t X) :=
  ∀ i, i ≠ t.root → ∀ y, ∃ x, R i x y

/-- a 是旧子树中最靠近根的节点。只要求到 a 的路径留在旧子树内。 -/
def Connected (S : I → Prop) (a : I) :=
  S a ∧ ∀ i, S i → i ≠ a → i ≠ t.root ∧ S (t.parent i)

def PartialFits (R : Link t X) (S : I → Prop) (a : I)
    (s : ∀ i, S i → X i) :=
  ∀ i (hi : S i), i ≠ a → ∀ hp, R i (s (t.parent i) hp) (s i hi)

private theorem climb {P : I → Prop} (base : P t.root)
    (step : ∀ i, i ≠ t.root → P (t.parent i) → P i) (i : I) : P i := by
  by_cases hi : i = t.root
  · exact hi.symm ▸ base
  · exact step i hi (climb base step (t.parent i))
termination_by t.depth i
decreasing_by exact t.smaller i hi

private theorem min_depth {S : I → Prop} {a : I} (hc : Connected t S a) :
    ∀ i, S i → t.depth a ≤ t.depth i := by
  refine climb t (P := fun i => S i → t.depth a ≤ t.depth i) ?_ ?_
  · intro hr
    by_cases e : t.root = a
    · rw [e]; exact Nat.le_refl _
    · exact ((hc.2 _ hr e).1 rfl).elim
  · intro i _ ih hi
    by_cases e : i = a
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (hc.2 i hi e).2) (Nat.le_of_lt (t.smaller i (hc.2 i hi e).1))

open Classical in
private noncomputable def fill {R : Link t X} (d : Down t R) {S : I → Prop}
    (hc : Connected t S t.root) (s : ∀ i, S i → X i) (i : I) : X i :=
  if h : S i then s i h
  else
    have n : i ≠ t.root := fun e => h (e.symm ▸ hc.1)
    Classical.choose (d i n (fill d hc s (t.parent i)))
termination_by t.depth i
decreasing_by exact t.smaller i n

/-- 从含根的旧子树向外添加任意多个层次，只需逐边向下可扩充。 -/
theorem extend_from_root {R : Link t X} (d : Down t R) {S : I → Prop}
    (hc : Connected t S t.root) (s : ∀ i, S i → X i) (ok : PartialFits t R S t.root s) :
    ∃ w, Fits t R w ∧ ∀ i hi, w i = s i hi := by
  have same : ∀ i hi, fill t d hc s i = s i hi := by
    intro i hi
    rw [fill, dif_pos hi]
  refine ⟨fill t d hc s, ?_, same⟩
  intro i ne
  by_cases hi : S i
  · have hp := (hc.2 i hi ne).2
    rw [same i hi, same _ hp]
    exact ok i hi ne hp
  · conv => rhs; rw [fill, dif_neg hi]
    exact Classical.choose_spec (d i ne (fill t d hc s (t.parent i)))

/-- 连通旧子树可以是无限的。先向上补到根，再向下补齐其余分支。
    保持的是整个旧赋值，非逐个节点另找不同的整体。 -/
theorem extend_connected {R : Link t X} (d : Down t R) (u : Up t R) (a : I)
    (S : I → Prop) (hc : Connected t S a) (s : ∀ i, S i → X i) (ok : PartialFits t R S a s) :
    ∃ w, Fits t R w ∧ ∀ i hi, w i = s i hi := by
  classical
  induction a using climb t generalizing S with
  | base => exact extend_from_root t d hc s ok
  | step a ne ih =>
    let p := t.parent a
    have outside : ¬ S p := fun hp =>
      Nat.not_le_of_lt (t.smaller a ne) (min_depth t hc p hp)
    obtain ⟨b, hb⟩ := u a ne (s a hc.1)
    let C (i : I) := S i ∨ i = p
    let f (i : I) (hi : C i) : X i :=
      if h : S i then s i h else (hi.resolve_left h).symm ▸ b
    have orig (i) (hi : S i) : f i (.inl hi) = s i hi := dif_pos hi
    have atp : f p (.inr rfl) = b := by simp [f, outside]
    have closed : Connected t C p := by
      refine ⟨.inr rfl, ?_⟩
      intro i hi np
      by_cases e : i = a
      · subst i; exact ⟨ne, .inr rfl⟩
      · obtain ⟨nr, hp⟩ := hc.2 i (hi.resolve_right np) e
        exact ⟨nr, .inl hp⟩
    have good : PartialFits t R C p f := by
      intro i hi np hp
      have old := hi.resolve_right np
      rw [orig i old]
      by_cases e : i = a
      · subst i
        rw [atp]
        exact hb
      · have h := (hc.2 i old e).2
        rw [orig _ h]
        exact ok _ old e h
    obtain ⟨w, hw, he⟩ := ih C closed f good
    exact ⟨w, hw, fun i hi => (he i (.inl hi)).trans (orig i hi)⟩

/-- 任意节点的完整恢复与每条边双向支持等价。局部模型集可空，非空另验。 -/
theorem all_projections_iff (R : Link t X) :
    (∀ i, ExactProjection (fun _ : X i => True) (Fits t R) (fun w => w i)) ↔
      Down t R ∧ Up t R := by
  constructor
  · intro h
    constructor
    · intro i ne x
      obtain ⟨s, hs, rfl⟩ := (h _ x).mp trivial
      exact ⟨_, hs i ne⟩
    · intro i ne y
      obtain ⟨s, hs, rfl⟩ := (h _ y).mp trivial
      exact ⟨_, hs i ne⟩
  · rintro ⟨d,u⟩ a x
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    let s (i : I) (e : i = a) : X i := e.symm ▸ x
    obtain ⟨w, hw, he⟩ := extend_connected t d u a (· = a)
      ⟨rfl, fun _ e n => (n e).elim⟩ s (fun _ e n => (n e).elim)
    exact ⟨w, hw, he a rfl⟩

theorem possible_iff_root {R : Link t X} (d : Down t R) :
    Possible (Fits t R) ↔ Nonempty (X t.root) := by
  constructor
  · exact fun ⟨w, _⟩ => ⟨w t.root⟩
  · rintro ⟨x⟩
    obtain ⟨w, hw, _⟩ := extend_from_root t d (S := (· = t.root))
      ⟨rfl, fun _ h n => (n h).elim⟩ (fun _ e => e.symm ▸ x)
      (fun _ h n => (n h).elim)
    exact ⟨w, hw⟩

/-- 复用全局语义的非空必然、可达判据。q 可同时询问一组相依的判断。 -/
theorem conservative {R : Link t X} (d : Down t R) (u : Up t R)
    (i : I) (q : X i → Prop) :
    (Forced (fun _ => True) q ↔ Forced (Fits t R) (fun w => q (w i))) ∧
    (Reachable (fun _ => True) q ↔ Reachable (Fits t R) (fun w => q (w i))) :=
  let e := (all_projections_iff t R).mpr ⟨d,u⟩ i
  ⟨projection_forced e q, projection_reachable e q⟩

/-- 每个保留的值在每条邻边的对端都能找到同样被保留的支持者。 -/
def Stable (R : Link t X) (A : ∀ i, X i → Prop) :=
  (∀ i, i ≠ t.root → ∀ x, A (t.parent i) x → ∃ y, A i y ∧ R i x y) ∧
  (∀ i, i ≠ t.root → ∀ y, A i y → ∃ x, A (t.parent i) x ∧ R i x y)

def Live (R : Link t X) (i : I) (x : X i) :=
  ∃ s, Fits t R s ∧ s i = x

/-- 即使原关系没有双向支持，所有整体的投影仍是唯一最大的稳定子族。
    此处不假定反复删除无支持值能在有限步、甚至在前 ω 步完成。 -/
theorem largest_stable (R : Link t X) :
    Stable t R (Live t R) ∧
    ∀ A, Stable t R A → ∀ i x, A i x → Live t R i x := by
  constructor
  · constructor
    · rintro i hi _ ⟨s, hs, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, hs i hi⟩
    · rintro i hi _ ⟨s, hs, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, hs i hi⟩
  · intro A h i x hx
    let Y (j) := {y : X j // A j y}
    let Q : Link t Y := fun j p y => R j p.val y.val
    have d : Down t Q := by
      intro j ne y
      obtain ⟨z, hz, hz'⟩ := h.1 j ne _ y.property
      exact ⟨⟨z,hz⟩,hz'⟩
    have u : Up t Q := by
      intro j ne y
      obtain ⟨z, hz, hz'⟩ := h.2 j ne _ y.property
      exact ⟨⟨z,hz⟩,hz'⟩
    obtain ⟨s, hs, he⟩ := ((all_projections_iff t Q).mpr ⟨d,u⟩ i ⟨x,hx⟩).mp trivial
    exact ⟨fun j => (s j).val, hs, congrArg Subtype.val he⟩

section RunningIntersection
variable {K : Type w} (scope : I → K → Prop)

/-- 只沿两端都提到指定坐标的边走。 -/
inductive Via (seen : I → Prop) (start : I) : I → Prop
  | here : Via seen start start
  | down {i} : Via seen start (t.parent i) → i ≠ t.root →
      seen (t.parent i) → seen i → Via seen start i
  | up {i} : Via seen start i → i ≠ t.root →
      seen (t.parent i) → seen i → Via seen start (t.parent i)

def Running :=
  ∀ k i j, scope i k → scope j k → Via t (fun l => scope l k) i j

private theorem via_equal {Y : Type v} {seen : I → Prop} {i j : I}
    (path : Via t seen i j) (f : ∀ a, seen a → Y)
    (edge : ∀ a, a ≠ t.root → ∀ hp ha, f (t.parent a) hp = f a ha)
    (hi : seen i) (hj : seen j) : f i hi = f j hj := by
  induction path with
  | here => rfl
  | down _ ne hp ha ih => exact (ih hp).trans (edge _ ne hp ha)
  | up _ ne hp ha ih => exact (ih ha).trans (edge _ ne hp ha).symm

/-- 连续交集条件正是“边上相等必能传到所有重叠”的普遍结构条件。
    反向只需两个值，按同一坐标上的可达分量赋值。 -/
theorem running_iff_binary :
    Running t scope ↔
      ∀ k (f : I → Bool),
        (∀ a, a ≠ t.root → scope (t.parent a) k → scope a k → f (t.parent a) = f a) →
        ∀ i j, scope i k → scope j k → f i = f j := by
  classical
  constructor
  · intro h k f e i j hi hj
    exact via_equal t (h k i j hi hj) (fun a _ => f a) e hi hj
  · intro h k i j hi hj
    let P := Via t (fun l => scope l k) i
    let f (a) := if P a then true else false
    have e : ∀ a, a ≠ t.root → scope (t.parent a) k → scope a k →
        f (t.parent a) = f a := by
      intro a ne hp ha
      have iffP : P (t.parent a) ↔ P a :=
        ⟨fun p => .down p ne hp ha, fun p => .up p ne hp ha⟩
      simp only [f, iffP]
    have out := h k f e i j hi hj
    have start : P i := .here
    simpa [f, start] using out

end RunningIntersection

section NaturalJoin
variable {K : Type w} {scope : I → K → Prop} {V : K → Type v}

/-- 各列值域可以不同。共同赋值只给已覆盖的坐标，不预设每种值域都有默认元。 -/
abbrev Row (S : I → K → Prop) (D : K → Type v) (i : I) := ∀ k, S i k → D k
abbrev World (S : I → K → Prop) (D : K → Type v) := ∀ k, (∃ i, S i k) → D k
abbrev Rules (S : I → K → Prop) (D : K → Type v) := ∀ i, Row S D i → Prop

def cut (g : World scope V) (i : I) : Row scope V i :=
  fun k h => g k ⟨i,h⟩

def Joint (A : Rules scope V) (g : World scope V) := ∀ i, A i (cut g i)
abbrev Allowed (A : Rules scope V) (i : I) := {x // A i x}

def overlap (A : Rules scope V) : Link t (Allowed A) :=
  fun _ x y => ∀ k hp hi, x.val k hp = y.val k hi

private theorem cut_fits (A : Rules scope V) (g : World scope V) (hg : Joint A g) :
    Fits t (overlap t A) (fun i => ⟨cut g i, hg i⟩) :=
  fun _ _ _ _ _ => rfl

/-- 整组局部行恰在每条边的所有共有列一致时能拼成一个共同赋值。
    共同赋值唯一，局部答案没有另设储存位置。 -/
theorem join_exact (run : Running t scope) (A : Rules scope V) (s : ∀ i, Allowed A i) :
    Fits t (overlap t A) s ↔
    ∃ g : World scope V, Joint A g ∧ (∀ i, cut g i = (s i).val) ∧
      ∀ g' : World scope V, (∀ i, cut g' i = (s i).val) → g' = g := by
  constructor
  · intro edge
    let g : World scope V := fun k h => (s (Classical.choose h)).val k (Classical.choose_spec h)
    have eq : ∀ i, cut g i = (s i).val := by
      intro i
      funext k hi
      let h : ∃ j, scope j k := ⟨i,hi⟩
      exact via_equal t (run k _ _ (Classical.choose_spec h) hi)
        (fun j => (s j).val k) (fun j ne => edge j ne k) (Classical.choose_spec h) hi
    refine ⟨g, fun i => (eq i).symm ▸ (s i).property, eq, ?_⟩
    intro g' e'
    funext k h
    obtain ⟨i,hi⟩ := h
    exact congrFun (congrFun ((e' i).trans (eq i).symm) k) hi
  · rintro ⟨g,_,e,_⟩ i _ k hp hi
    change (s (t.parent i)).val k hp = (s i).val k hi
    rw [← e, ← e]
    rfl

/-- 原语义的精确投影条件，化为树上各边双向支持。 -/
theorem join_projections_iff (run : Running t scope) (A : Rules scope V) :
    (∀ i, ExactProjection (A i) (Joint A) (fun g => cut g i)) ↔
      Down t (overlap t A) ∧ Up t (overlap t A) := by
  rw [← all_projections_iff]
  constructor
  · intro h i x
    obtain ⟨g,hg,e⟩ := (h i x.val).mp x.property
    exact ⟨fun _ => ⟨_,cut_fits t A g hg,Subtype.ext e⟩,fun _ => trivial⟩
  · intro h i x
    constructor
    · intro hx
      obtain ⟨s,hs,he⟩ := (h i ⟨x,hx⟩).mp trivial
      obtain ⟨g,hg,e,_⟩ := (join_exact t run A s).mp hs
      exact ⟨g,hg,(e i).trans (congrArg Subtype.val he)⟩
    · rintro ⟨g,hg,rfl⟩
      exact hg i

/-- 每条边向下可扩时，存在性只需检验根。 -/
theorem join_possible (run : Running t scope) (A : Rules scope V)
    (d : Down t (overlap t A)) :
    Possible (Joint A) ↔ Possible (A t.root) := by
  constructor
  · exact fun ⟨g,hg⟩ => ⟨_,hg _⟩
  · rintro ⟨x,hx⟩
    obtain ⟨s,hs⟩ := (possible_iff_root t d).mpr ⟨⟨x,hx⟩⟩
    obtain ⟨g,hg,_⟩ := (join_exact t run A s).mp hs
    exact ⟨g,hg⟩

/-- 固定这棵树后，若“各表非空且各边双向支持”要对任意布尔表保证有共同解，
    连续交集也是必要条件。断开的同一列可用各只有一行的表作证。 -/
theorem universal_join_iff (S : I → K → Prop) :
    Running t S ↔
      ∀ A : Rules S (fun _ => Bool), (∀ i, Possible (A i)) →
        Down t (overlap t A) → Up t (overlap t A) → Possible (Joint A) := by
  classical
  constructor
  · exact fun run A nonempty d _ => (join_possible t run A d).mpr (nonempty _)
  · intro sound
    apply (running_iff_binary t S).mpr
    intro k f edge i j hi hj
    let row (a : I) : Row S (fun _ => Bool) a := fun l _ => if l = k then f a else false
    let A : Rules S (fun _ => Bool) := fun a x => x = row a
    let only (a) : Allowed A a := ⟨row a,rfl⟩
    have fit : Fits t (overlap t A) only := by
      intro a ne l hp ha
      change (if l = k then f (t.parent a) else false) = (if l = k then f a else false)
      by_cases h : l = k
      · subst l; simp [edge a ne hp ha]
      · simp [h]
    have d : Down t (overlap t A) := by
      intro a ne x
      have h : x = only (t.parent a) := Subtype.ext x.property
      exact ⟨_,h.symm ▸ fit a ne⟩
    have u : Up t (overlap t A) := by
      intro a ne y
      have h : y = only a := Subtype.ext y.property
      exact ⟨_,h.symm ▸ fit a ne⟩
    obtain ⟨g,hg⟩ := sound A (fun a => ⟨row a,rfl⟩) d u
    have value (a) (ha : S a k) : g k ⟨a,ha⟩ = f a := by
      have eq : cut g a = row a := hg a
      simpa [cut,row] using congrFun (congrFun eq k) ha
    exact (value _ hi).symm.trans (value _ hj)

/-- 若一组有环约束能装入同一节点，原理论的恢复只需在该节点内部再核。
    映射 p 可遗忘该节点的其余列。 -/
theorem within_node_iff {Y : Type v} (run : Running t scope) (A : Rules scope V)
    (d : Down t (overlap t A)) (u : Up t (overlap t A))
    (i : I) (p : Row scope V i → Y) (T : Theory Y) :
    ExactProjection T (Joint A) (fun g => p (cut g i)) ↔ ExactProjection T (A i) p := by
  have e := (join_projections_iff t run A).mpr ⟨d,u⟩ i
  have eq (y) : (∃ g, Joint A g ∧ p (cut g i) = y) ↔ (∃ x, A i x ∧ p x = y) := by
    constructor
    · exact fun ⟨g,hg,h⟩ => ⟨_,hg i,h⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨g,hg,rfl⟩ := (e x).mp hx
      exact ⟨g,hg,h⟩
  exact ⟨fun h y => (h y).trans (eq y),fun h y => (h y).trans (eq y).symm⟩

/-- 任意连通旧节点组的整组行，都可原样保留在同一个共同赋值中。 -/
theorem connected_join (run : Running t scope) (A : Rules scope V)
    (d : Down t (overlap t A)) (u : Up t (overlap t A))
    {S : I → Prop} {a : I} (hc : Connected t S a)
    (s : ∀ i, S i → Allowed A i) (ok : PartialFits t (overlap t A) S a s) :
    ∃ g, Joint A g ∧ ∀ i hi, cut g i = (s i hi).val := by
  obtain ⟨w,hw,he⟩ := extend_connected t d u a S hc s ok
  obtain ⟨g,hg,e,_⟩ := (join_exact t run A w).mp hw
  exact ⟨g,hg,fun i hi => (e i).trans (congrArg Subtype.val (he i hi))⟩

/-- 下行支持须在同一个参数、同一个输入下核对。已有根理论的全域补全可原样提升。 -/
theorem uniform_iff_root {Θ : Type u} {B : Type w} (run : Running t scope) (D : B → Prop)
    (A : Θ → B → Rules scope V)
    (d : ∀ p b, D b → Down t (overlap t (A p b))) :
    Uniform D (fun p b => Joint (A p b)) ↔ Uniform D (fun p b => A p b t.root) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,fun b hb => (join_possible t run (A p b) (d p b hb)).mp (h b hb)⟩
  · rintro ⟨p,h⟩
    exact ⟨p,fun b hb => (join_possible t run (A p b) (d p b hb)).mpr (h b hb)⟩

end NaturalJoin

section FiniteTests

/-- 任意有限组的检验可同时通过，且可用的参数只剩明列的有限个时，
    至少一个参数能固定下来。Q 必须在删减检验时保持。 -/
theorem finite_choice {P : Type v} (pool : List P) (Q : P → List I → Prop)
    (weaken : ∀ p F G, (∀ i ∈ F, i ∈ G) → Q p G → Q p F)
    (test : ∀ F, ∃ p ∈ pool, Q p F) : ∃ p ∈ pool, ∀ F, Q p F := by
  induction pool with
  | nil => obtain ⟨_,h,_⟩ := test []; simp at h
  | cons p ps ih =>
    by_cases hp : ∀ F, Q p F
    · exact ⟨p, List.mem_cons_self, hp⟩
    obtain ⟨F, hf⟩ := Classical.not_forall.mp hp
    have tail : ∀ G, ∃ a ∈ ps, Q a G := by
      intro G
      obtain ⟨a,ha,h⟩ := test (F ++ G)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (hf (weaken _ F _ (fun _ e => List.mem_append_left _ e) h)).elim
      · exact ⟨a,ha,weaken _ G _ (fun _ e => List.mem_append_right _ e) h⟩
    obtain ⟨a,ha,h⟩ := ih tail
    exact ⟨a,List.mem_cons_of_mem _ ha,h⟩

/-- 每个参数只需留一个反输入。故有限候选的无共同参数证明可以压到候选数以内。 -/
theorem small_obstruction {P : Type v} (pool : List P) (ok : P → I → Prop)
    (bad : ¬∃ p ∈ pool, ∀ i, ok p i) :
    ∃ F : List I, F.length ≤ pool.length ∧ ¬∃ p ∈ pool, ∀ i ∈ F, ok p i := by
  induction pool with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons p ps ih =>
    obtain ⟨i,hi⟩ := Classical.not_forall.mp
      (show ¬∀ i, ok p i from fun h => bad ⟨p,List.mem_cons_self,h⟩)
    obtain ⟨F,hF,no⟩ := ih (fun ⟨a,ha,h⟩ => bad ⟨a,List.mem_cons_of_mem _ ha,h⟩)
    refine ⟨i :: F,Nat.succ_le_succ hF,?_⟩
    rintro ⟨a,ha,h⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hi (h i List.mem_cons_self)
    · exact no ⟨a,ha,fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

def Tested (R : Link t X) (F : List I) (s : ∀ i, X i) :=
  ∀ i ∈ F, i ≠ t.root → R i (s (t.parent i)) (s i)

def Survives (R : Link t X) (i : I) (x : X i) :=
  ∀ F, ∃ s, Tested t R F s ∧ s i = x

/-- 容许值域无限，只须固定父值后，有限组检验能把下一步的选择压到有限表内。
    表和所需检验都可依赖节点与父值，无须统一上界。 -/
def FiniteBranch (R : Link t X) :=
  ∀ i, i ≠ t.root → ∀ x : X (t.parent i), ∃ F : List I, ∃ pool : List (X i),
    ∀ s, Tested t R F s → s (t.parent i) = x → R i x (s i) → s i ∈ pool

private theorem pass_to_child {R : Link t X} (bound : FiniteBranch t R)
    (i : I) (ne : i ≠ t.root) (x : X (t.parent i)) (hx : Survives t R (t.parent i) x) :
    ∃ y, Survives t R i y ∧ R i x y := by
  obtain ⟨F,pool,cap⟩ := bound i ne x
  let Q (y : X i) (G : List I) := R i x y ∧ ∃ s, Tested t R G s ∧ s i = y
  have mono : ∀ y A B, (∀ j ∈ A, j ∈ B) → Q y B → Q y A := by
    rintro y A B sub ⟨e,s,hs,ey⟩
    exact ⟨e,s,fun j hj => hs j (sub j hj),ey⟩
  have each : ∀ G, ∃ y ∈ pool, Q y G := by
    intro G
    obtain ⟨s,hs,ex⟩ := hx (i :: (F ++ G))
    have edge := hs _ List.mem_cons_self ne
    rw [ex] at edge
    have left : Tested t R F s :=
      fun j h => hs j (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have right : Tested t R G s :=
      fun j h => hs j (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    exact ⟨s i,cap s left ex edge,edge,s,right,rfl⟩
  obtain ⟨y,_,h⟩ := finite_choice pool Q mono each
  exact ⟨y,fun G => (h G).2,(h []).1⟩

/-- 不要求根取值域有限。若能把同一个根值固定到每组有限检验，就能固定到整棵树。 -/
theorem fixed_root_iff {R : Link t X} (bound : FiniteBranch t R) (x : X t.root) :
    Survives t R t.root x ↔ Live t R t.root x := by
  constructor
  · intro hx
    let Y (i) := {y : X i // Survives t R i y}
    let Q : Link t Y := fun i p y => R i p.val y.val
    have d : Down t Q := by
      intro i ne y
      obtain ⟨z,hz,e⟩ := pass_to_child t bound i ne _ y.property
      exact ⟨⟨z,hz⟩,e⟩
    let z : Y t.root := ⟨x,hx⟩
    obtain ⟨s,hs,he⟩ := extend_from_root t d (S := (· = t.root))
      ⟨rfl, fun _ h n => (n h).elim⟩ (fun _ e => e.symm ▸ z)
      (fun _ h n => (n h).elim)
    exact ⟨fun i => (s i).val,hs,congrArg Subtype.val (he t.root rfl)⟩
  · rintro ⟨s,hs,e⟩ F
    exact ⟨s,fun i _ => hs i,e⟩

/-- 根也能用有限检验束缚到有限表时，任意有限边集各有解足以推出共同解。 -/
theorem finite_to_global {R : Link t X} (bound : FiniteBranch t R)
    (cap : ∃ F : List I, ∃ pool : List (X t.root),
      ∀ s, Tested t R F s → s t.root ∈ pool) :
    (∀ G, Possible (Tested t R G)) ↔ Possible (Fits t R) := by
  constructor
  · intro test
    obtain ⟨F,pool,lim⟩ := cap
    let Q (x : X t.root) (G : List I) := ∃ s, Tested t R G s ∧ s t.root = x
    have mono : ∀ x A B, (∀ j ∈ A, j ∈ B) → Q x B → Q x A := by
      rintro x A B sub ⟨s,hs,ex⟩
      exact ⟨s,fun j hj => hs j (sub j hj),ex⟩
    have each : ∀ G, ∃ x ∈ pool, Q x G := by
      intro G
      obtain ⟨s,hs⟩ := test (F ++ G)
      exact ⟨_,lim s (fun i h => hs i (List.mem_append_left _ h)),
        s,fun i h => hs i (List.mem_append_right _ h),rfl⟩
    obtain ⟨x,_,hx⟩ := finite_choice pool Q mono each
    obtain ⟨s,hs,_⟩ := (fixed_root_iff t bound x).mp hx
    exact ⟨s,hs⟩
  · rintro ⟨s,hs⟩ G
    exact ⟨s, fun i _ => hs i⟩
end FiniteTests

section Unbounded

def ray : Tree Nat where
  root := 0
  parent := Nat.pred
  depth := id
  smaller := by intro i hi; simp only [id, Nat.pred_eq_sub_one]; omega

/-- 若 shifted，则根固定为零，第一步任取自然数。其余各步严格减一。 -/
def descent (shifted : Bool) : Link ray (fun _ => Nat) :=
  fun i p y => if shifted = true ∧ i = 1 then p = 0 else p = y + 1

private theorem in_sum {i : Nat} {F : List Nat} (h : i ∈ F) : i ≤ F.sum := by
  induction F with
  | nil => simp at h
  | cons a F ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem finite_descent (b : Bool) (F : List Nat) :
    ∃ s, Tested ray (descent b) F s ∧ (b = true → s 0 = 0) := by
  let s (i : Nat) := if b = true ∧ i = 0 then 0 else F.sum - i
  refine ⟨s, ?_, fun h => by simp [s,h]⟩
  intro i hi ne
  have le := in_sum hi
  change i ≠ 0 at ne
  change (if b = true ∧ i = 1 then s i.pred = 0 else s i.pred = s i + 1)
  split
  · next h => simp [s,h.1,h.2]
  · next h =>
    have hp : ¬(b = true ∧ i.pred = 0) := by
      rintro ⟨hb,he⟩
      rw [Nat.pred_eq_sub_one] at he
      exact h ⟨hb,by omega⟩
    simp only [s,if_neg hp,if_neg (show ¬(b = true ∧ i = 0) from fun p => ne p.2)]
    rw [Nat.pred_eq_sub_one]
    omega

private theorem no_descent (b : Bool) : ¬Possible (Fits ray (descent b)) := by
  rintro ⟨s,hs⟩
  have decrease (n : Nat) : s (n+1) = s (n+2) + 1 := by
    have h := hs (n+2) (by simp [ray])
    simpa [descent,ray] using h
  have h (n : Nat) : s 1 = s (n+1) + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      change s 1 = s (n+2) + (n+1)
      have := decrease n
      omega
  have := h (s 1 + 1)
  omega

/-- 共享自然数 θ 在长度 n 的前缀上可用当且仅当 θ ≥ n。
    一个 θ 不能适用于所有前缀。 -/
theorem prefix_iff (n θ : Nat) :
    (∃ s, Tested ray (descent false) (List.range (n+1)) s ∧ s 0 = θ) ↔ n ≤ θ := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    have step (m : Nat) (hm : m < n) : s m = s (m+1) + 1 := by
      simpa [ray,descent] using hs (m+1) (List.mem_range.mpr (by omega)) (by simp [ray])
    have e (m : Nat) (hm : m ≤ n) : s 0 = s m + m := by
      induction m with
      | zero => simp
      | succ m ih => have := step m (by omega); have := ih (by omega); omega
    have := e n (Nat.le_refl _)
    omega
  · intro h
    refine ⟨fun i => θ - i, ?_, by simp⟩
    intro i hi ne
    have := List.mem_range.mp hi
    change i ≠ 0 at ne
    change θ - i.pred = θ - i + 1
    rw [Nat.pred_eq_sub_one]
    omega

/-- 两个有限性条件分别不能直接删去。第二例甚至有一个固定的根能通过每次有限检验。 -/
theorem compactness_limits :
    (FiniteBranch ray (descent false) ∧ (∀ F, Possible (Tested ray (descent false) F)) ∧
      ¬Possible (Fits ray (descent false))) ∧
    ((∀ s, Tested ray (descent true) [1] s → s 0 = 0) ∧
      Survives ray (descent true) 0 0 ∧ ¬FiniteBranch ray (descent true) ∧
      ¬Possible (Fits ray (descent true))) := by
  have survive : Survives ray (descent true) 0 0 := by
    intro F
    obtain ⟨s,h,e⟩ := finite_descent true F
    exact ⟨s,h,e rfl⟩
  refine ⟨⟨?_,?_,no_descent false⟩,⟨?_,survive,?_,no_descent true⟩⟩
  · intro i _ x
    refine ⟨[],[x-1],?_⟩
    intro s _ _ e
    change x = s i + 1 at e
    simp [e]
  · intro F
    obtain ⟨s,h,_⟩ := finite_descent false F
    exact ⟨s,h⟩
  · exact fun _ h => h 1 List.mem_cons_self (by decide)
  · intro finite
    obtain ⟨s,h,_⟩ := (fixed_root_iff ray finite 0).mp survive
    exact no_descent true ⟨s,h⟩
end Unbounded

section Reversible

/-- 有环时另考察有独立依据的可逆换算。两点间可有多条换算，允许自环。
    多值或丢信息的分类不自动具备这里的互逆前提。 -/
structure Network (X : I → Type v) where
  edge : I → I → Type w
  go : ∀ {i j}, edge i j → X i → X j
  back : ∀ {i j}, edge i j → X j → X i
  undo : ∀ {i j} (e : edge i j) x, back e (go e x) = x
  redo : ∀ {i j} (e : edge i j) y, go e (back e y) = y

variable {G : Network X} {i j : I}

inductive Route (G : Network.{u,v,w} X) : I → I → Type (max u w)
  | stay (i) : Route G i i
  | along {i j} : G.edge i j → Route G i j
  | against {i j} : G.edge i j → Route G j i
  | chain {i j k} : Route G i j → Route G j k → Route G i k

def travel {i j : I} : Route G i j → X i → X j
  | .stay _ => id
  | .along e => G.go e
  | .against e => G.back e
  | .chain p q => travel q ∘ travel p

def reverse {i j : I} : Route G i j → Route G j i
  | .stay a => .stay a
  | .along e => .against e
  | .against e => .along e
  | .chain p q => .chain (reverse q) (reverse p)

theorem retrace (p : Route G i j) (x : X j) : travel p (travel (reverse p) x) = x := by
  induction p with
  | stay => rfl
  | along e => exact G.redo e x
  | against e => exact G.undo e x
  | chain p q hp hq => simp only [travel,reverse,Function.comp_apply,hp,hq]

def Respects (N : Network X) (s : ∀ i, X i) :=
  ∀ i j (e : N.edge i j), N.go e (s i) = s j

theorem follow {s : ∀ i, X i} (h : Respects G s) (p : Route G i j) :
    travel p (s i) = s j := by
  induction p with
  | stay => rfl
  | along e => exact h _ _ e
  | against e => exact (congrArg (G.back e) (h _ _ e)).symm.trans (G.undo e _)
  | chain p q hp hq => exact (congrArg (travel q) hp).trans hq

/-- 任意大小的连通可逆网络中，某个给定值能扩充，当且仅当全部有限闭路保持它。
    无须把每条闭路都假定为恒等。 -/
theorem circuit_iff {r : I} (reach : ∀ a, Nonempty (Route G r a)) (x : X r) :
    (∃ s, Respects G s ∧ s r = x) ↔ ∀ p : Route G r r, travel p x = x := by
  constructor
  · rintro ⟨s,hs,rfl⟩ p
    exact follow hs p
  · intro loops
    have independent {a} (p q : Route G r a) : travel p x = travel q x :=
      (retrace q (travel p x)).symm.trans
        (congrArg (travel q) (loops (.chain p (reverse q))))
    let path (a) := Classical.choice (reach a)
    exact ⟨fun a => travel (path a) x,
      fun a b e => independent (.chain (path a) (.along e)) (path b),
      independent (path r) (.stay r)⟩

/-- 恢复每个节点的每个值要求所有闭路在根的整个值域上恒等。
    一条固定起点的共同赋值若存在就唯一。 -/
theorem network_projections_iff {r : I} (reach : ∀ a, Nonempty (Route G r a)) :
    (∀ a, ExactProjection (fun _ : X a => True) (Respects G) (fun s => s a)) ↔
    ∀ p : Route G r r, travel p = id := by
  constructor
  · intro all p
    funext x
    exact (circuit_iff reach x).mp ((all r x).mp trivial) p
  · intro loops a y
    obtain ⟨p⟩ := reach a
    obtain ⟨s,hs,e⟩ := (circuit_iff reach (travel (reverse p) y)).mpr
      (fun q => congrFun (loops q) _)
    exact ⟨fun _ => ⟨s,hs,(follow hs p).symm.trans
      ((congrArg (travel p) e).trans (retrace p y))⟩,fun _ => trivial⟩

theorem determined_at_root {r : I} (reach : ∀ a, Nonempty (Route G r a))
    {s z : ∀ i, X i} (hs : Respects G s) (hz : Respects G z) (e : s r = z r) :
    s = z := by
  funext a
  obtain ⟨p⟩ := reach a
  exact (follow hs p).symm.trans ((congrArg (travel p) e).trans (follow hz p))

end Reversible

section Sharp

/-- 两张表共享中间列，要求任意一行能和另一张表的某行相接，两个方向都验。 -/
def PairOK (A B : Bool → Bool → Prop) :=
  (∀ x y, A x y → ∃ z, B y z) ∧ (∀ y z, B y z → ∃ x, A x y)

/-- 三个二列关系各非空，每两个合用仍保留对方全部行，三者合用却没有一行。
    每个配对同时是撤去剩余一表后的完整恢复证据。 -/
theorem triangle :
    (∃ x y : Bool, x = y) ∧ (∃ x y : Bool, x ≠ y) ∧
    PairOK Eq Eq ∧ PairOK Eq Ne ∧ PairOK Ne Eq ∧
    ¬∃ x y z : Bool, x = y ∧ y = z ∧ z ≠ x := by
  refine ⟨⟨true,true,rfl⟩,⟨true,false,by decide⟩,
    ⟨fun _ y _ => ⟨y,rfl⟩,fun y _ _ => ⟨y,rfl⟩⟩,
    ⟨fun _ y _ => ⟨!y,by cases y <;> decide⟩,fun y _ _ => ⟨y,rfl⟩⟩,
    ⟨fun _ y _ => ⟨y,rfl⟩,fun y _ _ => ⟨!y,by cases y <;> decide⟩⟩,?_⟩
  rintro ⟨_,_,_,rfl,rfl,h⟩
  exact h rfl

/-- 一向可接不保证反向。即使每个根值能延伸，新节点也可能损失局部值。 -/
theorem outward_only :
    let R : Link ray (fun _ => Bool) := fun _ _ y => y = false
    Down ray R ∧ (∀ b, Live ray R 0 b) ∧ ¬Live ray R 1 true := by
  intro R
  refine ⟨fun _ _ _ => ⟨false,rfl⟩,?_,?_⟩
  · intro b
    exact ⟨fun i => if i = 0 then b else false,fun _ h => if_neg h,if_pos rfl⟩
  · rintro ⟨s,h,e⟩
    exact Bool.noConfusion (e.symm.trans (h 1 (by decide)))

/-- 不连通的预赋值虽可各自延伸，整组未必如此。 -/
theorem disconnected_pins :
    let R : Link ray (fun _ => Bool) := fun _ x y => x = y
    Down ray R ∧ Up ray R ∧ Live ray R 0 true ∧ Live ray R 2 false ∧
    ¬∃ s, Fits ray R s ∧ s 0 = true ∧ s 2 = false := by
  intro R
  refine ⟨fun _ _ x => ⟨x,rfl⟩,fun _ _ x => ⟨x,rfl⟩,
    ⟨fun _ => true,fun _ _ => rfl,rfl⟩,⟨fun _ => false,fun _ _ => rfl,rfl⟩,?_⟩
  rintro ⟨s,h,a,b⟩
  exact Bool.noConfusion (((a.symm.trans (h 1 (by decide))).trans (h 2 (by decide))).trans b)

end Sharp

namespace Wuling
open MedicalHarness.Studies

/-! 复用 X10 中《金匮要略》第 13.4 条和《伤寒论》第 71 条的判据。
    只比较已核在太阳病域内的同次记录。false 为金匮视图，true 为伤寒视图。
    列 false 为四项证据，列 true 为“发汗后”的证据。列中只放观察，不放规则答案。 -/

abbrev Signs := Bool × Bool × Bool × Bool
variable {E : Type u}

def texts : Tree Bool where
  root := false
  parent := fun _ => false
  depth := fun i => if i then 1 else 0
  smaller := by intro i hi; cases i <;> simp_all

def sees (i k : Bool) := i = true ∨ k = false
def column (E : Type u) : Bool → Type u
  | false => E → Signs
  | true => E → Bool

theorem running : Running texts sees := by
  intro k i j hi hj
  cases i <;> cases j
  · exact .here
  · exact .down .here (by decide) hi hj
  · exact .up (i := true) .here (by decide) hj hi
  · exact .here

def panel (r : E → Signs) (a : E → Bool) : World sees (column E)
  | false, _ => r
  | true, _ => a

def records (g : World sees (column E)) : E → Signs := g false ⟨false,.inr rfl⟩
def previous (g : World sees (column E)) : E → Bool := g true ⟨true,.inl rfl⟩

/-- C 约束整组四候记录。H 可含跨诊次的病史依赖，不能逐条挑选来代替联合可行。 -/
def books (C : (E → Signs) → Prop) (H : (E → Signs) → (E → Bool) → Prop) :
    Rules sees (column E)
  | false, x => C (x false (.inr rfl))
  | true, x => C (x false (.inr rfl)) ∧ H (x false (.inr rfl)) (x true (.inl rfl))

theorem books_iff (C : (E → Signs) → Prop) (H : (E → Signs) → (E → Bool) → Prop)
    (g : World sees (column E)) :
    Joint (books C H) g ↔ C (records g) ∧ H (records g) (previous g) := by
  constructor
  · exact fun h => h true
  · intro h i
    cases i
    · exact h.1
    · exact h

/-- 同一组已对齐记录上的精确接入条件。此处的全称量词遍历整批四候资料。 -/
theorem projection_iff_history (C : (E → Signs) → Prop)
    (H : (E → Signs) → (E → Bool) → Prop) :
    (∀ i, ExactProjection (books C H i) (Joint (books C H)) (fun g => cut g i)) ↔
      ∀ r, C r → ∃ a, H r a := by
  rw [join_projections_iff texts running]
  constructor
  · rintro ⟨d,_⟩ r hr
    let x : Allowed (books C H) false := ⟨cut (panel r (fun _ => false)) false,hr⟩
    obtain ⟨y,hy⟩ := d true (by decide) x
    have eq : r = y.val false (.inr rfl) := hy false (.inr rfl) (.inr rfl)
    exact ⟨y.val true (.inl rfl),eq.symm ▸ y.property.2⟩
  · intro h
    constructor
    · intro i ne x
      cases i with
      | false => exact (ne rfl).elim
      | true =>
        let r : E → Signs := x.val false (.inr rfl)
        obtain ⟨a,ha⟩ := h r x.property
        refine ⟨⟨cut (panel r a) true,x.property,ha⟩,?_⟩
        intro k hp _
        rcases hp with hp | rfl
        · contradiction
        · rfl
    · intro i ne y
      cases i with
      | false => exact (ne rfl).elim
      | true =>
        let r : E → Signs := y.val false (.inr rfl)
        refine ⟨⟨cut (panel r (fun _ => false)) false,y.property.1⟩,?_⟩
        intro k hp _
        rcases hp with hp | rfl
        · contradiction
        · rfl

def jin (r : E → Signs) (e : E) :=
  let (p,u,h,t) := r e
  JGCore.Applies X10.case4 (X10.alignedFacts p u h t)

def song (inheritAfter : Bool) (r : E → Signs) (a : E → Bool) (e : E) : Prop :=
  let (p,u,h,t) := r e
  SH06B.powder inheritAfter (a e) p u h t = true

/-- 同一“若”字的两种读法统一作用于整组病例。只比较该支前件是否满足。 -/
theorem triggers (r : E → Signs) (a : E → Bool) (e : E) :
    (song true r a e ↔ a e = true ∧ jin r e) ∧ (song false r a e ↔ jin r e) := by
  unfold song jin
  obtain ⟨p,u,h,t⟩ := r e
  exact ⟨X10.all_inputs _ p u h t,by
    simpa [SH06B.powder] using X10.all_inputs true p u h t⟩

/-- P 是明给“发汗后”，N 是明排该条件。未给两侧的诊次都允许补证。 -/
def matchesPrior (P N : E → Prop) (a : E → Bool) :=
  ∀ e, (P e → a e = true) ∧ (N e → a e = false)

/-- 多份记录可共指同一个“发汗后”条件。固定共指、肯否与四候后，
    全部可实现的触发集合除上下界外，还须在共指且四候齐的记录间保持一致。 -/
theorem shared_answers {F : Type v} (key : E → F) (r : E → Signs)
    (P N : F → Prop) (q : E → Prop) :
    (∃ a, matchesPrior P N a ∧ ∀ e, song true r (a ∘ key) e ↔ q e) ↔
    (∀ f, P f → ¬N f) ∧ (∀ e, P (key e) → jin r e → q e) ∧
    (∀ e, q e → jin r e ∧ ¬N (key e)) ∧
    (∀ e k, key e = key k → q e → jin r k → q k) := by
  classical
  constructor
  · rintro ⟨a,h,eq⟩
    refine ⟨fun e p n => Bool.noConfusion (((h e).1 p).symm.trans ((h e).2 n)),?_,?_,?_⟩
    · exact fun e p j => (eq e).mp ((triggers r (a ∘ key) e).1.mpr ⟨(h _).1 p,j⟩)
    · intro e he
      obtain ⟨p,j⟩ := (triggers r (a ∘ key) e).1.mp ((eq e).mpr he)
      exact ⟨j,fun n => Bool.noConfusion (p.symm.trans ((h _).2 n))⟩
    · intro e k same yes jk
      have p : a (key e) = true := ((triggers r (a ∘ key) e).1.mp ((eq e).mpr yes)).1
      exact (eq k).mp ((triggers r (a ∘ key) k).1.mpr ⟨congrArg a same.symm |>.trans p,jk⟩)
  · rintro ⟨clean,lo,hi,share⟩
    let a (f) := if P f ∨ ∃ e, key e = f ∧ q e then true else false
    refine ⟨a,?_,?_⟩
    · intro f
      refine ⟨fun p => if_pos (.inl p),fun n => if_neg ?_⟩
      rintro (p|⟨e,rfl,yes⟩)
      · exact clean f p n
      · exact (hi e yes).2 n
    · intro e
      rw [(triggers r (a ∘ key) e).1]
      simp only [Function.comp_apply,a,ite_eq_left_iff,Bool.false_eq_true,imp_false,Classical.not_not]
      refine ⟨?_,fun b => ⟨.inr ⟨e,rfl,b⟩,(hi e b).1⟩⟩
      rintro ⟨p|⟨k,hk,yes⟩,j⟩
      · exact lo e p j
      · exact share k e hk yes j

/-- 没有额外共指时，所有同时可实现的触发集合恰为所列区间。 -/
theorem answer_interval (r : E → Signs) (P N q : E → Prop) :
    (∃ a, matchesPrior P N a ∧ ∀ e, song true r a e ↔ q e) ↔
    (∀ e, P e → ¬N e) ∧ (∀ e, P e → jin r e → q e) ∧
    (∀ e, q e → jin r e ∧ ¬N e) := by
  constructor
  · intro h
    obtain ⟨c,l,u,_⟩ := (shared_answers id r P N q).mp h
    exact ⟨c,l,u⟩
  · rintro ⟨c,l,u⟩
    exact (shared_answers id r P N q).mpr ⟨c,l,u,fun _ _ e h _ => (congrArg q e).mp h⟩

/-- 只需要补查至少一次四候齐且尚未决定的病史坐标。同一坐标再多转引也只查一次。
    每个必要坐标都有只在这一处不同的两个相容历史。 -/
theorem least_prior {F : Type v} (key : E → F) (r : E → Signs)
    (P N read : F → Prop) (clean : ∀ f, P f → ¬N f) :
    (∀ a b, matchesPrior P N a → matchesPrior P N b → (∀ f, read f → a f = b f) →
      ∀ e, song true r (a ∘ key) e ↔ song true r (b ∘ key) e) ↔
    ∀ e, jin r e → ¬P (key e) → ¬N (key e) → read (key e) := by
  classical
  constructor
  · intro ok e j np nn
    apply Classical.byContradiction
    intro missing
    let b (f : F) := if P f then true else false
    let a (f : F) := if f = key e then true else b f
    have hb : matchesPrior P N b := fun f =>
      ⟨fun p => if_pos p,fun n => if_neg (fun p => clean f p n)⟩
    have ha : matchesPrior P N a := by
      intro f
      by_cases eq : f = key e
      · subst f; exact ⟨fun _ => if_pos rfl,fun n => (nn n).elim⟩
      · simpa [a,eq] using hb f
    have same : ∀ f, read f → a f = b f :=
      fun f h => if_neg (show f ≠ key e from fun eq => missing (eq ▸ h))
    have hit := (ok a b ha hb same e).mp ((triggers r (a ∘ key) e).1.mpr ⟨if_pos rfl,j⟩)
    have no := ((triggers r (b ∘ key) e).1.mp hit).1
    simp [b,np] at no
  · intro cover a b ha hb eq e
    rw [(triggers r (a ∘ key) e).1,(triggers r (b ∘ key) e).1]
    have same (j : jin r e) : a (key e) = b (key e) := by
      by_cases p : P (key e)
      · exact ((ha _).1 p).trans ((hb _).1 p).symm
      by_cases n : N (key e)
      · exact ((ha _).2 n).trans ((hb _).2 n).symm
      exact eq _ (cover e j p n)
    exact ⟨fun ⟨h,j⟩ => ⟨(same j).symm.trans h,j⟩,fun ⟨h,j⟩ => ⟨(same j).trans h,j⟩⟩

/-- 四候齐的实质见证。两书局部模型均可完全恢复，却不能逆推发汗后或互换作用域。 -/
theorem same_signs_different_trigger :
    let C := fun _ : Unit → Signs => True
    let H := fun (_ : Unit → Signs) (_ : Unit → Bool) => True
    (∀ i, ExactProjection (books C H i) (Joint (books C H)) (fun g => cut g i)) ∧
    ∃ g g', Joint (books C H) g ∧ Joint (books C H) g' ∧ cut g false = cut g' false ∧
      jin (records g) () ∧ song true (records g) (previous g) () ∧
      ¬song true (records g') (previous g') () ∧ song false (records g') (previous g') () := by
  intro C H
  let r := fun _ : Unit => (true,true,true,true)
  let g := panel r (fun _ => true)
  let g' := panel r (fun _ => false)
  refine ⟨(projection_iff_history C H).mpr (fun _ _ => ⟨fun _ => false,trivial⟩),
    g,g',(books_iff C H g).mpr ⟨trivial,trivial⟩,(books_iff C H g').mpr ⟨trivial,trivial⟩,
    ?_,?_,SH06B.model71,SH06B.noSweat.2,SH06B.noSweat.1⟩
  · funext k hk
    rcases hk with h | rfl
    · contradiction
    · rfl
  · exact ((triggers r (fun _ => true) ()).1.mp SH06B.model71).2

/-- 一处病史若被两处四候齐的记录共引，不能一处触发、另一处不触发。
    若确属不同条件，分别给值便能形成这样的联合答案。 -/
theorem shared_or_separate :
    let r := fun _ : Bool => (true,true,true,true)
    (∃ a : Bool → Bool, song true r a true ∧ ¬song true r a false) ∧
    (∃ a : Unit → Bool, ∀ e, song true r (fun _ => a ()) e) ∧
    ¬∃ a : Unit → Bool, song true r (fun _ => a ()) true ∧ ¬song true r (fun _ => a ()) false :=
  ⟨⟨id,SH06B.model71,SH06B.noSweat.2⟩,⟨fun _ => true,fun _ => SH06B.model71⟩,
    fun ⟨_,p,n⟩ => n p⟩

section Sweating
variable {B : Type v} {D : Type}

/-- 只比较同一行动。l、w 的值含患者、病程、决定、方法、部位与受事。
    A 是第 13.4 条给当次最终建议，P 是第 51 条给当次最终许可。
    ban 标明吴氏禁汗已适用的记录。这里的发汗后是病史，不充当本次宜汗。 -/
def duties (A P : Prop) (l : E → D) (w : B → D) (ban : B → Prop) (r : E → Signs) :
    Modal D → Prop
  | ⟨.advised,d⟩ => ∃ e, l e = d ∧ A ∧ jin r e
  | ⟨.permitted,d⟩ => ∃ e, l e = d ∧ P ∧ (r e).1 = true
  | ⟨.forbidden,d⟩ => ∃ b, w b = d ∧ ban b
  | _ => False

def compatible (A P : Prop) (l : E → D) (w : B → D) (ban : B → Prop) (r : E → Signs) :=
  ∀ e b, l e = w b → ban b → ¬((A ∧ jin r e) ∨ (P ∧ (r e).1 = true))

/-- 对任意多诊次、任意行动同指关系，复用共同模态语义，检验能否同时扩充。 -/
theorem action_iff (A P : Prop) (l : E → D) (w : B → D) (ban : B → Prop) (r : E → Signs) :
    Possible (Global.Respects (duties A P l w ban r) (fun _ => False)) ↔
    compatible A P l w ban r := by
  rw [ground_iff]
  constructor
  · rintro ⟨h,_⟩ e b eq wb (j|p)
    · exact (h (w b) ⟨b,rfl,wb⟩).1 ⟨e,eq,j⟩
    · exact (h (w b) ⟨b,rfl,wb⟩).2 ⟨e,eq,p⟩
  · intro h
    refine ⟨?_,fun _ _ k => k⟩
    rintro d ⟨b,eb,wb⟩
    exact ⟨fun ⟨e,ee,a⟩ => h e b (ee.trans eb.symm) wb (.inl a),
      fun ⟨e,ee,p⟩ => h e b (ee.trans eb.symm) wb (.inr p)⟩

/-- 先接两书的共同观察，再接第三家的禁令。只增加检验这三条规范所需的模态解释。 -/
def withBan (C : (E → Signs) → Prop) (H : (E → Signs) → (E → Bool) → Prop)
    (A P : Prop) (l : E → D) (w : B → D) (ban : B → Prop)
    (z : World sees (column E) × (Modal D → Prop)) :=
  Joint (books C H) z.1 ∧ Global.Respects (duties A P l w ban (records z.1)) (fun _ => False) z.2

/-- 两个旧投影都保留的完整判据。即使病史可补，任一旧四候记录的同次规范冲突
    仍会使该记录丢失，不能靠换用另一次发汗史消除。 -/
theorem preserve_after_ban (C : (E → Signs) → Prop) (H : (E → Signs) → (E → Bool) → Prop)
    (A P : Prop) (l : E → D) (w : B → D) (ban : B → Prop) :
    (∀ i, ExactProjection (books C H i) (withBan C H A P l w ban)
      (fun z => cut z.1 i)) ↔
    ∀ r, C r → (∃ a, H r a) ∧ compatible A P l w ban r := by
  constructor
  · intro all r hr
    let x := cut (panel r (fun _ => false)) false
    obtain ⟨⟨g,v⟩,⟨hg,hv⟩,e⟩ := (all false x).mp hr
    have eq : records g = r := congrFun (congrFun e false) (.inr rfl)
    rw [← eq]
    exact ⟨⟨_,((books_iff C H g).mp hg).2⟩,(action_iff A P l w ban _).mp ⟨v,hv⟩⟩
  · intro h i x
    have old := (projection_iff_history C H).mpr (fun r hr => (h r hr).1) i
    constructor
    · intro hx
      obtain ⟨g,hg,eq⟩ := (old x).mp hx
      obtain ⟨v,hv⟩ := (action_iff A P l w ban (records g)).mpr
        (h _ ((books_iff C H g).mp hg).1).2
      exact ⟨(g,v),⟨hg,hv⟩,eq⟩
    · rintro ⟨z,⟨hz,_⟩,rfl⟩
      exact hz i

/-- 四候已含脉浮。第 51 条作全域最终许可时覆盖另一条规范的反证输入，
    撤这一条只能使部分反证失效。 -/
theorem remaining_clash (r : E → Signs) (e : E) (A P : Prop) :
    ((A ∧ jin r e) ∨ (P ∧ (r e).1 = true)) ↔
      (r e).1 = true ∧ (P ∨ (A ∧ (r e).2.1 = true ∧ (r e).2.2.1 = true ∧
        (r e).2.2.2 = true)) := by
  rw [← (triggers r (fun _ => false) e).2]
  unfold song
  obtain ⟨p,u,h,t⟩ := r e
  simp only [SH06B.powder,Bool.not_false,Bool.true_or,Bool.true_and,Bool.and_eq_true]
  simp only [and_assoc]
  exact ⟨fun v => v.elim (fun ⟨a,b,u,h,t⟩ => ⟨b,.inr ⟨a,u,h,t⟩⟩)
      (fun ⟨z,b⟩ => ⟨b,.inl z⟩),
    fun ⟨b,v⟩ => v.elim (fun z => .inr ⟨z,b⟩)
      (fun ⟨a,u,h,t⟩ => .inl ⟨a,b,u,h,t⟩)⟩

/-- 前件保证对应后件，后件允许另有依据。两项后件既没有反推前件，
    也没有彼此转用的规则。此时四候不齐可任取一对后件，不等于两支都已触发。 -/
theorem joint_targets (A P : Prop) (l : E → D) (w : B → D) (ban : B → Prop)
    (r : E → Signs) (a : E → Bool) (s j : E → Prop) :
    (∃ v, Global.Respects (duties A P l w ban r) (fun _ => False) v ∧
      (∀ e, song true r a e → s e) ∧ (∀ e, jin r e → j e)) ↔
    compatible A P l w ban r ∧ ∀ e, jin r e → j e ∧ (a e = true → s e) := by
  constructor
  · rintro ⟨v,hv,hs,hj⟩
    exact ⟨(action_iff A P l w ban r).mp ⟨v,hv⟩,
      fun e h => ⟨hj e h,fun k => hs e ((triggers r a e).1.mpr ⟨k,h⟩)⟩⟩
  · rintro ⟨h,answers⟩
    obtain ⟨v,hv⟩ := (action_iff A P l w ban r).mpr h
    refine ⟨v,hv,?_,fun e j' => (answers e j').1⟩
    intro e hit
    obtain ⟨after,four⟩ := (triggers r a e).1.mp hit
    exact (answers e four).2 after

end Sweating
end Wuling
end MedicalHarness.Unified.TreeExtension
