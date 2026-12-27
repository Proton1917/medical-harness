import MedicalHarness.Application.Composition
import MedicalHarness.Application.Decision
import MedicalHarness.Unified.Supplement
import MedicalHarness.Unified.HerbAction

/-! 方义、治法与药位的逆像。整方先满足独立的制备及配伍条件。
    每个要求可以由一味、不可拆的一组药或一个方义承担。 -/
namespace MedicalHarness.Application.Synthesis
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Unified
open MedicalHarness.Unified.Supplement

variable {X G A D : Type}
abbrev Plan (A : Type) := A → Prop
abbrev Family (A : Type) := Plan A → Prop

section Inversion
variable (T : X → Prop) (goal : X → G → Prop)
variable (offer : X → G → Family A) (ok : X → Family A)

/-- 药位键包括本次采用的制品和角色。备选组只在其所据解释上有效。 -/
def works (x : X) := Composition.fits (ok x)
  (fun a g => Covered (offer x g) a) (goal x)

def Need := {z : X × G // T z.1 ∧ goal z.1 z.2}

/-- 已定一张整方后，为每一条实际要求选择一份来源。各解释无须共用同一个理由。 -/
def realize (u : Plan A × (Need T goal → Plan A)) :=
  Possible T ∧ (∀ x, T x → ok x u.1) ∧
  ∀ i, offer i.val.1 i.val.2 (u.2 i) ∧ Within (u.2 i) u.1

/-- 同一整方的可用域恰为带全组方义见证的完整关系之投影。保留无方的病史解释。 -/
theorem inverse :
    ExactProjection (Decision.shared T (works goal offer ok)) (realize T goal offer ok)
      Prod.fst := by
  apply Core.projection
  · rintro ⟨a,w⟩ ⟨live,valid,supp⟩
    exact ⟨live,fun x hx => ⟨valid x hx,fun g hg =>
      ⟨w ⟨(x,g),hx,hg⟩,supp ⟨(x,g),hx,hg⟩⟩⟩⟩
  · rintro a ⟨live,h⟩
    obtain ⟨w,hw⟩ := (Core.fixed (fun (i : Need T goal) b =>
      offer i.val.1 i.val.2 b ∧ Within b a)).mpr
      (fun i => (h i.val.1 i.property.1).2 i.val.2 i.property.2)
    exact ⟨(a,w),⟨live,fun x hx => (h x hx).1,hw⟩,rfl⟩

/-- 每个要求确有自己的支持可以删掉其余无关药位，前提是独立审查向下封闭。
    若方后规定必配辅料，这一前提可失败，必须先把整项条件编入求解。 -/
theorem irreducible
    (down : ∀ x a b, Within a b → ok x b → ok x a)
    (a : Plan A) (m : Minimal (Decision.shared T (works goal offer ok)) a)
    (w : Need T goal → Plan A) (hw : realize T goal offer ok (a,w)) :
    ∀ i, a i ↔ ∃ j, w j i := by
  let b : Plan A := fun i => ∃ j, w j i
  have sub : Within b a := by
    rintro i ⟨j,hj⟩
    exact (hw.2.2 j).2 i hj
  have h : Decision.shared T (works goal offer ok) b := by
    apply ((inverse T goal offer ok) b).mpr
    exact ⟨(b,w),⟨hw.1,fun x hx => down x b a sub (hw.2.1 x hx),
      fun j => ⟨(hw.2.2 j).1,fun _ u => ⟨j,u⟩⟩⟩,rfl⟩
  exact fun i => ⟨m.2 b h sub i,sub i⟩

/-- 强度和药物身份等参数须共用。对固定药列，逐解释各能赋值通常较弱。 -/
theorem one_parameter (R : X → Plan A → D → Prop) (a : Plan A) :
    Core.image (Decision.shared T (fun x (p : Plan A × D) => R x p.1 p.2)) Prod.fst a ↔
      Possible T ∧ ∃ d, ∀ x, T x → R x a d := by
  constructor
  · rintro ⟨⟨a,d⟩,⟨live,h⟩,rfl⟩
    exact ⟨live,d,h⟩
  · rintro ⟨live,d,h⟩
    exact ⟨(a,d),⟨live,h⟩,rfl⟩
end Inversion

section Edits
/-- 原列 b 固定。改动集标出与原位相反的选择。 -/
def toggle (b d : Plan A) : Plan A := fun i => ¬(b i ↔ d i)

theorem involution (b d : Plan A) : toggle b (toggle b d) = d := by
  funext i
  apply propext
  unfold toggle
  by_cases e : b i <;> simp [e]

/-- 最小改方可在同一组方关系上求解。对原列已有的位交换肯否，
    无须假设只加不减、去一味必合法或每项要求各用一味。 -/
theorem closest (F : Family A) (b d : Plan A) :
    Minimal (F ∘ toggle b) d ↔
      F (toggle b d) ∧ ∀ y, F y → Within (toggle b y) d → Within d (toggle b y) := by
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun y hy => h (toggle b y) ?_⟩
    simpa only [Function.comp_apply,involution] using hy
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun e he => ?_⟩
    simpa only [involution] using h (toggle b e) he
end Edits

section Search
/-- 逐位分解。首位可以是药位，也可以是允许的一项附加假设。 -/
def cons (take : Prop) (tail : Plan A) : Plan (Option A)
  | none => take
  | some x => tail x

def branch (F : Family (Option A)) (take : Prop) : Family A := fun t => F (cons take t)

private theorem inside {p q : Prop} {a b : Plan A} :
    Within (cons p a) (cons q b) ↔ (p → q) ∧ Within a b := by
  refine ⟨fun h => ⟨h none,fun x => h (some x)⟩,?_⟩
  rintro ⟨h,u⟩ (_|x)
  · exact h
  · exact u x

private theorem unfold_choice (b : Plan (Option A)) :
    b = cons (b none) (fun x => b (some x)) := by
  funext i
  cases i <;> rfl

/-- 与有序图的两支相同。取本位者须在高支极小，还不得含有任一低支极小解。
    不要求 F 随药位增加而单调。 -/
theorem split (F : Family (Option A)) (a : Plan A) (xs : List A)
    (scope : Within a (· ∈ xs)) (p : Prop) :
    Minimal F (cons p a) ↔
      Minimal (branch F p) a ∧ (p → ¬ Covered (Minimal (branch F False)) a) := by
  constructor
  · rintro ⟨h,sub⟩
    refine ⟨⟨h,fun b hb le => (inside.mp (sub _ hb (inside.mpr ⟨id,le⟩))).2⟩,?_⟩
    rintro hp ⟨b,hb,le⟩
    exact (inside.mp (sub _ hb.1 (inside.mpr ⟨False.elim,le⟩))).1 hp
  · rintro ⟨⟨ha,m⟩,cut⟩
    refine ⟨ha,fun b => ?_⟩
    rw [unfold_choice b]
    intro h sub
    obtain ⟨qp,le⟩ := inside.mp sub
    have pq : p → b none := by
      intro hp
      apply Classical.byContradiction
      intro no
      have low : branch F False (fun x => b (some x)) := by
        change F (cons False _)
        rwa [propext (iff_false_intro no)] at h
      obtain ⟨t,mt,small⟩ := minimal_below low (xs := xs) (fun x u => scope x (le x u))
      exact cut hp ⟨t,mt,fun x u => le x (small x u)⟩
    have e := propext (Iff.intro qp pq)
    rw [e] at h
    exact inside.mpr ⟨pq,m _ h le⟩

/-- 第二种核对法直接比较全体解。所列者可行、彼此真包含不成立，且每个可行解
    均含一个所列者，当且仅当所列者恰为全部极小解。 -/
theorem certificate (F Z : Family A)
    (fin : ∀ a, F a → ∃ xs : List A, Within a (· ∈ xs)) :
    Z = Minimal F ↔ (∀ a, Z a → F a) ∧
      (∀ a b, Z a → Z b → Within a b → Within b a) ∧
      (∀ a, F a → Covered Z a) := by
  constructor
  · rintro rfl
    refine ⟨fun _ h => h.1,fun a _ ha hb le => hb.2 a ha.1 le,?_⟩
    intro a ha
    obtain ⟨_,scope⟩ := fin a ha
    exact minimal_below ha scope
  · rintro ⟨good,thin,all⟩
    funext a
    apply propext
    constructor
    · intro ha
      refine ⟨good a ha,fun b hb le => ?_⟩
      obtain ⟨c,hc,cb⟩ := all b hb
      have ac := thin c a hc ha (fun i u => le i (cb i u))
      exact fun i u => cb i (ac i u)
    · intro m
      obtain ⟨b,hb,le⟩ := all a m.1
      have ab := m.2 b (good b hb) le
      exact (show b = a from funext fun i => propext ⟨le i,ab i⟩) ▸ hb
end Search

section Table
open MedicalHarness.Studies BCCore

/-- 遍历全部主条与附属主体，仅取未附条件的完整主治分项。保留主药与其他受事之别。 -/
def indicated (word : String) :=
  BC346.allRows.flatMap fun d => d.all.filterMap fun s =>
    if s.cells.any (fun c => c.kind == .indication && c.guardText == "" && c.term == word)
    then some (d.number,s.scope == .main) else none

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem source_rows :
    indicated "頭痛" = [(23,true),(126,true),(128,true),(188,true)] ∧
    indicated "腹痛" = [(75,true),(170,true),(219,true),(364,true)] ∧
    indicated "下利" = [(170,true)] ∧ indicated "咽痛" = [(253,true)] := by decide

def composed (a : Plan Nat) :=
  ∀ t ∈ ["頭痛","腹痛","下利"], ∃ i, (i,true) ∈ indicated t ∧ a i

/-- 有此三项检索目标的全部按包含极小药组。临床作用不作为本命题的前提或结论。 -/
theorem three_targets (a : Plan Nat) :
    Minimal composed a ↔ ∃ j ∈ [23,126,128,188], a = (fun i => i = 170 ∨ i = j) := by
  have iff (v : Plan Nat) : composed v ↔ v 170 ∧ ∃ j ∈ [23,126,128,188], v j := by
    constructor
    · intro f
      obtain ⟨i,hi,h⟩ := f "下利" (by simp)
      rw [source_rows.2.2.1] at hi
      have eq : i = 170 := by simpa using hi
      obtain ⟨j,hj,g⟩ := f "頭痛" (by simp)
      rw [source_rows.1] at hj
      exact ⟨eq ▸ h,j,by simpa using hj,g⟩
    · rintro ⟨h,j,hj,g⟩ t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · exact ⟨j,by rw [source_rows.1]; simpa using hj,g⟩
      · exact ⟨170,by rw [source_rows.2.1]; decide,h⟩
      · exact ⟨170,by rw [source_rows.2.2.1]; decide,h⟩
  constructor
  · rintro ⟨ha,minimal⟩
    obtain ⟨h,j,hj,g⟩ := (iff a).mp ha
    have sub : Within (fun i => i = 170 ∨ i = j) a := by
      rintro _ (rfl|rfl) <;> assumption
    exact ⟨j,hj,funext fun i => propext
      ⟨minimal _ ((iff _).mpr ⟨.inl rfl,j,hj,.inr rfl⟩) sub i,sub i⟩⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨(iff _).mpr ⟨.inl rfl,j,hj,.inr rfl⟩,fun b hb le => ?_⟩
    obtain ⟨h,i,hi,g⟩ := (iff b).mp hb
    have e : i = j := (le i g).resolve_left (fun e => by subst i; simp at hi)
    rintro _ (rfl|rfl)
    · exact h
    · exact e ▸ g
end Table
section Properties
open MedicalHarness.Studies BCCore

/-- 同一受事上读味与性。主条与部位分别计，不给缺味者补主药的味。 -/
def sweet (cold : Bool) :=
  (BC346.allRows.flatMap Drug.all).filter fun s =>
    (HerbAction.terms s .taste).contains "甘" &&
    (!cold || (HerbAction.terms s .nature).contains "寒")

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem sweet_cold :
    (sweet false).length = 87 ∧ (sweet true).length = 16 := by decide
end Properties

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem additional_question :
    (indicated "欬逆").filter (fun z => [23,126,128,170,188].contains z.1 && z.2)
      = [(23,true)] := by decide

/-- 同一份原列保留三项，又要求文献明列第四项，原来四种极小组中只剩一组。
    未声称重新求四项后只有一组药。 -/
theorem refinement (a : Plan Nat) :
    Minimal composed a ∧ (∃ i, (i,true) ∈ indicated "欬逆" ∧ a i) ↔
    a = (fun i => i = 170 ∨ i = 23) := by
  rw [three_targets]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,i,hi,h⟩
    have m : (i,true) ∈ (indicated "欬逆").filter
        (fun z => [23,126,128,170,188].contains z.1 && z.2) := by
      apply List.mem_filter.mpr
      refine ⟨hi,?_⟩
      change i = 170 ∨ i = j at h
      simp at hj
      simp
      grind
    rw [additional_question] at m
    have e : i = 23 := by simpa using m
    have eq : j = 23 := by
      change i = 170 ∨ i = j at h
      grind
    rw [eq]
  · rintro rfl
    refine ⟨⟨23,by simp,rfl⟩,23,?_,.inr rfl⟩
    exact (List.mem_filter.mp (additional_question.symm ▸
      (show (23,true) ∈ [(23,true)] from List.mem_cons_self))).1

end MedicalHarness.Application.Synthesis
