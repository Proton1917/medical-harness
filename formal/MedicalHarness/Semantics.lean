import Std

/-! 一个分项记载一个有语境的判断。说明、引语、异文、提问不能无条件提升为全书规律。
推理只判断该项的引用前提是否齐全。明确排除某个例外须有否定证据。 -/
namespace MedicalHarness.Semantics

inductive Mode where
  | stated | denied | advised | forbidden | permitted
  | conjecture | hypothetical | question | context | unresolved | variant
  deriving Repr, DecidableEq, BEq

def Mode.label : Mode → String
  | .stated => "陈述" | .denied => "否定" | .advised => "宜" | .forbidden => "禁"
  | .permitted => "可" | .conjecture => "推测" | .hypothetical => "设例"
  | .question => "设问" | .context => "语境" | .unresolved => "待考" | .variant => "异文"

def modes : List Mode := [.stated,.denied,.advised,.forbidden,.permitted,
  .conjecture,.hypothetical,.question,.context,.unresolved,.variant]

def Mode.parse (s : String) := modes.find? fun m => m.label == s

theorem parse_label (m : Mode) : Mode.parse m.label = some m := by
  cases m <;> decide

/-- 以作者及文本层为限，允许返回带自身语气的结论。其余模式只可回查。 -/
def Mode.assertive : Mode → Bool
  | .stated | .denied | .advised | .forbidden | .permitted => true
  | _ => false

structure Frame where
  location : String
  layer : String
  speaker : String
  subject : String
  time : String
  deriving Repr, DecidableEq

structure Claim where
  relation : String
  value : String
  mode : Mode
  deriving Repr, DecidableEq

/-- 对条件使用开放世界。absent 是有证据的排除，空表不表示其余全为假。 -/
structure Evidence where
  present : List String
  absent : List String
  deriving Repr, DecidableEq

structure Item where
  frame : Frame
  claim : Claim
  guard : Evidence
  deriving Repr, DecidableEq

def Evidence.Consistent (e : Evidence) : Prop :=
  ∀ t ∈ e.present, t ∉ e.absent

def Evidence.coherent (e : Evidence) : Bool :=
  e.present.all fun t => decide (t ∉ e.absent)

theorem Evidence.coherent_iff (e : Evidence) : e.coherent = true ↔ e.Consistent := by
  simp [coherent,Consistent]

def Evidence.Extends (e g : Evidence) : Prop :=
  (∀ t ∈ g.present, t ∈ e.present) ∧ (∀ t ∈ g.absent, t ∈ e.absent)

def Evidence.covers (e g : Evidence) : Bool :=
  (g.present.all fun t => decide (t ∈ e.present)) &&
  (g.absent.all fun t => decide (t ∈ e.absent))

theorem Evidence.covers_iff (e g : Evidence) : e.covers g = true ↔ e.Extends g := by
  simp [covers,Extends]

def Evidence.agrees (e g : Evidence) : Bool :=
  (g.present.all fun t => decide (t ∉ e.absent)) &&
  (g.absent.all fun t => decide (t ∉ e.present))

theorem Evidence.agrees_iff (e g : Evidence) : e.agrees g = true ↔
    (∀ t ∈ g.present, t ∉ e.absent) ∧ (∀ t ∈ g.absent, t ∉ e.present) := by
  simp [agrees]

abbrev World := String → Prop
def Fits (w : World) (e : Evidence) :=
  (∀ t ∈ e.present, w t) ∧ (∀ t ∈ e.absent, ¬w t)

/-- 同一词项同时被肯定和否定时不允许用空模型集推出任意结论。 -/
theorem has_world (e : Evidence) : (∃ w, Fits w e) ↔ e.Consistent := by
  constructor
  · rintro ⟨w,p,n⟩ t hp hn
    exact n t hn (p t hp)
  · intro h
    exact ⟨fun t => t ∈ e.present,fun _ p => p,fun t n p => h t p n⟩

theorem extends_iff_all {e : Evidence} (ok : e.Consistent) (g : Evidence) :
    e.Extends g ↔ ∀ w, Fits w e → Fits w g := by
  constructor
  · rintro ⟨p,n⟩ w ⟨pos,neg⟩
    exact ⟨fun t ht => pos t (p t ht),fun t ht => neg t (n t ht)⟩
  · intro h
    have low := h (fun t => t ∈ e.present)
      ⟨fun _ h => h,fun t n p => ok t p n⟩
    have high := h (fun t => t ∉ e.absent)
      ⟨ok,fun _ n hn => hn n⟩
    exact ⟨low.1,fun t ht => by
      by_cases hn : t ∈ e.absent
      · exact hn
      · exact (high.2 t ht hn).elim⟩

theorem agrees_iff_possible {e g : Evidence} (ok : e.Consistent) (valid : g.Consistent) :
    e.agrees g = true ↔ ∃ w, Fits w e ∧ Fits w g := by
  rw [Evidence.agrees_iff]
  constructor
  · rintro ⟨p,n⟩
    exact ⟨fun t => t ∈ e.present ∨ t ∈ g.present,
      ⟨fun _ h => .inl h,fun t hn h => h.elim (fun a => ok t a hn) (fun a => p t a hn)⟩,
      ⟨fun _ h => .inr h,fun t hn h => h.elim (n t hn) (fun a => valid t a hn)⟩⟩
  · rintro ⟨w,⟨p,n⟩,⟨a,b⟩⟩
    exact ⟨fun t ha hn => n t hn (a t ha),fun t hb hp => b t hb (p t hp)⟩

inductive Result where
  | otherContext | reference | inconsistent | blocked | unknown | supported
  deriving Repr, DecidableEq, BEq

def evaluate (r : Item) (ctx : Frame) (e : Evidence) : Result :=
  if ctx ≠ r.frame then .otherContext
  else if !r.claim.mode.assertive then .reference
  else if !(e.coherent && r.guard.coherent) then .inconsistent
  else if e.covers r.guard then .supported
  else if e.agrees r.guard then .unknown
  else .blocked

theorem applies_iff (r : Item) (ctx : Frame) (e : Evidence) :
    evaluate r ctx e = .supported ↔ ctx = r.frame ∧ r.claim.mode.assertive = true ∧
      e.Consistent ∧ r.guard.Consistent ∧ (∀ w, Fits w e → Fits w r.guard) := by
  by_cases sc : ctx = r.frame
  · by_cases a : r.claim.mode.assertive = true
    · by_cases ce : e.coherent = true
      · by_cases cg : r.guard.coherent = true
        · have h := e.coherent_iff.mp ce
          rw [← extends_iff_all h,← Evidence.covers_iff]
          simp [evaluate,sc,a,ce,cg,h,r.guard.coherent_iff.mp cg]
          split <;> simp_all
        · simp [evaluate,sc,a,ce,cg,← Evidence.coherent_iff]
      · simp [evaluate,sc,a,ce,← Evidence.coherent_iff]
    · simp [evaluate,sc,a]
  · simp [evaluate,sc]

theorem missing_is_underdetermined {r : Item} {e : Evidence}
    (missing : evaluate r r.frame e = .unknown) :
    (∃ w, Fits w e ∧ Fits w r.guard) ∧ (∃ w, Fits w e ∧ ¬Fits w r.guard) := by
  have props : e.coherent = true ∧ r.guard.coherent = true ∧
      e.covers r.guard ≠ true ∧ e.agrees r.guard = true := by
    unfold evaluate at missing
    split at missing <;> try contradiction
    split at missing <;> try contradiction
    split at missing <;> try contradiction
    split at missing <;> try contradiction
    split at missing <;> simp_all
  obtain ⟨he,hg,hn,ha⟩ := props
  have ok := e.coherent_iff.mp he
  refine ⟨(agrees_iff_possible ok (r.guard.coherent_iff.mp hg)).mp ha, ?_⟩
  apply Classical.byContradiction
  intro none
  apply hn
  apply (e.covers_iff _).mpr
  apply (extends_iff_all ok _).mpr
  intro w hw
  exact Classical.byContradiction fun h => none ⟨w, hw, h⟩

theorem blocked_excludes {r : Item} {e : Evidence}
    (blocked : evaluate r r.frame e = .blocked) :
    ¬∃ w, Fits w e ∧ Fits w r.guard := by
  have facts : e.coherent = true ∧ r.guard.coherent = true ∧ e.agrees r.guard ≠ true := by
    unfold evaluate at blocked
    split at blocked <;> try contradiction
    split at blocked <;> try contradiction
    split at blocked <;> try contradiction
    split at blocked <;> try contradiction
    split at blocked <;> simp_all
  exact fun w => facts.2.2 ((agrees_iff_possible
    (e.coherent_iff.mp facts.1) (r.guard.coherent_iff.mp facts.2.1)).mpr w)

def infer (r : Item) (ctx : Frame) (e : Evidence) : Option Claim :=
  if evaluate r ctx e = .supported then some r.claim else none

theorem preserves_claim {r : Item} {ctx : Frame} {e : Evidence} {c : Claim}
    (h : infer r ctx e = some c) :
    c = r.claim ∧ ctx = r.frame ∧ r.claim.mode.assertive = true ∧
      e.Consistent ∧ r.guard.Consistent ∧ ∀ w, Fits w e → Fits w r.guard := by
  unfold infer at h
  split at h
  · exact ⟨(Option.some.inj h).symm,(applies_iff _ _ _).mp (by assumption)⟩
  · contradiction

theorem self_support (r : Item) (ok : r.guard.Consistent)
    (a : r.claim.mode.assertive = true) : infer r r.frame r.guard = some r.claim := by
  have h := (applies_iff r r.frame r.guard).mpr ⟨rfl,a,ok,ok,fun _ x => x⟩
  simp [infer,h]

theorem no_closed_world {r : Item} {e : Evidence} {t : String}
    (exception : t ∈ r.guard.absent) (unknown : t ∉ e.absent) :
    infer r r.frame e = none := by
  unfold infer
  split
  · have h := (applies_iff _ _ _).mp (by assumption : evaluate r r.frame e = .supported)
    exact (unknown (((extends_iff_all h.2.2.1 _).mpr h.2.2.2.2).2 t exception)).elim
  · rfl

theorem missing_required {r : Item} {e : Evidence} {t : String}
    (needed : t ∈ r.guard.present) (missing : t ∉ e.present) :
    infer r r.frame e = none := by
  unfold infer
  split
  · have h := (applies_iff _ _ _).mp (by assumption : evaluate r r.frame e = .supported)
    exact (missing (((extends_iff_all h.2.2.1 _).mpr h.2.2.2.2).1 t needed)).elim
  · rfl

theorem preserved_by_extension {r : Item} {e d : Evidence}
    (h : infer r r.frame e = some r.claim) (valid : d.Consistent)
    (ext : d.Extends e) : infer r r.frame d = some r.claim := by
  obtain ⟨_,_,a,_,g,models⟩ := preserves_claim h
  have applies := (applies_iff r r.frame d).mpr
    ⟨rfl,a,valid,g,fun w hw => models w ((extends_iff_all valid e).mp ext w hw)⟩
  simp [infer,applies]

/-- 一段同时有几条规则时保留全部前向结果，包含可能互相冲突的结果。 -/
def conclude (items : List Item) (ctx : Frame) (e : Evidence) : List Claim :=
  items.filterMap fun r => infer r ctx e

theorem conclude_iff {rs : List Item} {ctx : Frame} {e : Evidence} {c : Claim} :
    c ∈ conclude rs ctx e ↔ ∃ r ∈ rs, evaluate r ctx e = .supported ∧ r.claim = c := by
  simp only [conclude,List.mem_filterMap,infer]
  apply exists_congr
  intro r
  by_cases h : evaluate r ctx e = .supported <;> simp [h]

end MedicalHarness.Semantics
