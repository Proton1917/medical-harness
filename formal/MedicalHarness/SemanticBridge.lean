import MedicalHarness.Semantics
import MedicalHarness.Evidence

/-! 将条件和排除项按肯否分开，复用已有的条件规则和开放模型。
在这里模型中的结论只表示该说话人在该语境下的判断，禁止与否定是不同结论。 -/
namespace MedicalHarness.Semantics

abbrev Literal := Bool × String

def Evidence.literals (e : Evidence) : List Literal :=
  e.present.map (true, ·) ++ e.absent.map (false, ·)

def asRule (r : Item) : MedicalHarness.Evidence.Rule Literal Claim :=
  ⟨r.guard.literals, r.claim⟩

theorem positive_iff (e : Evidence) (s : String) :
    (true,s) ∈ e.literals ↔ s ∈ e.present := by
  simp [Evidence.literals]

theorem negative_iff (e : Evidence) (s : String) :
    (false,s) ∈ e.literals ↔ s ∈ e.absent := by
  simp [Evidence.literals]

theorem supports_iff (r : Item) (e : Evidence) :
    MedicalHarness.Evidence.Supported (asRule r) e.literals ↔ e.Extends r.guard := by
  constructor
  · intro h
    exact ⟨fun t ht => (positive_iff e t).mp (h _ ((positive_iff r.guard t).mpr ht)),
      fun t ht => (negative_iff e t).mp (h _ ((negative_iff r.guard t).mpr ht))⟩
  · rintro ⟨p,n⟩ ⟨_|_,s⟩ hs
    · exact (negative_iff e s).mpr (n s ((negative_iff r.guard s).mp hs))
    · exact (positive_iff e s).mpr (p s ((positive_iff r.guard s).mp hs))

def rulesFor (rs : List Item) (ctx : Frame) :=
  (rs.filter fun r => decide (ctx = r.frame) && r.claim.mode.assertive &&
    r.guard.coherent).map asRule

theorem conclusion_iff_derivation (rs : List Item) (ctx : Frame) {e : Evidence}
    (ok : e.Consistent) (c : Claim) :
    c ∈ conclude rs ctx e ↔
    c ∈ MedicalHarness.Evidence.derive (rulesFor rs ctx) e.literals := by
  rw [conclude_iff,MedicalHarness.Evidence.derive,List.mem_map]
  constructor
  · rintro ⟨r,hr,h,eq⟩
    obtain ⟨frame,act,_,con,fit⟩ := (applies_iff _ _ _).mp h
    have trigger := (supports_iff r e).mpr ((extends_iff_all ok _).mpr fit)
    exact ⟨asRule r,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [frame,act,con,Evidence.coherent_iff]⟩,rfl⟩,
        (MedicalHarness.Evidence.applies_iff _ _).mpr trigger⟩,eq⟩
  · rintro ⟨q,hq,eq⟩
    obtain ⟨mem,active⟩ := List.mem_filter.mp hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ha,fr⟩ := List.mem_filter.mp hr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Evidence.coherent_iff] at fr
    have ext := (supports_iff r e).mp ((MedicalHarness.Evidence.applies_iff _ _).mp active)
    exact ⟨r,ha,(applies_iff _ _ _).mpr
      ⟨fr.1.1,fr.1.2,ok,fr.2,(extends_iff_all ok _).mp ext⟩,eq⟩

theorem all_models (rs : List Item) (ctx : Frame) {e : Evidence}
    (ok : e.Consistent) (c : Claim) :
    c ∈ conclude rs ctx e ↔
      ∀ m, MedicalHarness.Evidence.Valid (rulesFor rs ctx) e.literals m → m c :=
  (conclusion_iff_derivation rs ctx ok c).trans
    (MedicalHarness.Evidence.derives_iff _ _ _)

theorem silence_models {rs : List Item} {ctx : Frame} {e : Evidence}
    (ok : e.Consistent) {c : Claim} (silent : c ∉ conclude rs ctx e) :
    ∃ m n, MedicalHarness.Evidence.Valid (rulesFor rs ctx) e.literals m ∧
      MedicalHarness.Evidence.Valid (rulesFor rs ctx) e.literals n ∧ m c ∧ ¬n c ∧
      ∀ x, x ≠ c → (m x ↔ n x) :=
  MedicalHarness.Evidence.no_derivation_open
    (fun hit => silent ((conclusion_iff_derivation rs ctx ok c).mpr hit))

/-- 逐一改变肯定条件、例外排除或语境，保留其余输入。 -/
def omissions (g : Evidence) : List Evidence :=
  g.present.map (fun k => { g with present := g.present.erase k }) ++
  g.absent.map (fun k => { g with absent := g.absent.erase k })

def reversals (g : Evidence) : List Evidence :=
  g.present.map (fun k => ⟨g.present.erase k, k :: g.absent⟩) ++
  g.absent.map (fun k => ⟨k :: g.present, g.absent.erase k⟩)

def changes (f : Frame) : List Frame :=
  [{ f with location := "" }, { f with layer := "" }, { f with speaker := "" },
   { f with subject := "" }, { f with time := if f.time.isEmpty then "另期" else "" }]

def test (r : Item) : Bool :=
  let g := r.guard
  let one := evaluate r r.frame
  g.coherent && decide g.present.Nodup && decide g.absent.Nodup &&
    (changes r.frame).all (fun f => evaluate r f g == .otherContext) &&
    (if r.claim.mode.assertive then
      decide (infer r r.frame g = some r.claim) &&
      (omissions g).all (fun e => one e == .unknown) &&
      (reversals g).all (fun e => one e == .blocked)
    else one g == .reference && decide (infer r r.frame g = none))

theorem tested_coherent {r : Item} (passed : test r = true) :
    r.guard.Consistent ∧ r.guard.present.Nodup ∧ r.guard.absent.Nodup := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Evidence.coherent_iff] at passed
  exact ⟨passed.1.1.1.1, passed.1.1.1.2, passed.1.1.2⟩

theorem tested_world {r : Item} (passed : test r = true) : ∃ w, Fits w r.guard :=
  (has_world _).mpr (tested_coherent passed).1

theorem tested_assertion {r : Item} (passed : test r = true)
    (a : r.claim.mode.assertive = true) :
    infer r r.frame r.guard = some r.claim :=
  self_support r (tested_coherent passed).1 a

theorem reference_not_asserted {r : Item} (ref : r.claim.mode.assertive = false)
    (ctx : Frame) (e : Evidence) : infer r ctx e = none := by
  by_cases h : ctx = r.frame <;> simp [infer,evaluate,h,ref]

end MedicalHarness.Semantics
