import MedicalHarness.Global.Solver.Provenance

/-! 固定同一患者条件后，最小冲突只在其余外给条件中比较。
    复用原证明的前提是输入域事先给定，且变换前后使用同一规则表。 -/
namespace MedicalHarness.Global.Solver.Patient
open MedicalHarness.Global.Joint

abbrev Facts := Int → Prop
def attach (t : Int) (g : Facts) : Facts := fun a => a = t ∨ g a
def residual (t : Int) (g : Facts) : Facts := fun a => g a ∧ a ≠ t

theorem restrict_iff (t : Int) (c g : Facts) :
    Within c (attach t g) ↔ Within (residual t c) g := by
  constructor
  · intro h a p
    exact (h a p.1).resolve_left p.2
  · intro h a p
    by_cases e : a = t
    · exact Or.inl e
    · exact Or.inr (h a ⟨p,e⟩)

theorem boundary_iff (t : Int) (old : Facts → Prop) (g : Facts) :
    Covered old (attach t g) ↔ ∃ c, old c ∧ Within (residual t c) g :=
  exists_congr fun c => and_congr_right fun _ => restrict_iff t c g

/-- 每个保留项都来自原边界，每个原边界去掉患者后都包含某个保留项。
    加回患者后合法的任意输入，新表和旧表的拒绝判定相同。 -/
theorem projected_cover (t : Int) (old kept : Facts → Prop) (g : Facts)
    (source : ∀ k, kept k → ∃ c, old c ∧ k = residual t c)
    (all : ∀ c, old c → Covered kept (residual t c)) :
    Covered old (attach t g) ↔ Covered kept g := by
  rw [boundary_iff]
  constructor
  · rintro ⟨c,hc,sub⟩
    obtain ⟨k,hk,h⟩ := all c hc
    exact ⟨k,hk,fun x hx => sub x (h x hx)⟩
  · rintro ⟨k,hk,sub⟩
    obtain ⟨c,hc,rfl⟩ := source k hk
    exact ⟨c,hc,sub⟩

/-- 原表按包含极小，当两条原边界各自是否含患者的情况相同时，去掉患者仍不能形成真包含。 -/
theorem absorbed (t : Int) (old : Facts → Prop)
    (minimal : ∀ a b, old a → old b → Within a b → Within b a)
    (a b : Facts) (ha : old a) (hb : old b)
    (smaller : Within (residual t a) (residual t b))
    (strict : ¬Within (residual t b) (residual t a)) :
    a t ∧ ¬b t := by
  have missing : ¬(a t → b t) := by
    intro ht
    apply strict
    have sub : Within a b := by
      intro x h
      by_cases eq : x = t
      · subst x
        exact ht h
      · exact (smaller x ⟨h,eq⟩).1
    exact fun x h => ⟨minimal a b ha hb sub x h.1,h.2⟩
  exact ⟨Classical.byContradiction fun no => missing fun h => False.elim (no h),
         fun h => missing fun _ => h⟩

theorem minimal_covered (kept : Facts → Prop)
    (antichain : ∀ a b, kept a → kept b → Within a b → Within b a)
    (c : Facts) (hc : kept c) : MinimalBad (Covered kept) c := by
  refine ⟨⟨c,hc,fun _ => id⟩,?_⟩
  rintro x hx ⟨k,hk,sub⟩
  have rev := antichain k c hk hc fun a h => (sub a h).1
  exact (sub x (rev x hx)).2 rfl

def affected (change : Facts) (r : Law Int) := ∃ x ∈ r.needs, change x

/-- 新增值及其明示反面一律进入复核范围。未受影响的律由旧模型保证；
    有可能新触发的律，则由投影回代。 -/
theorem lift_witness (t : Int) (laws : Law Int → Prop) (given old extra change scope v : Facts)
    (base : fits laws given old) (consistent : Replay.consistent old)
    (fixed : extra t) (added : Within extra change)
    (signed : ∀ x, change x → scope x ∧ scope (-x))
    (needs : ∀ r, laws r → affected change r → contains scope r.needs)
    (aligned : ∀ a, v a ↔ scope a ∧ (old a ∨ extra a))
    (check : Replay.consistent v ∧ ∀ r, laws r → affected change r → obey v r) :
    fits laws (attach t given) (fun x => old x ∨ extra x) ∧
    Replay.consistent (fun x => old x ∨ extra x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro a (rfl | h)
    · exact Or.inr fixed
    · exact Or.inl (base.1 _ h)
  · intro r hr ready
    by_cases h : affected change r
    · obtain ⟨x,hx,m⟩ := check.2 r hr h
        (fun a ha => (aligned a).mpr ⟨needs r hr h a ha,ready a ha⟩)
      exact ⟨x,hx,((aligned x).mp m).2⟩
    · obtain ⟨x,hx,m⟩ := base.2 r hr
        (fun a ha => (ready a ha).resolve_right fun new => h ⟨a,ha,added a new⟩)
      exact ⟨x,hx,Or.inl m⟩
  · intro x hx hn
    by_cases h : change x
    · exact check.1 x ((aligned x).mpr ⟨(signed x h).1,hx⟩)
        ((aligned (-x)).mpr ⟨(signed x h).2,hn⟩)
    have present := hx.resolve_right (fun e => h (added _ e))
    by_cases k : change (-x)
    · exact check.1 x ((aligned x).mpr ⟨by simpa using (signed (-x) k).2,hx⟩)
        ((aligned (-x)).mpr ⟨(signed (-x) k).1,hn⟩)
    exact consistent x present (hn.resolve_right fun e => k (added _ e))

end MedicalHarness.Global.Solver.Patient
