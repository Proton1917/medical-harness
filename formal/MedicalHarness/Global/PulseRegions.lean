import MedicalHarness.Global.Interpretation.Regions
import MedicalHarness.Global.Solver.Regions
import MedicalHarness.Global.Books.SH.Pulse

/-! H₁—H₈ 以同一解释内的外延为对象。论域 Ω 可以有任意内部约束。
第 51 条适用域 d 和第 52 条适用域 e 分别给出。除明确写出的假设外，
不要求浮数与浮紧互斥，不要求浮的所有状态都满足 d。 -/
namespace MedicalHarness.Global.PulseRegions
open Interpretation.Regions

structure Reading (Ω : Type) where
  a : Region Ω
  b : Region Ω
  c : Region Ω
  floating : Region Ω
  rapid : Region Ω
  tight : Region Ω
  d : Region Ω
  e : Region Ω
  indication : Region Ω
  permission : Region Ω
  ban : Region Ω

variable {Ω : Type} (m : Reading Ω)

def H1 := Included m.b m.a
def H2 := Included m.c m.a
def H3 := Disjoint m.b m.c
def H4 := m.b = Intersect m.floating m.rapid
def H5 := m.c = Intersect m.floating m.tight
def H6 := m.d = m.floating
def H7 := (∃ x, m.d x) ∧ Strict m.d m.floating
def H8 := m.indication = m.permission

def Rules := Included m.d m.indication ∧ Included m.e m.indication ∧
  Disjoint m.ban m.permission

theorem narrower_not_full (h : H7 m) : ¬H6 m := by
  rintro all
  obtain ⟨x,p,q⟩ := h.2.2
  exact q (show m.d x from Eq.mpr (congrArg (fun r : Region Ω => r x) all) p)

theorem width (nonempty : ∃ x, m.d x) (preserves : Included m.d m.floating) :
    H7 m ↔ ¬ H6 m := by
  refine ⟨narrower_not_full m, fun n => ⟨nonempty,preserves,?_⟩⟩
  apply Classical.byContradiction
  intro none
  apply n
  exact funext fun x => propext ⟨preserves x, fun t =>
    Classical.byContradiction (fun missing => none ⟨x,t,missing⟩)⟩

/-- 合法的全称继承没有任何人工阻断开关。 -/
theorem inherited (ab : H1 m) (universal : Included m.a m.permission) :
    Included m.b m.permission := included_trans ab universal

theorem source_inherited (ok : Rules m) (ab : H1 m)
    (scope : m.d = m.a) (final : H8 m) : Included m.b m.permission := by
  have x := ok.1
  rw [scope,show m.indication = m.permission from final] at x
  exact inherited _ ab x

theorem overlap_iff_triple (b : H4 m) (c : H5 m) :
    Overlap m.b m.c ↔ ∃ x, m.floating x ∧ m.rapid x ∧ m.tight x := by
  unfold H4 at b
  unfold H5 at c
  rw [b,c]
  exact ⟨fun ⟨x,h,k⟩ => ⟨x,h.1,h.2,k.2⟩, fun ⟨x,f,n,t⟩ => ⟨x,⟨f,n⟩,f,t⟩⟩

theorem disjoint_iff_no_triple (b : H4 m) (c : H5 m) :
    H3 m ↔ ¬∃ x, m.floating x ∧ m.rapid x ∧ m.tight x := by
  rw [← overlap_iff_triple m b c]
  exact ⟨fun h ⟨x,v,w⟩ => h x v w, fun h x v w => h ⟨x,v,w⟩⟩

theorem fifty (ok : Rules m) (overlap : Overlap m.c m.ban)
    (d : m.d = m.a) (c : H2 m) : ¬ H8 m := by
  obtain ⟨x,known,ban⟩ := overlap
  intro h
  have f := ok.1
  rw [d,show m.indication = m.permission from h] at f
  exact ok.2.2 x ban (f x (c x known))

theorem fifty_wide (ok : Rules m) (overlap : Overlap m.c m.ban)
    (d : H6 m) (c : Included m.c m.floating) : ¬ H8 m := by
  obtain ⟨x,known,ban⟩ := overlap
  intro h
  have f := ok.1
  rw [show m.d = m.floating from d,show m.indication = m.permission from h] at f
  exact ok.2.2 x ban (f x (c x known))

/-- 独立于第 51 条。若第 52 条适用且当次有禁令，“指征即许可”必失败。 -/
theorem fifty_two (ok : Rules m) (x : Ω) (applicable : m.e x) (forbid : m.ban x) :
    m.indication x ∧ ¬m.permission x ∧ ¬H8 m := by
  have y := ok.2.1 x applicable
  have n := ok.2.2 x forbid
  exact ⟨y,n,fun e => n ((congrFun (show m.indication = m.permission from e) x).mp y)⟩

theorem reexamined (ok : Rules m) (e : m.e = Intersect m.floating m.rapid)
    (x : Ω) (post : m.ban x) (f : m.floating x) (n : m.rapid x) : ¬H8 m :=
  (fifty_two m ok x (e.symm ▸ (show Intersect m.floating m.rapid x from ⟨f,n⟩)) post).2.2

theorem retained (ok : Rules m) (e : m.e = Intersect m.floating m.rapid)
    (x : Ω) (post : m.ban x) (b : m.b x) (split : H4 m) : ¬H8 m := by
  rw [show m.b = Intersect m.floating m.rapid from split] at b
  exact reexamined m ok e x post b.1 b.2

theorem layered (d e ban : Region Ω) :
    ∃ indication permit : Region Ω, Included d indication ∧ Included e indication ∧
      Disjoint ban permit ∧ (∀ x, permit x ↔ indication x ∧ ¬ban x) :=
  ⟨fun x => d x ∨ e x, fun x => (d x ∨ e x) ∧ ¬ban x,
   fun _ => Or.inl, fun _ => Or.inr,fun _ h p => p.2 h,fun _ => Iff.rfl⟩

/-- 第49条的初次脉象即使在每个模型中都出现，复诊存续仍不足以判定。 -/
theorem persistence_open :
    Underdetermined (fun m : Bool → Prop => m false) (fun m => m true) :=
  ⟨⟨fun _ => True,trivial,trivial⟩, ⟨(· = false),rfl,by decide⟩⟩

/-- 一行的“同时出现”不提供未经证明的跨位、跨时、跨取法转移。 -/
theorem no_join {f n : Ω → Prop} (points : ∀ x, f x → ¬n x) :
    ¬∃ x, Intersect f n x := fun ⟨x,h⟩ => points x h.1 h.2

end MedicalHarness.Global.PulseRegions
