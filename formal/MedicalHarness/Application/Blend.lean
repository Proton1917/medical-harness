import MedicalHarness.Unified.TreeExtension
import MedicalHarness.Unified.FormulaScale

/-! 同一次合方。原方、药位出现处、已经核准可共用的药位键分别编号。
    同一键的各处只取一个共同量，每方各自保持整方量比。 -/
namespace MedicalHarness.Application.Blend
open MedicalHarness.Unified MedicalHarness.Unified.TreeExtension

abbrev Positive := {x : Rat // 0 < x}

structure Chart (I P D : Type) where
  owner : P → I
  key : P → D
  dose : P → Rat
  positive : ∀ p, 0 < dose p
  first : P → P
  same : ∀ p, key (first p) = key p
  unique : ∀ p q, key p = key q → first p = first q

variable {I P D : Type} (c : Chart I P D)

def Fits (s : I → Positive) :=
  ∀ p, (s (c.owner (c.first p))).val * c.dose (c.first p) =
    (s (c.owner p)).val * c.dose p

def Preserves (q : D → Rat) :=
  (∀ p, 0 < q (c.key p)) ∧ FormulaScale.ratios c.owner c.dose (q ∘ c.key)

theorem preserves_iff (q : D → Rat) :
    Preserves c q ↔ ∃ s : I → Positive, ∀ p, q (c.key p) = (s (c.owner p)).val * c.dose p := by
  constructor
  · rintro ⟨pos,h⟩
    have scale := (FormulaScale.ratios_iff _ _ _ c.positive pos).mp h
    obtain ⟨s,ok⟩ := (Core.fixed (fun i (x : Positive) => ∀ p, c.owner p = i →
      q (c.key p) = x.val * c.dose p)).mpr (by
        intro i
        obtain ⟨v,hv,k⟩ := scale i
        exact ⟨⟨v,hv⟩,k⟩)
    exact ⟨s,fun p => ok _ p rfl⟩
  · rintro ⟨s,h⟩
    have pos (p) : 0 < q (c.key p) := by
      rw [h]
      exact Rat.mul_pos (s _).property (c.positive p)
    refine ⟨pos,(FormulaScale.ratios_iff _ _ _ c.positive pos).mpr ?_⟩
    exact fun i => ⟨_,(s i).property,fun p e => by simp only [h,e]⟩

/-- 只需各处与本键首处相等。共同量只在实际出现的键上有约束。 -/
theorem shared_iff (s : I → Positive) :
    Fits c s ↔ ∃ q : D → Rat, ∀ p, q (c.key p) = (s (c.owner p)).val * c.dose p := by
  constructor
  · intro h
    obtain ⟨q,t⟩ := (Core.recover_iff (fun _ => True) c.key
      (fun p => (s (c.owner p)).val * c.dose p)).mpr (by
        intro p r _ _ same
        dsimp only
        rw [←h p,←h r,c.unique p r same])
    exact ⟨q,fun p => t p trivial⟩
  · rintro ⟨q,h⟩ p
    rw [←h,←h,c.same]

private def send (a b : P) (x : Positive) : Positive :=
  ⟨x.val * c.dose a / c.dose b, (Rat.lt_div_iff (c.positive b)).mpr
    (by simpa using Rat.mul_pos x.property (c.positive a))⟩

private theorem undo (a b : P) (x : Positive) : send c b a (send c a b x) = x := by
  apply Subtype.ext
  simp only [send,Rat.div_mul_cancel (Rat.ne_of_gt (c.positive b)),
    Rat.mul_div_cancel (Rat.ne_of_gt (c.positive a))]

/-- 同方重复位保留自环，不同键连接同两方时保留平行边。首处自身的边恒为一。 -/
def graph : Network (fun _ : I => Positive) where
  edge i j := {p : P // c.owner (c.first p) = i ∧ c.owner p = j}
  go e := send c (c.first e.val) e.val
  back e := send c e.val (c.first e.val)
  undo _ := undo c _ _
  redo _ := undo c _ _

theorem transport_iff (s : I → Positive) : Fits c s ↔ Respects (graph c) s := by
  constructor
  · intro h i j e
    rcases e with ⟨p,rfl,rfl⟩
    exact Subtype.ext (show (s (c.owner (c.first p))).val * c.dose (c.first p) / c.dose p =
      (s (c.owner p)).val by rw [h,Rat.mul_div_cancel (Rat.ne_of_gt (c.positive p))])
  · intro h p
    have e := congrArg Subtype.val (h _ _ ⟨p,rfl,rfl⟩)
    change (s (c.owner (c.first p))).val * c.dose (c.first p) / c.dose p =
      (s (c.owner p)).val at e
    exact (Rat.div_mul_cancel (Rat.ne_of_gt (c.positive p))).symm.trans
      (congrArg (· * c.dose p) e)

variable {i j : I}

/-- 路径乘积只使用原方量，不依赖任何待求倍率。 -/
def product : {i j : I} → Route (graph c) i j → Rat
  | _, _, .stay _ => 1
  | _, _, .along e => c.dose (c.first e.val) / c.dose e.val
  | _, _, .against e => c.dose e.val / c.dose (c.first e.val)
  | _, _, .chain p q => product p * product q

private theorem send_val (a b : P) (x : Positive) :
    (send c a b x).val = x.val * (c.dose a / c.dose b) := by
  have n := Rat.ne_of_gt (c.positive b)
  change x.val * c.dose a / c.dose b = _
  conv => rhs; rw [← Rat.mul_div_cancel (a := x.val * (c.dose a / c.dose b)) n,
    Rat.mul_assoc,Rat.div_mul_cancel n]

theorem travel_product (p : Route (graph c) i j) (x : Positive) :
    (travel p x).val = x.val * product c p := by
  induction p generalizing x with
  | stay => simp [travel,product]
  | along => exact send_val c _ _ x
  | against => exact send_val c _ _ x
  | chain p q hp hq =>
    simp only [travel,Function.comp_apply,hq,hp,product,Rat.mul_assoc]

def Balanced := ∀ i (p : Route (graph c) i i), product c p = 1

theorem necessary {s : I → Positive} (h : Fits c s) : Balanced c := by
  intro i p
  have t := travel_product c p (s i)
  rw [follow ((transport_iff c s).mp h),Rat.mul_comm] at t
  have e : product c p * (s i).val = 1 * (s i).val := t.symm.trans (Rat.one_mul _).symm
  simpa only [Rat.mul_div_cancel (Rat.ne_of_gt (s i).property)] using
    congrArg (· / (s i).val) e

def reachable (i j : I) := Nonempty (Route (graph c) i j)

abbrev Component := {e : I → Prop // ∃ i, reachable c i = e}

def part (i : I) : Component c := ⟨reachable c i,i,rfl⟩

noncomputable def root (u : Component c) : I := Classical.choose u.property

theorem part_root (u : Component c) : part c (root c u) = u :=
  Subtype.ext (Classical.choose_spec u.property)

theorem part_iff : part c i = part c j ↔ reachable c i j := by
  constructor
  · intro e
    have same : reachable c i = reachable c j := congrArg Subtype.val e
    rw [same]
    exact ⟨.stay _⟩
  · rintro ⟨p⟩
    apply Subtype.ext
    funext k
    exact propext ⟨fun ⟨q⟩ => ⟨.chain (reverse p) q⟩,fun ⟨q⟩ => ⟨.chain p q⟩⟩

theorem independent (h : Balanced c) (p q : Route (graph c) i j) (x : Positive) :
    travel p x = travel q x := by
  have closed : travel (.chain p (reverse q)) x = x := by
    apply Subtype.ext
    rw [travel_product,h,Rat.mul_one]
  have rev : travel (reverse q) (travel (G := graph c) p x) = x := closed
  exact (retrace (G := graph c) q (travel (G := graph c) p x)).symm.trans (congrArg (travel q) rev)

/-- 每个连通分量各给任意正值，都有且只有一套满足所有共用量等式的倍率。
    不要求连通、有限，孤立方也自成一个分量。 -/
theorem component_scales (h : Balanced c) (a : Component c → Positive) :
    ∃ s, Fits c s ∧ (∀ u, s (root c u) = a u) ∧
      ∀ t, Fits c t → (∀ u, t (root c u) = a u) → t = s := by
  have paths (i : I) : Nonempty (Route (graph c) (root c (part c i)) i) :=
    (part_iff c).mp (part_root c _)
  let path (i : I) := Classical.choice (paths i)
  let s (i : I) := travel (path i) (a (part c i))
  have fromRoot (i : I) (u : Component c) (e : part c i = u) :
      ∃ p : Route (graph c) (root c u) i, travel p (a u) = s i := by
    subst u
    exact ⟨path i,rfl⟩
  refine ⟨s,(transport_iff c s).mpr ?_,?_,?_⟩
  · intro i j edge
    obtain ⟨p,hp⟩ := fromRoot i (part c j) ((part_iff c).mpr ⟨.along edge⟩)
    rw [←hp]
    exact independent c h (.chain p (.along edge)) (path j) _
  · intro u
    obtain ⟨p,hp⟩ := fromRoot (root c u) u (part_root c u)
    exact hp.symm.trans (independent c h p (.stay _) _)
  · intro t ht init
    funext i
    have e := follow ((transport_iff c t).mp ht) (path i)
    rw [init] at e
    exact e.symm

theorem scales_iff : (∃ s, Fits c s) ↔ Balanced c := by
  refine ⟨fun ⟨_,h⟩ => necessary c h,fun h => ?_⟩
  obtain ⟨s,hs,_⟩ := component_scales c h (fun _ => ⟨1,by decide⟩)
  exact ⟨s,hs⟩

/-- 从共同投料量出发，判据只需检查各有限闭路的边商之积。 -/
theorem blend_iff : (∃ q, Preserves c q) ↔ Balanced c := by
  rw [←scales_iff]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨s,t⟩ := (preserves_iff c q).mp h
    exact ⟨s,(shared_iff c s).mpr ⟨q,t⟩⟩
  · rintro ⟨s,h⟩
    obtain ⟨q,t⟩ := (shared_iff c s).mp h
    exact ⟨q,(preserves_iff c q).mpr ⟨s,t⟩⟩

/-- 数学反例。依次为甲方 x、y，乙方 y、z，丙方 z、x。仅丙方的 x 取二。 -/
def triangle : Chart (Fin 3) (Fin 6) (Fin 3) where
  owner p := if p < 2 then 0 else if p < 4 then 1 else 2
  key p := if p = 0 ∨ p = 5 then 0 else if p < 3 then 1 else 2
  dose p := if p = 5 then 2 else 1
  positive := by decide
  first p := if p = 0 ∨ p = 5 then 0 else if p < 3 then 1 else 3
  same := by decide
  unique := by decide

def roundTrip : Route (graph triangle) 0 0 :=
  .chain (.along (j := 1) ⟨2,rfl,rfl⟩)
    (.chain (.along (j := 2) ⟨4,rfl,rfl⟩) (.against ⟨5,rfl,rfl⟩))

/-- 每次去掉一方，余下两方都能保持比例并共用药位。三方同取则闭路积为二。 -/
theorem triangle_obstruction :
    (∀ skip : Fin 3, ∃ s : Fin 3 → Positive,
      ∀ p, triangle.owner p ≠ skip → triangle.owner (triangle.first p) ≠ skip →
        (s (triangle.owner (triangle.first p))).val * triangle.dose (triangle.first p) =
        (s (triangle.owner p)).val * triangle.dose p) ∧
    product triangle roundTrip = 2 ∧ ¬∃ q, Preserves triangle q := by
  let s (skip i : Fin 3) : Positive :=
    if skip = 1 ∧ i = 0 then ⟨2,by decide⟩ else ⟨1,by decide⟩
  have pair : ∀ skip p, triangle.owner p ≠ skip →
      triangle.owner (triangle.first p) ≠ skip →
      (s skip (triangle.owner (triangle.first p))).val * triangle.dose (triangle.first p) =
      (s skip (triangle.owner p)).val * triangle.dose p := by
    unfold s
    decide +kernel
  refine ⟨fun skip => ⟨s skip,pair skip⟩,by decide +kernel,?_⟩
  exact fun h => (by decide +kernel : product triangle roundTrip ≠ 1) ((blend_iff triangle).mp h 0 roundTrip)

end MedicalHarness.Application.Blend
