import MedicalHarness.Global.Books.LS.Pulse
import MedicalHarness.Studies.LS47

/-! 《五色》分部的不同判断及十三难、十六难同一面色的作用。
并列前件用于构造模型，不断言所有输入在现实同时可见。 -/
namespace MedicalHarness.Global.Books.LS.Classes
open MedicalHarness.Studies MedicalHarness.Studies.NJCore

/-- 十三难的当见与十六难的归属分别从已有表取值。 -/
def colors : List String := ["青","赤","黄","白","黑"]

def testFace (row : Terms × String) : Bool :=
  let p := row.1
  let f := "面" ++ row.2
  p.contains f && NJ16.verdict p [f] [] == none &&
    NJ16.verdict p (p.erase f) [] == none && NJ16.verdict p p [] == some true

set_option maxHeartbeats 1000000 in
theorem face_cases :
    (NJ16.patterns.zip colors).length = 5 ∧ (NJ16.patterns.zip colors).all testFace = true ∧
    colors.map (fun c => applyTable NJ08.color ["色" ++ c]) =
      [["当弦急"],["当浮大散"],["当中缓大"],["当浮涩短"],["当沉濡滑"]] := by decide

/-- 两条各自足以有面赤。同一观察仍不能唯一决定来自何处。 -/
def red (pericardium sea face : Prop) := (pericardium → face) ∧ (sea → face)

theorem nonunique :
    red True False True ∧ red False True True ∧ red True True True ∧ red False False True := by
  simp [red]

/-- 同一面色分两处问答，看热与看风各有依据。若额外规定所主只能有一项则失败。 -/
def indications (c : String) (r : String → Prop) :=
  (c = "黄" ∨ c = "赤") → r "热" ∧ r "风"

theorem two_readings {c : String} (color : c = "黄" ∨ c = "赤") :
    (∃ r, indications c r) ∧
    ¬∃ r, indications c r ∧ (∀ x y, r x → r y → x = y) := by
  refine ⟨⟨fun _ => True,fun _ => ⟨trivial,trivial⟩⟩,?_⟩
  rintro ⟨_,h,unique⟩
  exact (by decide : "热" ≠ "风") (unique _ _ (h color).1 (h color).2)

/-- 小愈与两颧位置全部对齐才可试用原先的比较。 -/
theorem cheeks (better pair thumb colored sudden : Prop) :
    (better → LS47.RedLaw pair thumb colored sudden) ↔
      ((better ∧ pair ∧ thumb ∧ colored) → sudden) := by
  simp [LS47.RedLaw]

/-- 两个脉位共用患者、病程与本次诊察，但在同一脉位不必兼有浮和沉。 -/
def atSite (e : Episode) (visit : Nat) (site : String) : Pulse.Sample :=
  ⟨⟨e,visit,site⟩,"未定",0⟩

theorem paired_sites (e : Episode) (visit : Nat) :
    ∃ r : Pulse.Reading,
      Pulse.together r (atSite e visit "脉口") ["浮","滑"] ∧
      Pulse.together r (atSite e visit "人迎") ["沉","滑"] ∧
      ¬∃ t, Pulse.together r t ["浮","沉"] := by
  let r : Pulse.Reading := fun t q =>
    (t = atSite e visit "脉口" ∧ q ∈ (["浮","滑"] : List String)) ∨
    (t = atSite e visit "人迎" ∧ q ∈ (["沉","滑"] : List String))
  refine ⟨r,fun _ h => .inl ⟨rfl,h⟩,fun _ h => .inr ⟨rfl,h⟩,?_⟩
  rintro ⟨t,h⟩
  have a := h "浮" (by decide)
  have b := h "沉" (by decide)
  simp [r] at a b
  exact Pulse.separate_sites e visit "未定" (a.symm.trans b)

theorem one_site (r : Pulse.Reading) (t : Pulse.Sample)
    (first : Pulse.together r t ["滑","盛","浮"]) (second : Pulse.together r t ["沉","滑"]) :
    r t "浮" ∧ r t "沉" := ⟨first _ (by decide),second _ (by decide)⟩

/-- 两支均已触发。疾病、比较尺度、目标时段作为三个独立坐标。 -/
structure Target where
  disease : Nat
  scale : Nat
  interval : Nat

def fits (a b c d : Prop) (x y : Target) (up down : Target → Prop) :=
  up x ∧ down y ∧ (a → x.disease = y.disease) ∧ (b → x.scale = y.scale) ∧
  (c → x.interval = y.interval) ∧ (d → ∀ t, up t → ¬ down t)

theorem trends (a b c d : Prop) :
    (∃ x y up down, fits a b c d x y up down) ↔ ¬(a ∧ b ∧ c ∧ d) := by
  classical
  constructor
  · rintro ⟨x,y,up,down,hu,hd,ha,hb,hc,h⟩ ⟨p,q,r,s⟩
    have eq : x = y := by
      have u := ha p
      have v := hb q
      have w := hc r
      cases x
      cases y
      simp_all
    exact h s y (eq ▸ hu) hd
  · intro ok
    let x : Target := ⟨0,0,0⟩
    let y : Target := ⟨if a then 0 else 1,if b then 0 else 1,if c then 0 else 1⟩
    refine ⟨x,y,(· = x),(· = y),rfl,rfl,fun h => (if_pos h).symm,
      fun h => (if_pos h).symm,fun h => (if_pos h).symm,?_⟩
    rintro s _ rfl eq
    have xyz : a ∧ b ∧ c := by
      by_cases p : a <;> by_cases q : b <;> by_cases r : c <;> simp_all [x,y]
    exact ok ⟨xyz.1,xyz.2.1,xyz.2.2,s⟩

end MedicalHarness.Global.Books.LS.Classes
