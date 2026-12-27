import MedicalHarness.Application.Decision
import MedicalHarness.Unified.FormulaScale
import MedicalHarness.Studies.SH05B
import MedicalHarness.Studies.WB01A
import MedicalHarness.Studies.WB01B
import MedicalHarness.Studies.WB01D

/-! 两书的桂枝汤和吴氏第七条。把各书已登记的分支作为读数。
    本节只要求满足指定路径，不宣称所引方是该病全部可选的方。 -/
namespace MedicalHarness.Application.Prescriptions

open MedicalHarness.Studies MedicalHarness.Exceptions MedicalHarness.Unified
open MedicalHarness.Application.Decision

/-- 第十三条和吴氏第四条的适用性分别核查。
    前者的五组输入必须指向同一诊，后者只在明列风温的试例下取值。 -/
theorem sources :
    SH05B.readings[6].groups = [["太阳病"],["头痛"],["发热"],["汗出"],["恶风"]] ∧
    SH05B.readings[6].claim = "桂枝汤" ∧
    SHCore.fires SH05B.readings[6] SHCore.firstOnly ∧
    (∀ i, i < 5 → ¬SHCore.fires SH05B.readings[6] (SHCore.withoutGroup i)) ∧
    ByFourth (extend .silent) .firstOnly .windWarmth earlyCold .guizhi ∧
    ¬ByFourth (extend .silent) .firstOnly .dampWarmth earlyCold .guizhi :=
  ⟨by decide,by decide,SHCore.witness _ (by decide),
   fun i h => SHCore.missing _ i h,
   (branch_examples (extension_faithful _) (by decide)).1,
   excluded_cannot_trigger (extension_faithful _) (by decide)⟩

/-- 只读两处方文的前两个药位。不折算本间单位。 -/
theorem quantities :
    SH05B.formulas[0].headingLine = 194 ∧
    (SH05B.listed 0).take 2 = ["桂枝（三兩，去皮）","芍藥（三兩）"] ∧
    (WB01A.formula .guizhi).take 2 =
      [("桂枝","桂枝",6,"钱"),("芍藥","炒芍药",3,"钱")] := by decide

/-- false 指所引仲景分支，true 指所引吴氏分支。两项均已满足相应的前提。
    只保留名称、桂枝及芍药两项正有理投料量。 -/
def column (w : Bool) (a : String × Rat × Rat) :=
  a.1 = "桂枝汤" ∧ 0 < a.2.2 ∧
    a.2.1 = (if w then 2 else 1 : Rat) * a.2.2

theorem live (w : Bool) : ∃ a, column w a := by
  cases w
  · exact ⟨("桂枝汤",3,3),by unfold column; grind⟩
  · exact ⟨("桂枝汤",6,3),by unfold column; grind⟩

theorem disjoint (a : String × Rat × Rat) (h : column false a) (k : column true a) :
    False := by
  simp only [column, Bool.false_eq_true, if_false, if_true] at h k
  grind

/-- 每家同名可选，任意正比例缩放后都没有共同投料量。
    即使另要求一个共同的水、取液、每服之比，这个障碍也不消失。 -/
theorem strict :
    shared (fun _ => True) (fun w => Core.image (column w) Prod.fst) "桂枝汤" ∧
    ¬Core.image (shared (fun _ => True) column) Prod.fst "桂枝汤" ∧
    FormulaScale.method 7 3 1 := by
  refine ⟨⟨⟨false,trivial⟩,?_⟩,?_,FormulaScale.method_not_formula.1⟩
  · intro w _
    obtain ⟨a,h⟩ := live w
    exact ⟨a,h,h.1⟩
  · rintro ⟨a,⟨_,h⟩,_⟩
    exact disjoint a (h false trivial) (h true trivial)

/-- 恰好要传出什么，不限定编号方式。区分这两处来源既必要又充分。
    此处论方文选择，不称为临床需要询问的症状。 -/
theorem exactly {K : Type} (k : Bool → K) :
    (∀ w a, stitch (fun _ => True) column k w a ↔ True ∧ column w a) ↔
      k false ≠ k true := by
  rw [stitch_iff]
  constructor
  · intro h same
    obtain ⟨a,r⟩ := live false
    exact disjoint a r (h _ _ trivial trivial same ▸ r)
  · intro ne x y _ _ e
    cases x <;> cases y
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl

/-- 不凭缺项断言不能用。同一行的六条注文只作有条件的解释；
    去掉其中一项后别条能否继续支持同名方案，另由 other 判定。 -/
def seventh := WB01B.paths[7]

theorem seventh_input :
    seventh.needs = ["太阴温病","脉浮洪","舌黄","渴甚","大汗","面赤","恶热"] ∧
    seventh.options = ["白虎汤"] ∧
    (WB01B.paths.drop 12 |>.take 4 |>.map (·.needs)) =
      [["脉浮弦而细"],["脉沉"],["不渴"],["汗不出"]] := by decide

theorem seventh_drop (i : String) (hi : i ∈ seventh.needs) (other : Prop) :
    let rest := seventh.needs.filter (· != i)
    ("白虎汤" ∈ WBCore.answers seventh seventh.needs) ∧
    (("白虎汤" ∈ WBCore.answers seventh rest ∨ other) ↔ other) := by
  refine ⟨by decide,?_⟩
  have h : i ∉ seventh.needs.filter (· != i) := by simp
  simp [WBCore.missing _ _ _ hi h]

/-- 同一份病史上，病机释义与选方分别读取。若列明的方证不读内部量，
    只要每一份解释仍有扩充，去掉该量就保住所有追加资料下的方证判断。 -/
theorem omit_iff {X B : Type} (T : X → Prop) (H : X → B → Prop) :
    (∀ e, MedicalHarness.Global.Reachable T e ↔ MedicalHarness.Global.Reachable
      (fun z : X × B => T z.1 ∧ H z.1 z.2) (e ∘ Prod.fst)) ↔
      ¬∃ x, gap T H x :=
  (Core.all_tests _ _ _).symm.trans (domain_iff _ _)

/-- 形似伤寒只在第二十二条本次取义。自注四候可否合成该项，由参数决定。 -/
def summer (read : Bool) (g : List String) :=
  let like := ["头痛","身痛","发热","恶寒"].all g.contains
  WBCore.answers WB01D.paths[0] (if read && like then "形似伤寒" :: g else g)

def nine := ["头痛","身痛","发热","恶寒","右脉洪大而数","左脉小于右","口渴甚","面赤","汗大出"]

theorem summer_scope :
    summer true nine = ["暑温在手太阴、白虎汤"] ∧ summer false nine = [] ∧
    (∀ s ∈ nine, summer true (nine.filter (· != s)) = []) ∧
    (∀ g, "形似伤寒" ∉ g → summer false g = []) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro g absent
  exact WBCore.missing WB01D.paths[0] g _ (by decide) absent

/-- 第五条。其余前件相同，余病不解已知；悉减时依自注细化本次所指。
    方案位只问是否减制，不把幅度当作已知。 -/
def nextDose (less choice : Bool) :=
  let given := WB01B.prior ++ ["余病不解"] ++ (if less then ["余证悉减"] else [])
  let reduce := (WBCore.answers WB01B.paths[1] given).contains "减银翘散之制"
  if choice then reduce else (WBCore.answers WB01B.paths[0] given).contains "银翘散" && !reduce

theorem fifth_answer :
    (∀ x a, nextDose x a = true ↔ a = x) ∧
    (∀ x, ∃ a, nextDose x a = true) ∧
    ¬(∃ a, ∀ x, nextDose x a = true) := by
  decide

theorem fifth_key {K : Type} (k : Bool → K) :
    Obstruction.Selects (fun x a => nextDose x a = true) (fun _ => True)
      (fun x r => k x = r) ↔ k false ≠ k true := by
  have eq : (fun x a => nextDose x a = true) = (fun x a => a = id x) :=
    funext fun x => funext fun a => propext (fifth_answer.1 x a)
  rw [eq,Obstruction.recovery]
  constructor
  · exact fun h e => Bool.false_ne_true (h false true trivial trivial e)
  · intro ne x y _ _ same
    cases x <;> cases y <;> simp_all

end MedicalHarness.Application.Prescriptions
