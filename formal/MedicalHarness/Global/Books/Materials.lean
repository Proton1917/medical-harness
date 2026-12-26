import MedicalHarness.Global.Books.BC
import MedicalHarness.Studies.X09
import MedicalHarness.Studies.WBMoreRecipes1
import MedicalHarness.Studies.WBMoreRecipes2
import MedicalHarness.Studies.WBPassagesLower

/-! 本草条目与方中实列药物的对读。书证控制对应的启用范围，药名、部位、
制法和方次分别绑定。对应本身没有向药物功效、方证或安全性传递的规则。 -/
namespace MedicalHarness.Global.Books.Materials
open MedicalHarness.Studies MedicalHarness.Studies.BCCore

def prescription (r : WBMoreCore.Recipe) := r.entries.map (·.drug.wording)

theorem rhubarb :
    X09.mainDrug.main.name = "大黃" ∧ (X09.words X09.large).head? = some "大黃（四兩，酒洗）" ∧
    (X09.words X09.small).head? = some "大黃（四兩，酒洗）" ∧
    (prescription WBMoreRecipes2.form02A[0]).head? = some "大黃（六錢）" ∧
    X20.names X20.song.drugs = BC.trio.map (·.main.name) ∧
    X20.names X20.jin.drugs = BC.trio.map (·.main.name) :=
  ⟨rfl,rfl,rfl,rfl,BC.column_bridge.2.1,BC.column_bridge.2.2.1⟩

def clearing := prescription WBMoreRecipes1.form01C[1]
def replenishing := prescription WBMoreRecipes2.form02B[1]

theorem mai :
    clearing[5]? = some "連心麥冬（三錢）" ∧ clearing[2]? = some "竹葉捲心（二錢）" ∧
    replenishing = ["元參（一兩）","麥冬（連心，八錢）","細生地（八錢）"] ∧
    (BC011.rows[3].claims.filter (·.kind == .indication)).map Claim.term =
      ["心腹結氣","傷中","傷飽","胃絡脈絕","羸瘦","短氣"] ∧
    has BC121.rows ⟨133,.main,"玄參",.indication,"","","腹中寒熱積聚"⟩ = true ∧
    has BC001.rows ⟨6,.state,"生者",.name,"","","生者"⟩ = true := by decide

theorem mulberry :
    JGMore.formsJG18[2].title = "王不留行散" ∧
    JGMore.formsJG18[2].drugs[2].wording = "桑東南根白皮（十分，三月三日採）" ∧
    BC181.rows[4].main.name = "桑根白皮" ∧
    has BC181.rows ⟨185,.part,"葉",.effect,"","出","汗"⟩ = true ∧
    has BC181.rows ⟨185,.main,"桑根白皮",.effect,"","出","汗"⟩ = false := by decide

/-- 实际规则以方中所列一味及其量法的全部证据为输入。对应可以开关，
命题同时保存方次与药位，不能把同一主药的另一种制法代入。 -/
structure Reference where
  formulation : Nat
  position : Nat
  ingredient : String
  material : String
  selection : String
  attributes : List (String × String)
  deriving DecidableEq

def Holds {α : Type} (enabled : Prop) (e : α → Prop)
    (r : Reference) (needs : List α) (answer : Reference → Prop) :=
  enabled → (∀ x ∈ needs, e x) → answer r

theorem reference_iff {α : Type} (enabled : Prop) (e : α → Prop) (r q : Reference) (needs : List α) :
    (∀ answer, Holds enabled e r needs answer → answer q) ↔
    q = r ∧ enabled ∧ ∀ x ∈ needs, e x := by
  constructor
  · exact fun h => h (fun z => z = r ∧ enabled ∧ ∀ x ∈ needs, e x)
      (fun on all => ⟨rfl,on,all⟩)
  · rintro ⟨rfl,on,all⟩ _ h
    exact h on all

/- 对应全开、前件全齐，仍有保留全部原表而不把叶的功效写入根皮的模型。 -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem no_transfer {α : Type} (e : α → Prop) (rs : List (Reference × List α)) :
    ∃ model, Fits BC346.allRows model ∧
      model ⟨185,.part,"葉",.effect,"","出","汗"⟩ ∧
      ¬model ⟨185,.main,"桑根白皮",.effect,"","出","汗"⟩ ∧
      ∀ x ∈ rs, Holds True e x.1 x.2 (fun q => q ∈ rs.map Prod.fst) := by
  refine ⟨_,compatible _,(has_iff _ _).mp (by decide),?_,fun x hx _ _ => List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  intro h
  have miss : has BC346.allRows ⟨185,.main,"桑根白皮",.effect,"","出","汗"⟩ = false := by decide
  exact Bool.false_ne_true (miss.symm.trans ((has_iff _ _).mpr h))

theorem dry_evidence :
    has BC001.rows ⟨6,.main,"乾地黃",.nature,"","","寒"⟩ = true ∧
    WBPassagesLower.traditional[1]? = some ("干地黄","甘平") ∧
    "乾地黃" ∈ WBMoreCore.names WBMoreRecipes3.form03A[0] :=
  ⟨by decide,rfl,WBPassagesLower.distinct_labels.2.2.1⟩

/-- 本经的寒作为固定背景。采信吴氏所引“本草”中的平、把两处药性适用域
对齐、寒平互斥，均为另加条件。保留转引不等于采信转引。 -/
def Nature (accept same exclusive flatQuoted flatHere : Bool) :=
  (accept = true → flatQuoted = true) ∧ (same = true → flatQuoted = flatHere) ∧
  (exclusive = true → flatHere = false)

theorem nature_iff (accept same exclusive : Bool) :
    (∃ x y, Nature accept same exclusive x y) ↔
    ¬(accept = true ∧ same = true ∧ exclusive = true) := by
  constructor
  · rintro ⟨x,y,a,b,c⟩ ⟨ha,hb,hc⟩
    exact Bool.false_ne_true ((c hc).symm.trans ((b hb).symm.trans (a ha)))
  · intro h
    refine ⟨accept,accept && same,id,?_,?_⟩
    · intro hs
      simp [hs]
    · intro he
      cases accept <;> cases same <;> simp_all

end MedicalHarness.Global.Books.Materials
