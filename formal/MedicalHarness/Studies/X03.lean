import MedicalHarness.Research
import MedicalHarness.Studies.LS25
import MedicalHarness.Studies.SW65

namespace MedicalHarness.Studies.X03
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
/-- “先热后中满”在素问是明列分支。灵枢是否能援用“病”项另定。 -/
abbrev Guide := String → String → Nat → Nat → String → Prop
def Both (su li : Guide) :=
  (∀ i j, i < j → su "病" "中滿" i j "標" ∧ su "熱" "中滿" i j "標") ∧ LS25.Respects li
def bridge (li : Guide) := ∀ i j, li "病" "中滿" i j "標" → li "熱" "中滿" i j "標"

def explicit (a b : String) (i j : Nat) (t : String) :=
  (a = "病" ∨ a = "熱") ∧ b = "中滿" ∧ i < j ∧ t = "標" ∧
    (⟨.advice,"治标"⟩ : SWCore.Fact) ∈ SWCore.run SW65.rules
      [⟨.before,if a = "熱" then "热" else a⟩,⟨.after,"中满"⟩]

theorem base {li : Guide} (l : LS25.Respects li) : Both explicit li :=
  ⟨fun _ _ h => ⟨⟨.inl rfl,rfl,h,rfl,SWCore.entails.mp SW65.illFull.1⟩,
    ⟨.inr rfl,rfl,h,rfl,SWCore.entails.mp SW65.heatFull.1⟩⟩,l⟩

theorem with_and_without :
    (Both explicit LS25.Rule ∧ ¬LS25.Rule "熱" "中滿" 1 2 "標") ∧
    (Both explicit LS25.broaden ∧ bridge LS25.broaden) := by
  refine ⟨⟨base LS25.undecided.1.1,LS25.undecided.1.2⟩,
    base LS25.undecided.2.1,?_⟩
  rintro i j (h | ⟨e,_⟩)
  · exact .inr ⟨rfl,h⟩
  · exact (by decide : "病" ≠ "熱") e |>.elim

theorem align {su li : Guide} (r : Both su li) (link : bridge li) {i j : Nat}
    (h : i < j) : su "熱" "中滿" i j "標" ∧ li "熱" "中滿" i j "標" :=
  ⟨(r.1 _ _ h).2,LS25.via_bridge r.2 link h⟩

theorem order_exact (i j : Nat) :
    (explicit "熱" "中滿" i j "標" ∧ LS25.broaden "熱" "中滿" i j "標") ↔ i < j :=
  ⟨fun p => p.1.2.2.1, align with_and_without.2.1 with_and_without.2.2⟩

theorem reversed_and_unknown :
    ¬LS25.broaden "熱" "中滿" 2 1 "標" ∧
    (∃ i j, LS25.broaden "熱" "中滿" i j "標") ∧
    (∃ i j, ¬LS25.broaden "熱" "中滿" i j "標") := by
  have no : ¬LS25.broaden "熱" "中滿" 2 1 "標" := by
    unfold LS25.broaden
    decide
  exact ⟨no,⟨1,2,LS25.undecided.2.2⟩,⟨2,1,no⟩⟩

def evidence : List Quote := [⟨"SW65",1319,"先病而後中滿者，治其標"⟩,
  ⟨"SW65",1319,"先熱而後生中滿者，治其標"⟩,⟨"LS25",2427,"先病而後中滿者，治其標"⟩,
  ⟨"LS25",2427,"先熱而後生病者，治其本"⟩]

def findings : List Finding := [
  ⟨"X03.bridge","灵枢可否仅凭明列分支推出先热后中满治标？",evidence,
    ["同一病程，先后取严格小于。两书各按明列的充分条件。","另试仅在这条规则中把先热当作先病。"],
    "素问直接载明。保持素问两分支不变，灵枢有准许和不准许该推导的两个解释。加局部归类后两书结论相合。",
    .insufficient,[``base,``with_and_without,``align],
    obj [("explicit_in_lingshu",flag (decide (LS25.Rule "熱" "中滿" 1 2 "標"))),
      ("illness_in_lingshu",flag (decide (LS25.Rule "病" "中滿" 1 2 "標")))]⟩,
  ⟨"X03.order","有归类依据时，颠倒先后或缺失时点能否仍触发？",evidence,
    ["只计算本组分支，灵枢允许按先病处理。缺少时点时考察两种补全。"],
    "两条指定路径同时成立恰需先热后中满。颠倒时本路径不成立，未知时可以有两种结果，均不引出禁令。",
    .proved,[``order_exact,``reversed_and_unknown],rows ([(1,2),(2,1),(1,1)].map fun (i,j) =>
      obj [("heat_time",num i),("fullness_time",num j),("matches",flag (decide (i < j)))])⟩]

end MedicalHarness.Studies.X03
