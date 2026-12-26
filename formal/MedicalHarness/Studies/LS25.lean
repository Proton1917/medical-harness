import MedicalHarness.Research

namespace MedicalHarness.Studies.LS25
open MedicalHarness.Research MedicalHarness.Export

def register : List (String × String × String) :=
  [("病","逆","本"), ("逆","病","本"), ("寒","病","本"), ("病","寒","本"),
   ("熱","病","本"), ("泄","他病","本"), ("病","中滿","標"), ("病","泄","本"),
   ("中滿","煩心","本"), ("小大便不利","他病","本")]

def Rule (earlier later : String) (i j : Nat) (target : String) : Prop :=
  i < j ∧ (earlier,later,target) ∈ register

instance (a b : String) (i j : Nat) (t : String) : Decidable (Rule a b i j t) := by
  unfold Rule
  infer_instance

theorem ordered : register.length = 10 ∧
    (register.map (fun (a,b,_) => (a,b))).Nodup ∧
    (register.filter (fun (_,_,t) => t == "標")) = [("病","中滿","標")] ∧
    Rule "病" "中滿" 1 2 "標" ∧ Rule "熱" "病" 1 2 "本" := by decide

theorem illness_full {i j : Nat} (h : i < j) : Rule "病" "中滿" i j "標" :=
  ⟨h, by decide⟩

theorem no_reverse {a b t : String} {i j : Nat} (r : Rule a b i j t) :
    ¬Rule a b j i t := fun h => Nat.lt_asymm r.1 h.1

def Respects (guide : String → String → Nat → Nat → String → Prop) :=
  ∀ a b i j t, Rule a b i j t → guide a b i j t

def broaden (a b : String) (i j : Nat) (t : String) :=
  Rule a b i j t ∨ (a = "熱" ∧ Rule "病" b i j t)

theorem undecided : (Respects Rule ∧ ¬Rule "熱" "中滿" 1 2 "標") ∧
    (Respects broaden ∧ broaden "熱" "中滿" 1 2 "標") :=
  ⟨⟨fun _ _ _ _ _ h => h, by decide⟩, fun _ _ _ _ _ h => .inl h,
    .inr ⟨rfl, illness_full (by decide)⟩⟩

theorem via_bridge {guide : String → String → Nat → Nat → String → Prop}
    (base : Respects guide) (bridge : ∀ i j, guide "病" "中滿" i j "標" →
      guide "熱" "中滿" i j "標") {i j : Nat} (h : i < j) : guide "熱" "中滿" i j "標" :=
  bridge i j (base _ _ _ _ _ (illness_full h))

def Priority (excess : Bool) (root branch : Nat) :=
  if excess then root < branch else branch < root

theorem alternatives : Priority true 1 2 ∧ Priority false 2 1 ∧
    ¬Priority true 2 1 ∧ ¬Priority false 1 2 := by simp [Priority]

theorem simultaneous_conflict (e : Bool) (r b : Nat) (order : Priority e r b)
    (together : r = b) : False := by
  cases e <;> simp [Priority,together] at order

def elimination (free : Bool) := if free then "本" else "標"
theorem different_scope : elimination false = "標" ∧ Rule "小大便不利" "他病" 1 2 "本" ∧
    ¬Rule "小大便不利" "他病" 1 2 "標" := by decide

def findings : List Finding := [
  { id := "LS25.order"
    question := "先热后中满能否据病本直接判治标？"
    evidence := [⟨"LS25", 2427, "先病而後逆者，治其本，先逆而後病者，治其本，先寒而後生病者，治其本。先病而後生寒者，治其本。先熱而後生病者，治其本。先泄而後生他病者，治其本。必且調之，乃治其他病。先病而後中滿者，治其標。先病後泄者，治其本。先中滿而後煩心者，治其本。有客氣，有同氣，大小便不利，治其標。大小便利，治其本。病發而有餘，本而標之，先治其本，後治其標。病發而不足，標而本之，先治其標，後治其本。謹詳察間甚，以意調之，間者并行，甚為獨行。先小大便不利而後生他病者，治其本也。"⟩]
    premises := ["先后取同一病程的严格时间序，只记录十个明列组合。病、他病、热分别保留。",
      "指南只须包含这十组规则。另试仅在先病后中满这一语境下把热纳入病。"]
    result := "明文支持先病后中满治标，先热后生病治本。只保留明列项与额外涵盖先热后中满两种模型都相容。添加指称前提后可推治标，倒序和同刻均不能触发。"
    status := .insufficient
    proofs := [``ordered, ``illness_full, ``no_reverse, ``undecided, ``via_bridge]
    data := Json.rows (register.map fun (a,b,t) => .obj [("first",.str a),("second",.str b),("target",.str t)]) },
  { id := "LS25.scope"
    question := "大小便不利的当下判断可以替换先有此证后生他病的规则吗？"
    evidence := [⟨"LS25", 2427, "大小便不利，治其標。大小便利，治其本。"⟩,
      ⟨"LS25", 2427, "先小大便不利而後生他病者，治其本也。"⟩]
    premises := ["当下二便通利与不利分开。两种字序暂作对读，未把病程先后的条件抹去。"]
    result := "当下不利一项指向标。先不利后他病这一组合明列治本，不能把两者当作同一规则。"
    status := .refuted
    proofs := [``different_scope]
    data := Json.strings [elimination false,elimination true] },
  { id := "LS25.priority"
    question := "把间者并行理解为标本必须同时处理，与严格次序相容吗？"
    evidence := [⟨"LS25", 2427, "病發而有餘，本而標之，先治其本，後治其標。病發而不足，標而本之，先治其標，後治其本。謹詳察間甚，以意調之，間者并行，甚為獨行。"⟩]
    premises := ["有余与不足按各自语境给出严格处置时间序。再试不分语境强加同一对操作同时发生。"]
    result := "两种次序分别相容。额外强加同时则都冲突，故并行是否为例外、或另有范围须据文辨析。"
    status := .conflict
    proofs := [``alternatives, ``simultaneous_conflict]
    data := Json.strings ["有余先本","不足先标"] }]

end MedicalHarness.Studies.LS25
