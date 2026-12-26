import MedicalHarness.Research

namespace MedicalHarness.Studies.LS19
open MedicalHarness.Research MedicalHarness.Export

def Early (d : Nat) (quiet restless : Prop) := d = 3 ∧ quiet ∧ restless
def Late (d : Nat) (sign : Prop) := (d = 7 ∨ d = 8) ∧ sign

theorem cases_by_day : Early 3 True True ∧ ¬Early 4 True True ∧
    Late 7 True ∧ Late 8 True ∧ ¬Late 9 True ∧ ¬Late 7 False := by simp [Early, Late]

theorem disjoint {d : Nat} {q r s : Prop} (h : Early d q r) (k : Late d s) : False := by
  unfold Early at h
  unfold Late at k
  omega

theorem concurrent : Late 7 (True ∧ True) ∧ Late 7 (True ∧ True ∧ True) :=
  ⟨⟨.inl rfl,trivial,trivial⟩, .inl rfl,trivial,trivial,trivial⟩

def fifth (sweating heavy vomit blood : Prop) :=
  (¬sweating ∧ vomit ∧ blood, heavy ∧ vomit ∧ blood)

theorem comparison : (fifth False False True True).1 ∧ ¬(fifth False False True True).2 ∧
    ¬(fifth True True True True).1 ∧ (fifth True True True True).2 := by simp [fifth]

theorem incompatible {s h v b : Prop} (massive : h → s)
    (a : (fifth s h v b).1) (c : (fifth s h v b).2) : False := a.1 (massive c.1)

/-- 病名、伴随限定、所及或次第。后续处理不能去掉“不已”。 -/
def renalNext (renal first persists : Prop) := renal ∧ first ∧ persists
theorem contingent :
    renalNext True True True ∧ ¬renalNext True True False ∧ ¬renalNext True False True :=
  by simp [renalNext]

def reports : List (String × String × String) :=
  [("四時氣","善嘔","邪在膽，逆在胃"), ("五邪","邪在肺","病皮膚痛"),
   ("寒熱病","皮寒熱","不得汗"), ("寒熱病","肌寒熱","不得汗"),
   ("癲狂","癲疾始生","先不樂"), ("癲狂","狂始生","先自悲也")]

theorem not_unique : reports.length = 6 ∧ ¬(reports.map (·.2.2)).Nodup ∧
    (reports.map (·.2.1)).Nodup := by decide

def findings : List Finding := [
  { id := "LS19.timing"
    question := "热病三日与七八日诸条可只据日数择一吗？"
    evidence := [⟨"LS19", 2416, "熱病三日而氣口靜，人迎躁者，取之諸陽，五十九刺"⟩,
      ⟨"LS19", 2416, "熱病七日八日，脈口動，喘而短者，急刺之，汗且自出，淺刺手大指間。熱病七日八日，脈微小，病者溲血，口中乾，一日半而死。"⟩]
    premises := ["三日须兼气口静、人迎躁。七八日一条取脉口动及喘而短，另一条取脉微小、溲血、口中干。不加两组脉候互斥。"]
    result := "同次观察的三日与七八日不相容。第七日两组病候可同时赋真，也可缺任一组，不由日数唯一决定。第四日、第九日均在相应窗口外。"
    status := .refuted
    proofs := [``cases_by_day, ``disjoint, ``concurrent]
    data := Json.obj [("early",.num 3),("later",.array [.num 7,.num 8])] },
  { id := "LS19.citation"
    question := "原病篇第八条引热病可逐项当作灵枢原句吗？"
    evidence := [⟨"LS19", 2416, "熱病七日八日，脈口動，喘而短者"⟩,
      ⟨"WB00B", 42, "熱病七日八日動喘而弦者"⟩,
      ⟨"LS19", 2416, "熱在髓，死，不可治。"⟩,
      ⟨"WB00B", 43, "熱在骨髓，死不可治。"⟩,
      ⟨"LS19", 2416, "脈盛躁得汗靜者，生。"⟩,
      ⟨"WB00B", 44, "脈盛躁，得汗靜者生。"⟩,
      ⟨"LS19", 2416, "五曰，汗不出，嘔下血者，死。"⟩,
      ⟨"WB00B", 45, "五曰汗大出，嘔。下血者死。"⟩]
    premises := ["两书现存文字分别保存，不把短改弦，不把髓自动换为骨髓。",
      "第五项暂将呕与下血均作所需条件，汗大出蕴含出汗，比较同一时点。温病括注及第八条后续解释不回填灵枢。"]
    result := "两书均引及汗后脉静及九项禁刺。第五项一取汗不出，一取汗大出，同一时点不能兼具，两方向均有反例。这是原引比较。校读据吴氏自注等取汗不出，见联合证明 X16。"
    status := .refuted
    proofs := [``comparison, ``incompatible]
    data := Json.strings ["汗不出","汗大出"] },
  { id := "LS19.sequence"
    question := "相同表现可否唯一定位，后续处置可否略去先后条件？"
    evidence := [⟨"LS19", 2384, "善嘔，嘔有苦，長太息，心中憺憺，恐人將捕之，邪在膽，逆在胃，膽液泄則口苦，胃氣逆則嘔苦，故曰嘔膽。取三里以下，胃氣逆，則刺少陽血絡，以閉膽逆，卻調其虛實，以去其邪。"⟩,
      ⟨"LS19", 2391, "邪在肺，則病皮膚痛，寒熱，上氣喘，汗出，欬動肩背，取之膺中外腧，背三節五藏之傍，以手疾按之，快然乃刺之，取之缺盆中以越之。"⟩,
      ⟨"LS19", 2399, "皮寒熱者，不可附席，毛髮焦，鼻槁腊，不得汗，取三陽之絡，以補手太陰。肌寒熱者，肌痛，毛髮焦而脣槁腊，不得汗，取三陽於下，以去其血者，補足太陰，以出其汗。骨寒熱者，病無所安，汗注不休，齒未槁，取其少陰於陰股之絡。齒已槁，死不治，骨厥亦然。"⟩,
      ⟨"LS19", 2407, "癲疾始生，先不樂"⟩,
      ⟨"LS19", 2410, "狂始生，先自悲也"⟩,
      ⟨"LS19", 2422, "厥心痛，與背相控善瘛，如從後觸其心，傴僂者，腎心痛也，先取京骨崑崙。發鍼不已，取然谷。"⟩]
    premises := ["记录只摘相应病位或先见分句，善呕其余条件仍见原文，不把摘词当充分前提。",
      "厥病肾心痛一例只在前项完成且不已时触发本句后项。"]
    result := "皮寒热与肌寒热同见不得汗。肾心痛例若前项未作或其后已止，不能按此句接续。"
    status := .refuted
    proofs := [``not_unique, ``contingent]
    data := Json.rows (reports.map fun (n,s,v) => .strings [n,s,v]) }]

end MedicalHarness.Studies.LS19
