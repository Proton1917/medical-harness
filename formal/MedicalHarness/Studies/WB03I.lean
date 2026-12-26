import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB03I
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨1337, ["燥久伤肝肾阴","上盛下虚","昼凉夜热","干咳"], ["三甲复脉汤","定风珠","专翕大生膏"]⟩,
  ⟨1337, ["燥久伤肝肾阴","上盛下虚","昼凉夜热","不咳"], ["三甲复脉汤","定风珠","专翕大生膏"]⟩,
  ⟨1338, ["本条暴虚易复"], ["三甲复脉汤","定风珠"]⟩,
  ⟨1338, ["本条久虚难复"], ["专翕大生膏"]⟩,
  ⟨1341, ["专翕大生膏","无力"], ["制洋参代人参"]⟩,
  ⟨1342, ["专翕大生膏","每殒胎必三月","肝虚而热"], ["加天冬桑寄生鹿茸"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def base := ["人参","茯苓","龟板","乌骨鸡","鳖甲","牡蛎","鲍鱼","海参","白芍","五味子",
  "麦冬","羊腰子","猪脊髓","鸡子黄","阿胶","莲子","芡实","熟地黄","沙苑蒺藜","白蜜","枸杞子"]
def extended := base ++ ["天冬","桑寄生","鹿茸"]

theorem counts : base.length = 3 * 7 ∧ extended.length = 3 * 8 ∧ extended.Nodup := by decide

theorem both : answers paths[0] paths[0].needs = answers paths[1] paths[1].needs ∧
    answers paths[0] paths[0].needs ≠ [] ∧
    answers paths[0] ["燥久伤肝肾阴","上盛下虚","昼热夜凉","干咳"] = [] := by decide


def findings : List Finding := [
  { id := "WB03I.branches"
    question := "第七十八条两种咳况是否都能成立，卷尾加方是否与自述计数一致？"
    evidence := [
      ⟨"WB03I", 1337, "七十八、燥久傷及肝腎之陰，上盛下虛，晝涼夜熱，或乾咳，或不咳，甚則痙厥者，三甲復脈湯主之，定風珠亦主之，專翕大生膏亦主之。"⟩,
      ⟨"WB03I", 1338, "再暴虛易復者，則用二湯；久虛難復者，則用專翕。"⟩,
      ⟨"WB03I", 1339, "三甲復脈湯、定風珠（並見前）"⟩,
      ⟨"WB03I", 1340, "專翕大生膏（酸甘鹹法）"⟩,
      ⟨"WB03I", 1341, "人參（二斤，無力者以制洋參代之）　茯苓（二斤）　龜板（另熬膠，一斤）　烏骨雞（一對）　鱉甲（一斤，另熬膠）　牡蠣（一斤）　鮑魚（二斤）　海參（二斤）　白芍（二斤）　五味子（半斤）　麥冬（二斤，不去心）　羊腰子（八對）　豬脊髓（一斤）　雞子黃（二十丸）　阿膠（二斤）　蓮子（二斤）芡實（三斤）　熟地黃（三斤）　沙苑蒺藜（一斤）　白蜜（一斤）　枸杞子（炒黑，一斤）"⟩,
      ⟨"WB03I", 1342, "上藥分四銅鍋（忌鐵器，攪用銅勺），以有情歸有情者二，無情歸無情者二，文火細鍊三晝夜，去渣；再熬六晝夜；陸續合為一鍋，煎煉成膏，末下三膠，合蜜和勻，以方中有粉無汁之茯苓、白芍、蓮子、芡實為細末，合膏為丸。每服二錢，漸加至三錢，日三服，約一日一兩，期年為度。每殞胎必三月，肝虛而熱者，加天冬一斤，桑寄生一斤，同熬膏，再加鹿茸二十四兩為末（本方以陰生於八，成於七，故用三七二十一之奇方，守陰也。加方用陽生於七，成於八，三八二十四之偶方，以生胎之陽也。古法通方多用偶，守法多用奇，陰陽互也）。"⟩]
    premises := [
      "干咳、不咳分支，痉厥只限甚者。三方并列，暴虚与久虚依按语分列。",
      "卷尾专翕大生膏按题下原列名目计数，代人参不另加一味，另加三味只在胎事兼证下。"]
    result := "两种咳况都可引出三方选项，昼夜倒置不足。本方二十一味、加方二十四味符合卷尾自述。制膏及服用文字归本卷，未检验其效验或数理解释。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``both, ``counts]
    data := Json.obj [("paths", describeAll paths), ("base", .strings base), ("extended", .strings extended)] }]

end MedicalHarness.Studies.WB03I
