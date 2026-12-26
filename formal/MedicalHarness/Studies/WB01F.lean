import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB01F
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨296, ["头痛恶寒","身重疼痛","舌白不渴","脉弦细而濡","面色淡黄","胸闷不饥","午后身热"], ["湿温、三仁汤"]⟩,
  ⟨296, ["本条湿温","汗之"], ["神昏耳聋"]⟩,
  ⟨296, ["本条湿温","汗之","甚"], ["目瞑不欲言"]⟩,
  ⟨296, ["本条湿温","下之"], ["洞泄"]⟩,
  ⟨296, ["本条湿温","润之"], ["病深不解"]⟩,
  ⟨301, ["湿温","邪入心包","神昏","肢逆"], ["清宫汤去莲心麦冬加银花赤小豆皮送至宝丹","同方送紫雪丹"]⟩,
  ⟨306, ["湿温","喉阻","咽痛"], ["银翘马勃散"]⟩,
  ⟨310, ["银翘马勃散","不痛","但阻甚"], ["加滑石桔梗苇根"]⟩,
  ⟨311, ["太阴湿温","气分痹郁","哕"], ["宣痹汤"]⟩,
  ⟨316, ["太阴湿温","喘促"], ["千金苇茎汤加杏仁滑石"]⟩,
  ⟨321, ["太阳中暍","身热疼痛","脉微弱","夏月伤冷水"], ["一物瓜蒂汤"]⟩,
  ⟨325, ["一物瓜蒂汤","不吐"], ["再服"]⟩,
  ⟨325, ["一物瓜蒂汤","吐"], ["停后服"]⟩,
  ⟨325, ["一物瓜蒂汤","虚"], ["加参芦"]⟩,
  ⟨326, ["寒湿伤阳","形寒脉缓","舌淡","不渴","经络拘束"], ["桂枝姜附汤"]⟩,
  ⟨326, ["寒湿伤阳","形寒脉缓","舌白滑","不渴","经络拘束"], ["桂枝姜附汤"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def label (aliasName : Bool) : String := if aliasName then "呃" else "哕"
def display (aliasName : Bool) (g : List String) := (label aliasName, answers paths[8] g)

theorem alias_stable (g : List String) :
    (display true g).1 ≠ (display false g).1 ∧
    (display true g).2 = (display false g).2 := ⟨show "呃" ≠ "哕" by decide,rfl⟩

theorem different_site :
    answers paths[8] paths[9].needs = [] ∧ answers paths[9] paths[8].needs = [] ∧
    answers paths[8] ["太阴湿温","哕"] = [] ∧
    answers paths[8] paths[8].needs = ["宣痹汤"] := by decide


def findings : List Finding := [
  { id := "WB01F.branches"
    question := "第四十六条的俗名会多生一条病证规则吗？"
    evidence := [
      ⟨"WB01F", 296, "四三、頭痛惡寒，身重疼痛，舌白不渴，脈弦細而濡，面色淡黃，胸悶不飢，午後身熱，狀若陰虛，病難速已，名曰濕溫。汗之則神昏耳聾，甚則目瞑不欲言，下之則洞泄，潤之則病深不解，長夏深秋冬日"⟩,
      ⟨"WB01F", 301, "四四、濕溫邪入心包，神昏肢逆，清宮湯去蓮心、麥冬，加銀花、赤小豆皮，煎送至寶丹，或紫雪丹亦可。"⟩,
      ⟨"WB01F", 302, "濕溫著於經絡，多身痛身熱之候，醫者誤以為傷寒而汗之，遂成是證。仲景謂濕家忌發汗，發汗則病痙。濕熱相搏，循經入絡，故以清宮湯清包中之熱邪，加銀花、赤豆以清濕中之熱，而又能直入手厥陰也"⟩,
      ⟨"WB01F", 306, "四五、濕溫喉阻咽痛，銀翹馬勃散主之。"⟩,
      ⟨"WB01F", 310, "上杵為散，服如銀翹散法。不痛但阻甚者，加滑石六錢，桔梗五錢，葦根五錢。"⟩,
      ⟨"WB01F", 311, "四六、太陰濕溫，氣分痹鬱而噦者（俗名為呃），宣痹湯主之。"⟩,
      ⟨"WB01F", 316, "四七、太陰濕溫喘促者，千金葦莖湯加杏仁、滑石主之。"⟩,
      ⟨"WB01F", 317, "《金匱》謂喘在上焦，其息促。太陰濕蒸為痰，喘息不寧，故以葦莖湯輕宣肺氣，加杏仁、滑石利竅而逐熱飲。若寒飲喘咳者，治屬飲家，不在此例。"⟩,
      ⟨"WB01F", 321, "四八、《金匱》謂太陽中暍，身熱疼痛而脈微弱，此以夏月傷冷水，水行皮中所致也，一物瓜蒂湯主之。"⟩,
      ⟨"WB01F", 325, "上搗碎，以逆流水八杯，煮取三杯，先服一杯，不吐再服，吐停後服。虛者加參蘆三錢。"⟩,
      ⟨"WB01F", 326, "四九、寒濕傷陽，形寒脈緩，舌淡，或白滑不渴，經絡拘束，桂枝姜附湯主之。"⟩,
      ⟨"WB01F", 327, "載寒濕，所以互證濕溫也。按寒濕傷表陽中經絡之證，《金匱》論之甚詳，茲不備錄。獨採葉案一條，以見濕寒、濕溫不可混也。形寒脈緩，舌白不渴，而經絡拘束，全系寒證，故以姜附溫中，白朮燥溫，"⟩]
    premises := [
      "仅在本条记录哕俗名呃，显示名与证据位分开。气分痹郁、喘促、心包神昏分别立条件。",
      "第四十九条把不渴读为舌淡、白滑两支共有。寒湿与湿温不相互替换。"]
    result := "任意输入下切换俗名只改显示，不增加判定。单有哕和太阴湿温仍缺气分痹郁，喘促也不补足该条件。第四十八条保留《金匮》转引身份。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``alias_stable, ``different_site]
    data := Json.obj [("paths", describeAll paths), ("original", .str "噦"), ("display", .str (label false)), ("local_alias", .str (label true))] }]

end MedicalHarness.Studies.WB01F
