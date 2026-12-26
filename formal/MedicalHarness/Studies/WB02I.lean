import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB02I
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨778, ["湿聚热蒸","蕴于经络","寒战热炽","骨骱烦疼","舌色灰滞","面目萎黄"], ["湿痹、宣痹汤"]⟩,
  ⟨782, ["本条宣痹汤","痛甚"], ["加片子姜黄海桐皮"]⟩,
  ⟨783, ["湿郁经脉","身热身痛","汗多自利","胸腹白疹","内外合邪"], ["忌纯辛走表与纯苦清热、薏苡竹叶散"]⟩,
  ⟨788, ["风暑寒湿杂感","气不主宣","咳嗽头胀","不饥舌白","肢体若废"], ["杏仁薏苡汤"]⟩,
  ⟨793, ["暑湿痹"], ["加减木防己汤"]⟩,
  ⟨798, ["湿热不解","久酿"], ["成疸"]⟩,
  ⟨800, ["夏秋疸病","湿热气蒸","外干时令","内蕴水谷"], ["宣通气分"]⟩,
  ⟨800, ["黄疸","失治"], ["变肿胀"]⟩,
  ⟨800, ["由黄疸而肿胀"], ["二金汤"]⟩,
  ⟨805, ["黄疸","小便短"], ["茵陈五苓散"]⟩,
  ⟨811, ["黄疸","脉沉","中痞恶心","便结溺赤"], ["三焦里证、杏仁石膏汤"]⟩,
  ⟨816, ["素积劳倦","再感湿温","误用发表","身面俱黄","不饥溺赤"], ["连翘赤豆饮煎送保和丸"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def course (labor illness error jaundice : Nat) :=
  labor < illness ∧ illness < error ∧ error < jaundice

theorem order {a b c d : Nat} (h : course a b c d) :
    a < d ∧ ¬ course b a c d :=
  ⟨Nat.lt_trans h.1 (Nat.lt_trans h.2.1 h.2.2), fun k => Nat.lt_asymm h.1 k.1⟩

theorem prior_required : course 1 2 3 4 ∧
    answers paths[11] ["再感湿温","误用发表","身面俱黄","不饥溺赤"] = [] ∧
    answers paths[11] paths[11].needs ≠ [] :=
  ⟨⟨by decide,by decide,by decide⟩,by decide,by decide⟩


def findings : List Finding := [
  { id := "WB02I.branches"
    question := "第七十三条由他病变黄的经历可以省略或交换吗？"
    evidence := [
      ⟨"WB02I", 778, "六五、濕聚熱蒸，蘊於經絡，寒戰熱熾，骨骱煩疼，舌色灰滯，面目萎黃，病名濕痹，宣痹湯主之。"⟩,
      ⟨"WB02I", 782, "水八杯，煮取三杯，分溫三服。痛甚加片子薑黃二錢，海桐皮三錢。"⟩,
      ⟨"WB02I", 783, "六六、濕鬱經脈，身熱身痛，汗多自利，胸腹白疹，內外合邪，純辛走表，純苦清熱，皆在所忌，辛涼淡法，薏苡竹葉散主之。"⟩,
      ⟨"WB02I", 788, "六七、風暑寒濕，雜感混淆，氣不主宣，咳嗽頭脹，不飢舌白，肢體若廢，杏仁薏苡湯主之。"⟩,
      ⟨"WB02I", 793, "六八、暑濕痹者，加減木防己湯主之"⟩,
      ⟨"WB02I", 798, "六九、濕熱不解，久釀成疸，古有成法，不及備載，聊列數則，以備規矩（下瘧、痢等證仿此）。"⟩,
      ⟨"WB02I", 799, "本論之作，原補前人之未備，已有成法可循者，安能盡錄。因橫列四時雜感，不能不列濕溫，連類而及，又不能不列黃疸、瘧、痢，不過略標法則而已。按濕溫門中，其證最多，其方最夥；蓋土居中位，穢"⟩,
      ⟨"WB02I", 800, "七十、夏秋疸病，濕熱氣蒸，外干時令，內蘊水穀，必以宣通氣分為要。失治則為腫脹。由黃疸而腫脹者，苦辛淡法，二金湯主之。"⟩,
      ⟨"WB02I", 805, "七一、諸黃疸小便短者，茵陳五苓散主之。"⟩,
      ⟨"WB02I", 806, "沈氏目南云：此黃疸氣分實證，通治之方也。胃為水穀之海，營衛之源，風入胃家氣分，風濕相蒸，是為陽黃；濕熱流於膀胱，氣鬱不化，則小便不利，當用五苓散宣通表裡之邪，茵陳開鬱而清濕熱。"⟩,
      ⟨"WB02I", 810, "《金匱》方不及備載，當於本書研究，獨採此方者，以其為實證通治之方，備外風內濕一則也。"⟩,
      ⟨"WB02I", 811, "七二、黃疸脈沉，中痞噁心，便結溺赤，病屬三焦里證，杏仁石膏湯主之。"⟩,
      ⟨"WB02I", 816, "七三、素積勞倦，再感濕溫，誤用發表，身面俱黃，不飢溺赤，連翹赤豆飲煎送保和丸。"⟩,
      ⟨"WB02I", 817, "前第七十條，由黃而變他病，此則由他病而變黃，亦遙相對待。證系兩感，故方用連翹赤豆飲以解其外，保和丸以和其中，俾濕溫、勞倦、治逆，一齊解散矣。保和丸苦溫而運脾陽，行在裡之濕；陳皮、連"⟩,
      ⟨"WB02I", 820, "煎送保和丸三錢。"⟩]
    premises := [
      "将素积、再感、误用、身面俱黄按叙述顺序放在四个严格递增时点，不指定间隔。",
      "第六十九条只取湿热不解久酿成疸，“不及備載”表示吴氏只举数则，未列方法不作本文证据。第七十条从黄转肿另列。"]
    result := "既往劳倦在变黄之前且不能与再感湿温互换。撤去劳倦史即使其余四项齐备仍缺本条依据。未详载的方法没有补入。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``prior_required, ``order]
    data := describeAll paths }]

end MedicalHarness.Studies.WB02I
