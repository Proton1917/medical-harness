import MedicalHarness.Research
import MedicalHarness.Studies.LS01
import MedicalHarness.Studies.LS60

namespace MedicalHarness.Studies.LS78
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies

def analogies := ["天","地","人","時","音","律","星","風","野"]
def measures := [("鑱鍼",16),("員鍼",16),("鍉鍼",35),("鋒鍼",16),("鈹鍼",40),
   ("員利鍼",16),("毫鍼",16),("長鍼",70),("大鍼",40)]

def differences := (LS01.needles.zip measures).filter (fun ((_,_,x),(_,y)) => x != y)

theorem nine : analogies.length = 9 ∧ measures.length = 9 ∧
    LS01.needles.map Prod.fst = measures.map Prod.fst ∧
    (measures.filter (·.2 == 16)).length = 5 ∧
    differences = [(("毫鍼","毫针",36),("毫鍼",16))] := by decide

theorem single_length {f : String → Nat}
    (a : f "毫鍼" = 36) (b : f "毫鍼" = 16) : False := by omega

def goes := [("酸","筋"),("辛","氣"),("苦","血"),("鹹","骨"),("甘","肉")]
def enters := [("酸","肝"),("辛","肺"),("苦","心"),("甘","脾"),("鹹","腎"),("淡","胃")]

theorem taste : enters.length = 6 ∧ goes.length = 5 ∧
    (goes.filter fun (a,b) => !LS60.flavors.any fun (t,d,_) => t == a && d == b) =
      [("苦","血"),("鹹","骨")] := by decide

def Triple (year moon season : Prop) := year ∧ moon ∧ season
theorem lunar : Triple True True True ∧ ¬Triple True False True ∧
    ¬Triple False True True ∧ ¬Triple True True False := by simp [Triple]

def Sleep (large slow acute sleepy : Prop) := (large ∧ slow → sleepy) ∧ (acute → sleepy)
theorem different_sleep :
    Sleep True True False True ∧ Sleep False False True True := by simp [Sleep]

def findings : List Finding := [
  { id := "LS78.needle"
    question := "九针取象相同序位可否统一两篇的针长？"
    evidence := [⟨"LS78", 2843, "黃帝曰：余聞九鍼於夫子，眾多博大矣，余猶不能寤，敢問九鍼焉生，何因而有名。歧伯曰：九鍼者，天地之大數也，始於一而終於九，故曰：一以法天，二以法地，三以法人，四以法時，五以法音，六以法律，七以法星，八以法風，九以法野。黃帝曰：以鍼應九之數，奈何。歧伯曰：夫聖人之起，天地之數也，一而九之，故以立九野，九而九之，九九八十一，以起黃鐘數焉，以鍼應數也。"⟩,
      ⟨"LS78", 2845, "黃帝曰：鍼之長短有數乎。歧伯曰：一曰鑱鍼者，取法於巾鍼，去末寸半，卒銳之，長一寸六分，主熱在頭身也。二曰員鍼，取法於絮鍼，筩其身而卵其鋒，長一寸六分，主治分肉間氣。三曰鍉鍼，取法於黍粟之銳，長三寸半，主按脈取氣，令邪出。四曰鋒鍼，取法於絮鍼，筩其身鋒其末，長一寸六分，主癰熱出血。五曰鈹鍼，取法於劍鋒，廣二分半，長四寸，主大癰膿，兩熱爭者也。六曰員利鍼，取法於氂鍼微大其末，反小其身，令可深內也，長一寸六分，主取癰痹者也。七曰毫鍼，取法於毫毛，長一寸六分，主寒熱痛痹在絡者也。八曰長鍼，取法於綦鍼，長七寸，主取深邪遠痹者也。九曰大鍼，取法於鋒鍼，其鋒微員，長四寸，主取大氣不出關節者也，鍼形畢矣。此九鍼大小長短法也。"⟩,
      ⟨"LS01", 2146, "九鍼之名，各不同形。一曰鑱鍼，長一寸六分。二曰員鍼，長一寸六分。三曰鍉鍼，長三寸半。四曰鋒鍼，長一寸六分。五曰鈹鍼，長四寸，廣二分半。六曰員利鍼，長一寸六分。七曰毫鍼，長三寸六分。八曰長鍼，長七寸。九曰大鍼，長四寸。"⟩]
    premises := ["一寸十分，按名及序位核对。九野、九九八十一分别记为取象与数理，不计为针种。"]
    result := "九个名称顺序相合，本篇五种长十六分。仅毫针有别，首篇三十六分，本篇十六分。强求两处同长才冲突。"
    status := .refuted
    proofs := [``nine, ``single_length]
    data := Json.rows ((analogies.zip measures).map fun (a,n,d) =>
      .obj [("analogy",.str a),("raw",.str n),("fen",.num d)]) },
  { id := "LS78.taste"
    question := "五味标题下实际几项，五走和五味论完全相合吗？"
    evidence := [⟨"LS78", 2848, "五味，酸入肝，辛入肺，苦入心，甘入脾，鹹入腎，淡入胃，是謂五味。"⟩,
      ⟨"LS78", 2848, "五走，酸走筋，辛走氣，苦走血，鹹走骨，甘走肉，是謂五走也。"⟩,
      ⟨"LS60", 2701, "黃帝問於少俞曰：五味入於口也，各有所走，各有所病。酸走筋，多食之，令人癃。鹹走血，多食之，令人渴。辛走氣，多食之，令人洞心。苦走骨，多食之，令人變嘔。甘走肉，多食之，令人悗心。余知其然也，不知其何由，願聞其故。"⟩]
    premises := ["先按列举项计，不因五味标题删去淡。五走按味与去向核对，不引入多食之病。"]
    result := "五味列六项，五走列五项。苦、咸在两篇中所走的血与骨正好对换，不合并作一份无语境表。"
    status := .refuted
    proofs := [``taste]
    data := Json.obj [("enters",.rows (enters.map fun (a,b) => .strings [a,b])),
        ("goes",.rows (goes.map fun (a,b) => .strings [a,b]))] },
  { id := "LS78.season"
    question := "月空一项足以代替三虚吗？"
    evidence := [⟨"LS78", 2854, "乘年之衰，逢月之空，失時之和，因為賊風所傷，是謂三虛"⟩,
      ⟨"LS78", 2855, "其以夜半至也，萬民皆臥而弗犯也，故其歲民少病。其以晝至者，萬民懈惰而皆中於虛風，故萬民多病。"⟩]
    premises := ["只比较年衰、月空、失时之和三项背景。遇风受伤另记。岁候的群体多病、少病不转为单人判断。"]
    result := "三项齐有可满足读法。逐项撤去任一项均不满足，单有月空不能代替。"
    status := .refuted
    proofs := [``lunar]
    data := Json.strings ["年衰","月空","失时之和"] },
  { id := "LS78.sleep"
    question := "同见多卧能推断肠胃大吗？"
    evidence := [⟨"LS78", 2864, "黃帝曰：人之多臥者，何氣使然。歧伯曰：此人腸胃大而皮膚濕而分肉不解焉。腸胃大則衛氣留久，皮膚濕則分肉不解，其行遲。夫衛氣者，晝日常行於陽，夜行於陰，故陽氣盡則臥，陰氣盡則寤。故腸胃大，則衛氣行留久，皮膚濕，分肉不解，則行遲，留於陰也久，其氣不清，則欲瞑，故多臥矣。其腸胃小，皮膚滑以緩，分肉解利，衛氣之留於陽也久，故少瞑焉。黃帝曰：其非常經也，卒然多臥者。何氣使然。歧伯曰：邪氣留於上焦，上焦閉而不通，已食若飲湯，衛氣留久於陰而不行，故卒然多臥焉。"⟩]
    premises := ["常态取肠胃大并皮湿、分肉不解等迟留条件。卒然多卧取邪留上焦、闭而不通等整组条件。"]
    result := "常态与卒然两例均可多卧，后者可不具肠胃大。"
    status := .refuted
    proofs := [``different_sleep]
    data := Json.strings ["常态","卒然"] }]

end MedicalHarness.Studies.LS78
