import MedicalHarness.Studies.JGReason

namespace MedicalHarness.Studies.JG13
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore MedicalHarness.Studies.JGReason

def q2312 : Quote := ⟨"JG13", 2312, "〔13.1〕厥陰之為病，消渴，氣上衝心，心中疼熱，飢而不欲食，食即吐，下之不肯止。"⟩
def q2314 : Quote := ⟨"JG13", 2314, "〔13.2〕寸口脈浮而遲，浮即為虛，遲即為勞；虛則衛氣不足，勞則營氣竭。"⟩
def q2315 : Quote := ⟨"JG13", 2315, "趺陽脈浮而數，浮即為氣，數即消穀而大堅（一作緊），氣盛則溲數，溲數即堅，堅數相搏，即為消渴。"⟩
def q2317 : Quote := ⟨"JG13", 2317, "〔13.3〕男子消渴，小便反多，以飲一斗，小便一斗，腎氣丸主之。（方見腳氣中。）"⟩
def q2319 : Quote := ⟨"JG13", 2319, "〔13.4〕脈浮，小便不利，微熱消渴者，宜利小便發汗，五苓散主之。（方見上。）"⟩
def q2321 : Quote := ⟨"JG13", 2321, "〔13.5〕渴欲飲水，水入則吐者，名曰水逆，五苓散主之。（方見上。）"⟩
def q2323 : Quote := ⟨"JG13", 2323, "〔13.6〕渴欲飲水不止者，文蛤散主之。"⟩
def q2328 : Quote := ⟨"JG13", 2328, "〔13.7〕淋之為病，小便如粟狀，小腹弦急，痛引臍中。"⟩
def q2330 : Quote := ⟨"JG13", 2330, "〔13.8〕趺陽脈數，胃中有熱，即消穀引食，大便必堅，小便即數。"⟩
def q2332 : Quote := ⟨"JG13", 2332, "〔13.9〕淋家不可發汗，發汗則必便血。"⟩
def q2334 : Quote := ⟨"JG13", 2334, "〔13.10〕小便不利者，有水氣，其人若渴，栝蔞瞿麥丸主之。"⟩
def q2339 : Quote := ⟨"JG13", 2339, "〔13.11〕小便不利，蒲灰散主之；滑石白魚散、茯苓戎鹽湯并主之。"⟩
def q2350 : Quote := ⟨"JG13", 2350, "〔13.12〕渴欲飲水，口乾舌燥者，白虎加人參湯主之。（方見中暍中。）"⟩
def q2352 : Quote := ⟨"JG13", 2352, "〔13.13〕脈浮發熱，渴欲飲水，小便不利者，猪苓湯主之。"⟩

def branches : List Branch := [
  ⟨q2312, ["厥阴病"], "消渴、气上冲心、心中疼热、饥而不欲食", "正文"⟩,
  ⟨q2312, ["厥阴病","食"], "吐", "正文"⟩,
  ⟨q2312, ["厥阴病","下"], "不肯止", "正文"⟩,
  ⟨q2314, ["寸口脉浮"], "虚", "正文"⟩,
  ⟨q2314, ["寸口脉迟"], "劳", "正文"⟩,
  ⟨q2314, ["虚"], "卫气不足", "正文"⟩,
  ⟨q2314, ["劳"], "营气竭", "正文"⟩,
  ⟨q2315, ["趺阳脉浮"], "气", "正文"⟩,
  ⟨q2315, ["趺阳脉数"], "消谷而大坚", "正文"⟩,
  ⟨q2315, ["趺阳脉数"], "消谷而大紧", "异文"⟩,
  ⟨q2315, ["气盛"], "溲数", "正文"⟩,
  ⟨q2315, ["溲数"], "坚", "正文"⟩,
  ⟨q2315, ["坚数相搏"], "消渴", "正文"⟩,
  ⟨q2317, ["男子","消渴","小便反多","饮一斗","小便一斗"], "肾气丸", "正文"⟩,
  ⟨q2319, ["脉浮","小便不利","微热消渴"], "宜利小便发汗，五苓散", "正文"⟩,
  ⟨q2321, ["渴欲饮水","水入则吐"], "水逆，五苓散", "正文"⟩,
  ⟨q2323, ["渴欲饮水不止"], "文蛤散", "正文"⟩,
  ⟨q2328, ["淋病"], "小便如粟状、小腹弦急、痛引脐中", "正文"⟩,
  ⟨q2330, ["趺阳脉数","胃中有热"], "消谷引食、大便坚、小便数", "正文"⟩,
  ⟨q2332, ["淋家"], "不可发汗", "正文"⟩,
  ⟨q2332, ["淋家","已发汗"], "便血", "正文"⟩,
  ⟨q2334, ["小便不利"], "有水气", "正文"⟩,
  ⟨q2334, ["小便不利","渴"], "栝蒌瞿麦丸", "正文"⟩,
  ⟨q2339, ["小便不利"], "蒲灰散", "正文"⟩,
  ⟨q2339, ["小便不利"], "滑石白鱼散", "正文"⟩,
  ⟨q2339, ["小便不利"], "茯苓戎盐汤", "正文"⟩,
  ⟨q2350, ["渴欲饮水","口干舌燥"], "白虎加人参汤", "正文"⟩,
  ⟨q2352, ["脉浮","发热","渴欲饮水","小便不利"], "猪苓汤", "正文"⟩]

def trials : List Context := [
  ["淋病"],
  ["淋家"],
  ["淋家","已发汗"],
  ["小便不利"],
  ["脉浮","小便不利","微热消渴"],
  ["渴欲饮水","水入则吐"],
  ["渴欲饮水","口干舌燥"],
  ["小便不利","脉浮","发热","渴欲饮水"]]

theorem compatible (x : Context) : MedicalHarness.Evidence.Valid (rules branches) x (· ∈ outcomes branches x) := by
  unfold outcomes
  rw [← bridge]
  exact MedicalHarness.Evidence.witness _ _

theorem verified : branches.all test = true := all_tests branches

theorem comparisons : trials.map (outcomes branches) =
    [["小便如粟状、小腹弦急、痛引脐中"],["不可发汗"],["不可发汗","便血"],["有水气","蒲灰散","滑石白鱼散","茯苓戎盐汤"],["宜利小便发汗，五苓散","有水气","蒲灰散","滑石白鱼散","茯苓戎盐汤"],["水逆，五苓散"],["白虎加人参汤"],["有水气","蒲灰散","滑石白鱼散","茯苓戎盐汤","猪苓汤"]] := by decide

def rule9 (eligible forbidden done bleeding : Prop) := Ban eligible forbidden done bleeding
theorem models9 : rule9 True True True True ∧ rule9 True True False False := both_histories
theorem rule9After {e f d b : Prop} (r : rule9 e f d b) (h : e) (a : d) : f ∧ b :=
  breach r h a
theorem noAutomaticLink : ¬Supports branches ["淋病"] "不可发汗" := by
  rw [← exact_support]; decide

def findings : List Finding := [
  { id := "JG13.branches"
    question := "小便不利和淋家是否能在同一范围无条件互换？"
    evidence := [q2312, q2314, q2315, q2317, q2319, q2321, q2323, q2328, q2330, q2332, q2334, q2339, q2350, q2352]
    premises := ["逐条核对摘录中的条件，缺项表示没有该项依据。下列结论仅在本表给定读法中解释。","第 7 条是淋病的描述，第 9 条主语为淋家。明列的不可与宜均单独记录，方名同现不自动接传前提。"]
    result := "小便不利可支持多条原文判断。第 4、5 条有不同条件。未加对应时，淋病不能单凭词形触发淋家规则，禁令本身也不支持便血。"
    status := .proved
    proofs := [``verified, ``compatible, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``JGReason.exact, ``models9, ``rule9After, ``noAutomaticLink]
    data := report branches trials }
  , { id := "JG13.prohibition"
      question := "明文禁汗能裁定是否已发汗及实际后果吗？"
      evidence := [q2328, q2332]
      premises := ["第 7 条是淋病的描述，第 9 条主语为淋家。明列的不可与宜均单独记录，方名同现不自动接传前提。","禁令不等同于事件被执行或一定未执行。"]
      result := "同一淋家禁汗判断可以与两种不同的实际经过相容。加上确已发汗的前提后才能按本条推出便血。"
      status := .insufficient
      proofs := [``compatible, ``models9, ``rule9After]
      data := Json.array (trials.map (traceJson branches)) }]

end MedicalHarness.Studies.JG13
