import MedicalHarness.Research
import MedicalHarness.Export.Exceptions

namespace MedicalHarness.Studies.WB01A
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Exceptions

/-- 第四条按语把“其先”与“既热之后”分开。 -/
def Transition (cold : Nat → Bool) (a b : Nat) : Prop :=
  a < b ∧ cold a = true ∧ cold b = false

theorem compatible : Faithful (extend .silent) ∧
    Transition (fun n => n == 0) 0 1 :=
  ⟨extension_faithful _, ⟨by decide, rfl, rfl⟩⟩

theorem no_collapse {c a b} (h : Transition c a b) : c a ≠ c b ∧ ¬Transition c b a := by
  obtain ⟨lt, yes, no⟩ := h
  exact ⟨by simp [yes, no], fun rev => Nat.lt_asymm lt rev.1⟩

def formula : Formula → List (String × String × Nat × String)
  | .guizhi => [("桂枝","桂枝",6,"钱"),("芍藥","炒芍药",3,"钱"),("炙甘草","炙甘草",2,"钱"),
      ("生薑","生姜",3,"片"),("大棗","大枣去核",2,"枚")]
  | .yinqiao => [("連翹","连翘",1,"两"),("銀花","银花",1,"两"),("苦桔梗","苦桔梗",6,"钱"),
      ("薄荷","薄荷",6,"钱"),("竹葉","竹叶",4,"钱"),("生甘草","生甘草",5,"钱"),
      ("芥穗","芥穗",4,"钱"),("淡豆豉","淡豆豉",5,"钱"),("牛蒡子","牛蒡子",6,"钱")]

def subtotal (f : Formula) (u : String) :=
  (((formula f).filter (fun p => p.2.2.2 == u)).map (·.2.2.1)).sum

theorem quantities :
    subtotal .guizhi "钱" = 11 ∧ subtotal .guizhi "片" = 3 ∧ subtotal .guizhi "枚" = 2 ∧
    subtotal .yinqiao "两" = 2 ∧ subtotal .yinqiao "钱" = 36 := by decide

/-- 日夜合计不含“病不解者，作再服”的条件追加。 -/
def portions (severe : Bool) := (if severe then 3 else 2 : Nat) + 1

theorem extra_portion (q : Nat) (pos : 0 < q) :
    portions false * q < portions true * q ∧
    portions true * q = portions false * q + q := by
  change 3 * q < 4 * q ∧ 4 * q = 3 * q + q
  omega

def recipe (f : Formula) := Json.rows ((formula f).map fun (w,d,n,u) =>
  Json.obj [("original", .str w), ("display", .str d), ("amount", .num n), ("unit", .str u)])

def schedules := Json.rows ([false,true].map fun s =>
  Json.obj [("severe", .flag s), ("portions", .num (portions s)), ("qian", .num (portions s * 6))])


def findings : List Finding := [
  { id := "WB01A.scope"
    question := "卷一第四条的两支如何受九类明文、渴及初起范围约束？"
    evidence := [
      ⟨"WB01A", 88, "一、溫病者：有風溫、有溫熱、有溫疫、有溫毒、有暑溫、有濕溫、有秋燥、有冬溫、有溫瘧。"⟩,
      ⟨"WB01A", 90, "秋燥者，秋金燥烈之氣也。"⟩,
      ⟨"WB01A", 92, "二、凡病溫者，始於上焦，在手太陰。"⟩,
      ⟨"WB01A", 95, "三、太陰之為病，脈不緩不緊而動數，或兩寸獨大，尺膚熱，頭痛，微惡風寒，身熱自汗，口渴，或不渴，而咳，午後熱甚者，名曰溫病。"⟩,
      ⟨"WB01A", 97, "四、太陰風溫、溫熱、溫疫、冬溫，初起惡風寒者，桂枝湯主之；但熱不惡寒而渴者，辛涼平劑銀翹散主之。溫毒、暑溫、濕溫、溫瘧，不在此例"⟩,
      ⟨"WB01A", 98, "其先亦惡風寒，迨既熱之後，乃不惡風寒耳"⟩]
    premises := [
      "沿用首题九类与第四条模型。第二条指起病部位，第三条可不渴，第四条银翘散支须渴。",
      "初起可只限前支或兼限两支。另将按语所述先恶风寒、热后不恶风寒置于同一病程两时点，保留转引身份。"]
    result := "明列纳入四类，排除四类，秋燥未提。非初起的但热不恶寒而渴例仅在前一种读法下触发银翘散支。按语两时点不可合并或逆置，其转引与宋本的关系另见 X12。"
    status := .proved
    proofs := [``compatible, ``all_nine, ``fourth_lists, ``branch_examples, ``excluded_cannot_trigger, ``autumn_models, ``thirst_changes_result, ``timing_changes_result, ``no_collapse]
    data := MedicalHarness.Export.Exceptions.data },
  { id := "WB01A.portions"
    question := "两方原量如何分单位求和，银翘散轻重两支日夜合计相差几服？"
    evidence := [
      ⟨"WB01A", 99, "桂枝湯方"⟩,
      ⟨"WB01A", 100, "桂枝（六錢）　芍藥（炒，三錢）　炙甘草（二錢）　生薑（三片）　大棗（去核，二枚）"⟩,
      ⟨"WB01A", 101, "煎法服法，必如傷寒論原文而後可，不然，不惟失桂枝湯之妙，反生他變，病必不除。"⟩,
      ⟨"WB01A", 102, "辛涼平劑銀翹散方"⟩,
      ⟨"WB01A", 103, "連翹（一兩）　銀花（一兩）　苦桔梗（六錢）　薄荷（六錢）　竹葉（四錢）　生甘草（五錢）　芥穗（四錢）　淡豆豉（五錢）　牛蒡子（六"⟩,
      ⟨"WB01A", 104, "上杵為散，每服六錢，鮮葦根湯煎，香氣大出，即取服，勿過煎。"⟩,
      ⟨"WB01A", 104, "病重者，約二時一服，日三服，夜一服；輕者三時一服，日二服；夜一服；病不解者，作再服。"⟩,
      ⟨"WB01A", 105, "病初起，且去入里之黃芩，勿犯中焦"⟩]
    premises := [
      "原方分钱、片、枚、两求和，银翘散每服六钱另计。病不解追加与兼证加减不计入基本日夜数。",
      "桂枝汤煎服法系指向他书的要求。银翘散勿过煎、初起去黄芩均限本段语境，方论所评各家不合并为禁令。"]
    result := "桂枝汤共十一钱、三片、二枚。银翘散原方二两另三十六钱，轻重日夜各三、四服，任意相同正服量下重者多一服，按本方相差六钱。未换算今量，兼证加减及方论诸家论证未逐项验证。"
    status := .proved
    proofs := [``quantities, ``extra_portion]
    data := Json.obj [("桂枝汤", recipe .guizhi), ("银翘散", recipe .yinqiao), ("日夜", schedules)] }]

end MedicalHarness.Studies.WB01A
