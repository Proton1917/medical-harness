import MedicalHarness.Research
import MedicalHarness.Studies.JGCore

/-! 《金匮要略》雜療方第二十三。原字按底本定位。未编号的段落按篇内次序分开。
以下只记录古籍的陈述和层次，方文取识别性短句，不作为现代处置依据。 -/
namespace MedicalHarness.Studies.JG23
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore

def q2995 : Quote := ⟨"JG23", 2995, "退五臟虛熱，四時加減柴胡飲子方："⟩
def q2996 : Quote := ⟨"JG23", 2996, "冬三月加柴胡（八分）　白朮（八分）　陳皮（五分）　大腹檳榔（四枚，並皮子用）　生薑（五分）　桔梗（七分）　春三月加枳實　減白朮，共六味　夏三月加生薑（三分）　枳實（五分）　甘草（三分），共八味　秋三月加陳皮（三分），共六味"⟩
def q2997 : Quote := ⟨"JG23", 2997, "右各㕮咀，分為三貼，一貼以水三升，煮取二升，分溫三服；如人行四五里進一服，如四體壅，添甘草少許，每貼分作三小貼，每小貼以水一升，煮取七合，溫服，再合滓為一服。重煮，都成四服。（疑非仲景方。）"⟩
def q2998 : Quote := ⟨"JG23", 2998, "長服訶黎勒丸方：（疑非仲景方。）"⟩
def q2999 : Quote := ⟨"JG23", 2999, "訶黎勒（煨）"⟩
def q3000 : Quote := ⟨"JG23", 3000, "右三味"⟩
def q3001 : Quote := ⟨"JG23", 3001, "三物備急丸方：（見《千金》司空裴秀為散用亦可。"⟩
def q3002 : Quote := ⟨"JG23", 3002, "大黃"⟩
def q3003 : Quote := ⟨"JG23", 3003, "主心腹諸卒暴百病"⟩
def q3004 : Quote := ⟨"JG23", 3004, "治傷寒令愈不復，紫石寒食散方：（見《千金翼》。）"⟩
def q3005 : Quote := ⟨"JG23", 3005, "紫石英　白石英"⟩
def q3006 : Quote := ⟨"JG23", 3006, "右十三味"⟩
def q3007 : Quote := ⟨"JG23", 3007, "救卒死方："⟩
def q3008 : Quote := ⟨"JG23", 3008, "薤搗汁"⟩
def q3009 : Quote := ⟨"JG23", 3009, "又方："⟩
def q3010 : Quote := ⟨"JG23", 3010, "雄雞冠"⟩
def q3011 : Quote := ⟨"JG23", 3011, "豬脂"⟩
def q3012 : Quote := ⟨"JG23", 3012, "雞肝及血"⟩
def q3013 : Quote := ⟨"JG23", 3013, "大豆"⟩
def q3014 : Quote := ⟨"JG23", 3014, "救卒死而壯熱者方："⟩
def q3015 : Quote := ⟨"JG23", 3015, "礬石"⟩
def q3016 : Quote := ⟨"JG23", 3016, "救卒死而目閉者方："⟩
def q3017 : Quote := ⟨"JG23", 3017, "立效"⟩
def q3018 : Quote := ⟨"JG23", 3018, "救卒死而張口反折者方："⟩
def q3019 : Quote := ⟨"JG23", 3019, "有巴豆者"⟩
def q3020 : Quote := ⟨"JG23", 3020, "救卒死而四肢不收，失便者方："⟩
def q3021 : Quote := ⟨"JG23", 3021, "牛洞（稀糞也）"⟩
def q3022 : Quote := ⟨"JG23", 3022, "救小兒卒死而吐利，不知是何病方："⟩
def q3023 : Quote := ⟨"JG23", 3023, "無濕者"⟩
def q3024 : Quote := ⟨"JG23", 3024, "尸蹶，脈動而無氣，氣閉不通，故靜而死也，治方：（脈證見上卷。）"⟩
def q3025 : Quote := ⟨"JG23", 3025, "菖蒲屑"⟩
def q3026 : Quote := ⟨"JG23", 3026, "又方："⟩
def q3027 : Quote := ⟨"JG23", 3027, "立起"⟩
def q3028 : Quote := ⟨"JG23", 3028, "救卒死，客忤死，還魂湯主之方：（《千金方》云：主卒忤鬼擊飛尸"⟩
def q3029 : Quote := ⟨"JG23", 3029, "麻黃（三兩）　去節。（一方四兩）　杏仁（去皮尖，七十個）　甘草（一兩，炙）（《千金》用桂心二兩。）"⟩
def q3030 : Quote := ⟨"JG23", 3030, "通治諸感忤"⟩
def q3031 : Quote := ⟨"JG23", 3031, "又方："⟩
def q3032 : Quote := ⟨"JG23", 3032, "韭根"⟩
def q3033 : Quote := ⟨"JG23", 3033, "櫛浮者生，沉者死"⟩
def q3034 : Quote := ⟨"JG23", 3034, "救自縊死，旦至暮，雖已冷，必可治；暮至旦，小難也，恐此當言陰氣盛故也。然夏時夜短於晝，又熱，猶應可治。又云：心下若微溫者，一日以上，猶可治之方。"⟩
def q3035 : Quote := ⟨"JG23", 3035, "若已僵"⟩
def q3036 : Quote := ⟨"JG23", 3036, "不可使得冷，得冷便死"⟩
def q3037 : Quote := ⟨"JG23", 3037, "此謂道路窮，卒無湯"⟩
def q3038 : Quote := ⟨"JG23", 3038, "救溺死方："⟩
def q3039 : Quote := ⟨"JG23", 3039, "水出七孔，即活"⟩
def q3040 : Quote := ⟨"JG23", 3040, "右療自縊溺暍之法并出自張仲景為之，其意殊絕，殆非常情所及，本草所能關，實救人之大術矣，傷寒家數有暍病，非此遇熱之暍。（見《外臺》《肘後》目。）"⟩
def q3041 : Quote := ⟨"JG23", 3041, "治馬墜及一切筋骨損方：（見《肘後方》。）"⟩
def q3042 : Quote := ⟨"JG23", 3042, "緋帛"⟩
def q3043 : Quote := ⟨"JG23", 3043, "利及浴水赤，勿怪，即瘀血也"⟩

def branches : List Branch := [
  ⟨q2995, ["五脏虚热"], "四时加减柴胡饮子", "方题"⟩,
  ⟨q2996, ["柴胡饮子", "冬三月"], "列六名，柴胡、白术、陈皮、大腹槟榔、生姜、桔梗", "冬段"⟩,
  ⟨q2996, ["柴胡饮子", "春三月"], "加枳实、减白术，称六味", "春段"⟩,
  ⟨q2996, ["柴胡饮子", "夏三月"], "列生姜、枳实、甘草的加文，称八味", "夏段"⟩,
  ⟨q2996, ["柴胡饮子", "秋三月"], "列陈皮的加文，称六味", "秋段"⟩,
  ⟨q2997, ["柴胡饮子", "四体壅"], "另有增补句", "方后"⟩,
  ⟨q2997, ["柴胡饮子"], "归属存疑", "括注"⟩,
  ⟨q2998, ["长服诃黎勒丸"], "归属存疑", "方题与括注"⟩,
  ⟨q2999, ["长服诃黎勒丸"], "列三名", "名录"⟩,
  ⟨q3000, ["长服诃黎勒丸"], "三味之数，后文有递增语", "方后"⟩,
  ⟨q3001, ["三物备急丸"], "见千金，另有为散的记载", "方题与引述"⟩,
  ⟨q3002, ["三物备急丸"], "列三名，末一名有括注", "名录"⟩,
  ⟨q3003, ["心腹诸卒暴百病"], "三物备急丸所主", "所主"⟩,
  ⟨q3003, ["三物备急丸", "未差"], "另有后续分支", "条件"⟩,
  ⟨q3004, ["伤寒", "令愈不复"], "紫石寒食散，题下注千金翼", "方题与出典"⟩,
  ⟨q3005, ["紫石寒食散"], "名录含不同分数组与括注", "名录"⟩,
  ⟨q3006, ["紫石寒食散"], "称十三味", "方后"⟩,
  ⟨q3007, ["卒死"], "救卒死方", "方题"⟩,
  ⟨q3008, ["救卒死方"], "首段以薤起", "方文"⟩,
  ⟨q3009, ["救卒死方"], "另起又方", "又方题"⟩,
  ⟨q3010, ["救卒死方", "又方"], "第一段以雄鸡冠起", "又方段"⟩,
  ⟨q3011, ["救卒死方", "又方"], "第二段以猪脂起", "又方段"⟩,
  ⟨q3012, ["救卒死方", "又方"], "第三段以鸡肝及血起，另述立起", "又方段"⟩,
  ⟨q3013, ["救卒死方", "又方"], "第四段以大豆起", "又方段"⟩,
  ⟨q3014, ["卒死", "壮热"], "壮热专题", "方题"⟩,
  ⟨q3015, ["壮热专题"], "本段以矾石起", "方文"⟩,
  ⟨q3016, ["卒死", "目闭"], "目闭专题", "方题"⟩,
  ⟨q3017, ["目闭专题"], "原句以立效结尾", "方文"⟩,
  ⟨q3018, ["卒死", "张口反折"], "张口反折专题", "方题"⟩,
  ⟨q3019, ["张口反折专题"], "下附有巴豆者", "括注"⟩,
  ⟨q3020, ["卒死", "四肢不收", "失便"], "四肢不收失便专题", "方题"⟩,
  ⟨q3021, ["四肢不收失便专题"], "括注以稀粪释牛洞", "方文与括注"⟩,
  ⟨q3022, ["小儿", "卒死", "吐利", "不知是何病"], "小儿吐利专题", "方题"⟩,
  ⟨q3023, ["小儿吐利专题", "无湿者"], "另有替代分支", "方文"⟩,
  ⟨q3024, ["尸蹶", "脉动而无气"], "气闭不通，故静而死", "所述"⟩,
  ⟨q3024, ["尸蹶"], "脉证见上卷", "括注"⟩,
  ⟨q3025, ["尸蹶"], "首段以菖蒲屑起", "方文"⟩,
  ⟨q3026, ["尸蹶"], "另起又方", "又方题"⟩,
  ⟨q3027, ["尸蹶", "又方"], "段末述立起", "又方段"⟩,
  ⟨q3028, ["卒死"], "还魂汤", "方题"⟩,
  ⟨q3028, ["客忤死"], "还魂汤", "方题"⟩,
  ⟨q3028, ["还魂汤", "千金方"], "列卒忤鬼击飞尸等", "千金方引述"⟩,
  ⟨q3029, ["还魂汤"], "麻黄正文三两，一方四两", "名录与异方"⟩,
  ⟨q3029, ["还魂汤", "千金"], "另载桂心", "千金引述"⟩,
  ⟨q3030, ["还魂汤"], "称三味，另述通治诸感忤", "方后"⟩,
  ⟨q3031, ["还魂汤后"], "另起又方", "又方题"⟩,
  ⟨q3032, ["还魂汤后", "又方"], "另列三名，以韭根起", "又方名录"⟩,
  ⟨q3033, ["还魂汤后", "又方", "栉浮"], "原段称生", "又方叙述"⟩,
  ⟨q3033, ["还魂汤后", "又方", "栉沉"], "原段称死", "又方叙述"⟩,
  ⟨q3034, ["自缢段", "旦至暮", "虽已冷"], "文中称必可治", "时序"⟩,
  ⟨q3034, ["自缢段", "暮至旦"], "文中称小难", "时序"⟩,
  ⟨q3034, ["自缢段", "暮至旦", "夏时", "夜短于昼", "又热"], "文中称犹应可治", "转折"⟩,
  ⟨q3034, ["自缢段", "心下微温", "一日以上"], "又云犹可治", "又云"⟩,
  ⟨q3035, ["自缢段", "已僵"], "另有条件句，原末句言无不活", "叙述"⟩,
  ⟨q3036, ["中暍死"], "不可使得冷", "禁令"⟩,
  ⟨q3036, ["中暍死", "得冷"], "原述便死", "原述后果"⟩,
  ⟨q3037, ["中暍段", "道路穷", "卒无汤"], "有特定情境下的变例", "条件"⟩,
  ⟨q3037, ["中暍段", "有汤"], "另载限制，理由为恐冷", "条件"⟩,
  ⟨q3037, ["中暍段", "夏月", "物暖"], "复有亦可用之说", "转折"⟩,
  ⟨q3038, ["溺死"], "救溺死方", "方题"⟩,
  ⟨q3039, ["溺死", "水出七孔"], "原述即活", "方文"⟩,
  ⟨q3040, ["自缢溺暍三段"], "文中并归张仲景，附外台肘后目", "归属说"⟩,
  ⟨q3040, ["伤寒家暍病"], "文中明言非此遇热之暍", "辨名"⟩,
  ⟨q3041, ["马坠及一切筋骨损"], "题下注见肘后方", "方题与出典"⟩,
  ⟨q3042, ["筋骨损方"], "所列七名各附说明", "名录"⟩,
  ⟨q3043, ["筋骨损方"], "称七味，原文另释水赤为瘀血", "方后"⟩]

def evidence : List Quote := [q2995, q2996, q2997, q2998, q2999, q3000, q3001, q3002, q3003, q3004, q3005, q3006, q3007, q3008, q3009, q3010, q3011, q3012, q3013, q3014, q3015, q3016, q3017, q3018, q3019, q3020, q3021, q3022, q3023, q3024, q3025, q3026, q3027, q3028, q3029, q3030, q3031, q3032, q3033, q3034, q3035, q3036, q3037, q3038, q3039, q3040, q3041, q3042, q3043]

def casesToCompare : List Context := [
  ["救卒死方", "又方"],
  ["尸蹶", "又方"],
  ["还魂汤后", "又方"],
  ["自缢段", "暮至旦"],
  ["自缢段", "暮至旦", "夏时", "夜短于昼", "又热"],
  ["自缢段", "心下微温"],
  ["卒死", "目闭"],
  ["卒死", "四肢不收"],
  ["卒死", "四肢不收", "失便"]]

theorem compatible : ∀ b ∈ branches, Applies b b.needs := fun b _ => witness b
theorem perBranch : branches.all test = true := all_tests branches

set_option maxRecDepth 4000 in
theorem covered : (branches.map (·.source.line)).eraseDups =
    List.range' 2995 49 := by decide

def sourceLines (x : Context) := (select branches x).map (·.source.line)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
theorem scenarios : casesToCompare.map sourceLines =
  [[3008, 3009, 3010, 3011, 3012, 3013], [3024, 3025, 3026, 3027], [3031, 3032], [3034], [3034, 3034], [], [3007, 3016, 3028], [3007, 3028], [3007, 3020, 3028]] := by decide


def alternatives := branches.filter (·.layer == "又方题")
theorem separate : alternatives.map (·.source.line) = [3009, 3026, 3031] ∧
    alternatives.map (·.needs) = [["救卒死方"], ["尸蹶"], ["还魂汤后"]] := by decide

theorem lostByTitle : (alternatives.map (·.source.fragment)).eraseDups.length = 1 ∧
    alternatives.length = 3 := by decide

def winter := ["柴胡", "白术", "陈皮", "大腹槟榔", "生姜", "桔梗"]
def additions := ["生姜", "枳实", "甘草"]
def seasonRows := [winter, (winter.erase "白术" ++ ["枳实"]).eraseDups,
    (winter ++ additions).eraseDups, (winter ++ ["陈皮"]).eraseDups]

theorem seasonCounts : seasonRows.map List.length = [6, 6, 8, 6] := by decide
theorem extraNamesConflict : winter.length + additions.length ≠ 8 ∧
    winter.length + 1 ≠ 6 := by decide

structure Night (overnight summer short hot hard possible : Prop) : Prop where
  base : overnight → hard
  turn : overnight → summer → short → hot → possible

theorem nightWitness : Night True True True True True True :=
  ⟨id, fun _ _ _ _ => trivial⟩

theorem nightBoth {o s n h d p : Prop} (r : Night o s n h d p)
    (ho : o) (hs : s) (hn : n) (hh : h) : d ∧ p :=
  ⟨r.base ho, r.turn ho hs hn hh⟩

theorem noProhibition : ¬∀ o s n h d p, Night o s n h d p → d → ¬p :=
  fun f => f _ _ _ _ _ _ nightWitness trivial trivial



def details : Json := Json.obj [
  ("readings", report branches casesToCompare),
  ("selectedLines", Json.array (casesToCompare.map fun x => Json.array ((sourceLines x).map Json.lineNumber))),
  ("sourceCount", Json.num evidence.length), ("branchCount", Json.num branches.length)]

def readings : List String := [
  "四季分别以冬段的六个不同名称为比较基准。试读春减为删名，同名加文不新增名数。这里只考察名数相容性，不据此断定加减底方唯一。",
  "又方按各自题头行和紧接的段落定位。首处又方下的四段分列，保留其是否独立成方的疑问。",
  "疑非仲景方只记归属疑问。引书、又云与正文并列，不互相移植。操作性方文仅留短句定位与文本关系。",
  "每个分支的条件按同一对象、同一情境合取。缺项只使本分支失去支持。原文的预期、禁令、异说和方名各依所在段落理解，不据此判定现代疗效或安全性。"]

def findings : List Finding := [
  { id := "JG23.paragraphs"
    question := "无编号的又方能否按同一题字合并？"
    evidence := evidence
    premises := readings
    result := "三处又方分属救卒死、尸蹶和还魂汤后。首处下接四段，第二处下一段，第三处下接名录与方后。按题字去重会漏掉两处。"
    status := .refuted
    proofs := [``compatible, ``perBranch, ``covered, ``scenarios, ``exact_select, ``exact_support, ``withdraw, ``separate, ``lostByTitle]
    data := details },
  { id := "JG23.seasons"
    question := "四季按同一冬段试读，春、夏、秋的明载味数能否同时满足？"
    evidence := [q2995, q2996, q2997]
    premises := readings
    result := "不同名数依次为冬六、春六、夏八、秋六。若把夏段每个加文都当新药名就会得到九，秋段也会多出一名。"
    status := .proved
    proofs := [``compatible, ``scenarios, ``seasonCounts, ``extraNamesConflict]
    data := Json.array (seasonRows.map fun names => Json.strings names) },
  { id := "JG23.night"
    question := "暮至旦的小难能否直接读成必不可治？"
    evidence := [q3034, q3035]
    premises := readings
    result := "小难和夏夜短且热时的犹应可治在同一模型中可并存。又云的一日以上另有心下微温条件。"
    status := .refuted
    proofs := [``compatible, ``scenarios, ``nightWitness, ``nightBoth, ``noProhibition]
    data := Json.array (casesToCompare.map (traceJson branches)) }]

end MedicalHarness.Studies.JG23
