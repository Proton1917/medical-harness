import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ57
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def diarrhea : Table := [
  (["胃泄"], ["饮食不化","色黄"]),
  (["脾泄"], ["腹胀满","泄注","食即呕吐逆"]),
  (["大肠泄"], ["食已窘迫","大便色白","肠鸣切痛"]),
  (["小肠泄"], ["溲而便脓血","少腹痛"]),
  (["大瘕泄"], ["里急后重","数至圊而不能便","茎中痛"])]

theorem diarrhea_cases :
    applyTable diarrhea ["大瘕泄"] = ["里急后重","数至圊而不能便","茎中痛"] ∧
    applyTable diarrhea ["后重"] = [] := by decide

def pulses : Table := [
  (["中风"], ["阳浮滑","阴濡弱"]),
  (["伤寒分称"], ["阴阳俱盛紧涩"]),
  (["湿温"], ["阳弱","阴小急"]),
  (["湿温","正文"], ["阳濡"]),
  (["湿温","异读"], ["阳浮"]),
  (["热病"], ["阴阳俱浮"]),
  (["温病","据底本断句"], ["浮之滑","沉之散涩"]),
  (["行在诸经"], ["随经所在而取"])]

theorem pulses_cases :
    applyTable pulses ["伤寒总称"] = [] ∧
    applyTable pulses ["伤寒分称"] = ["阴阳俱盛紧涩"] ∧
    applyTable pulses ["湿温","正文"] = ["阳弱","阴小急","阳濡"] ∧
    applyTable pulses ["湿温","异读"] = ["阳弱","阴小急","阳浮"] ∧
    applyTable pulses ["温病","据底本断句"] = ["浮之滑","沉之散涩"] ∧
    applyTable pulses ["温病","搁置错简"] = [] := by decide

def course : Table := [
  (["阳虚阴盛","汗出"], ["愈"]),
  (["阳虚阴盛","下之"], ["死"]),
  (["阳盛阴虚","汗出"], ["死"]),
  (["阳盛阴虚","下之"], ["愈"]),
  (["皮寒热"], ["皮不可近席","毛发焦","鼻槁","不得汗"]),
  (["肌寒热"], ["皮肤痛","唇舌槁","无汗"]),
  (["骨寒热"], ["病无所安","汗注不休","齿本槁痛"])]

theorem course_cases :
    applyTable course ["阳虚阴盛","汗出"] = ["愈"] ∧
    applyTable course ["阳虚阴盛","下之"] = ["死"] ∧
    applyTable course ["阳盛阴虚","汗出"] = ["死"] ∧
    applyTable course ["阳盛阴虚","下之"] = ["愈"] ∧
    applyTable course ["汗出"] = [] := by decide

def onset : Table := [
  (["狂疾","始发"], ["少卧不饥","自高贤","自辨智","自倨贵","妄笑","好歌乐","妄行不休"]),
  (["癫疾","始发"], ["意不乐","直视僵仆","三部阴阳俱盛"])]

theorem onset_cases :
    applyTable onset ["癫疾","始发"] = ["意不乐","直视僵仆","三部阴阳俱盛"] ∧
    applyTable onset ["癫疾"] = [] := by decide

def pain : Table := [
  (["手三阳受风寒","伏留不去"], ["厥头痛"]),
  (["手三阳受风寒","入连在脑"], ["真头痛"]),
  (["五脏气相干"], ["厥心痛"]),
  (["痛甚","但在心","手足青"], ["真心痛"]),
  (["真心痛","旦发"], ["夕死"]),
  (["真心痛","夕发"], ["旦死"])]

theorem pain_cases :
    applyTable pain ["痛甚","但在心"] = [] ∧
    applyTable pain ["痛甚","但在心","手足青"] = ["真心痛"] ∧
    applyTable pain ["真心痛","旦发"] = ["夕死"] ∧
    applyTable pain ["真头痛","旦发"] = [] := by decide

def methods : Table := [
  (["望而知"], ["神","五色"]),
  (["闻而知"], ["圣","五音"]),
  (["问而知"], ["工","所欲五味","病起所在"]),
  (["切脉而知"], ["巧","寸口虚实","脏腑"]),
  (["以外知"], ["圣"]),
  (["以内知"], ["神"])]

theorem methods_cases :
    applyTable methods ["闻而知"] = ["圣","五音"] ∧
    applyTable methods ["以外知"] = ["圣"] ∧
    applyTable methods ["圣"] = [] := by decide


def kinds := ["中风","伤寒","湿温","热病","温病"]
theorem five : kinds.length = 5 ∧ kinds.Nodup ∧ diarrhea.length = 5 ∧
    (diarrhea.map Prod.fst).Nodup := by decide

/-- 为各类给出有实例的解释。编号只标识模型对象。 -/
def Populated (p : String → Nat → Prop) := ∀ k ∈ kinds, ∃ i, p k i
def overlap (p : String → Nat → Prop) := ∃ i, p "湿温" i ∧ p "温病" i

theorem open_overlap : ∃ p q, Populated p ∧ Populated q ∧ overlap p ∧ ¬overlap q := by
  refine ⟨fun _ _ => True, fun k i => i = if k = "湿温" then 1 else 2,
    fun _ _ => ⟨1,trivial⟩, fun _ _ => ⟨_,rfl⟩, ⟨1,trivial,trivial⟩, ?_⟩
  rintro ⟨i,h,g⟩
  simp at h g
  omega

def findings : List Finding := [
  { id := "NJ57.diarrhea"
    question := "五十七难后重是否在五泄外另计？"
    evidence := [⟨"NJ57", 330, "五十七難曰：泄凡有幾？皆有名不？"⟩,
      ⟨"NJ57", 331, "然，泄凡有五，其名不同。有胃泄，有脾泄，有大腸泄，有小腸泄，有大瘕泄，名曰後重。胃泄者，飲食不化，色黃。脾泄者，腹脹滿，泄注，食即嘔吐逆。大腸泄者，食已窘迫，大便色白，腸鳴切痛。小腸泄者，溲而便膿血，少腹痛。大瘕泄者，裏急後重，數至圊而不能便，莖中痛。此五泄之要法也。"⟩]
    premises := ["名曰后重就近承大瘕泄，里急后重仍按本句病候记录。"]
    result := "五个名称各异。后重没有另增第六项。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``diarrhea_cases, ``five]
    data := tableData diarrhea [["大瘕泄"],["后重"]] },
  { id := "NJ57.pulses"
    question := "五十八难伤寒总称和分称如何区分，湿温两读差在哪里？"
    evidence := [⟨"NJ57", 334, "五十八難曰：傷寒有幾？其脈有變不？"⟩,
      ⟨"NJ57", 335, "然，傷寒有五，有中風，有傷寒，有濕溫，有熱病，有溫病，其所苦各不同。"⟩,
      ⟨"NJ57", 336, "中風之脈，陽浮而滑，陰濡而弱。濕溫之脈，陽濡（或作「浮」。）而弱，陰小而急。傷寒之脈，陰陽俱盛而緊濇。熱病之脈，陰陽俱浮。浮之而滑，沉之而（或無「而」字。）散濇，溫病之脈。（「浮之而滑，沉之而散濇」疑錯簡，應為溫病之脈。故在「陰陽俱浮」及「溫病之脈」下各加句號。）行在諸經，不知何經之動也，各隨其經所在而取之。"⟩]
    premises := ["以五项所列伤寒为分称，类首为总称。湿温阳濡或浮分读，阴小急不变。","浮之而滑、沉之而散涩先据底本断句归温病。搁置疑错简时不为温病补脉。"]
    result := "总称不取分称的阴阳俱盛紧涩。湿温只换阳部一字，保留弱、阴小急。五类名称各异。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``pulses_cases, ``five]
    data := Json.obj [("判断",tableData pulses [["伤寒总称"],["伤寒分称"],["湿温","正文"],["湿温","异读"],["温病","据底本断句"],["温病","搁置错简"]]),("伤寒总称所列",.strings kinds)] },
  { id := "NJ57.course"
    question := "五十八难汗出、下之与寒热之候如何分别判断？"
    evidence := [⟨"NJ57", 337, "傷寒有汗出而愈，下之而死者；有汗出而死，下之而癒者，何也？"⟩,
      ⟨"NJ57", 338, "然，陽虛陰盛，汗出而愈，下之即死；陽盛陰虛，汗出而死，下之而愈。"⟩,
      ⟨"NJ57", 339, "寒熱之病，候之如何也？"⟩,
      ⟨"NJ57", 340, "然，皮寒熱者，皮不可近席，毛髮焦，鼻槁（或作「槁」，下同。），不得汗。肌寒熱者，皮膚痛，唇舌槁，無汗。骨寒熱者，病無所安，汗注不休，齒本槁痛。"⟩]
    premises := ["依答辞交叉比较阴阳盛虚和汗下。另问皮、肌、骨寒热，汗注不休与汗出后果不合并。"]
    result := "保持汗出而换阴阳盛虚，所述愈死互换。皮、肌、骨各有独立候组。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``course_cases]
    data := tableData course [["阳虚阴盛","汗出"],["阳虚阴盛","下之"],["阳盛阴虚","汗出"],["阳盛阴虚","下之"],["汗出"]] },
  { id := "NJ57.onset"
    question := "五十九难狂癫分别在哪一阶段取候？"
    evidence := [⟨"NJ57", 343, "五十九難曰：狂癲之病，何以別之？"⟩,
      ⟨"NJ57", 344, "然，狂疾之始發，少臥而不饑（或作「飢」，宜作「飢」。），自高賢也，自辨智也，自倨貴也，妄笑，好歌樂，妄行不休是也。癲疾始發，意不樂，直視僵仆（或作「僵仆直視」。），其脈三部陰陽俱盛是也。"⟩]
    premises := ["只比较始发。“饑”“飢”及直视僵仆的词序异文按不改变所列组合试读。"]
    result := "狂疾始发见少卧不饥等，癫疾始发列意不乐等。撤去始发条件，不能用这张表判定全病程。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``onset_cases]
    data := tableData onset [["癫疾","始发"],["癫疾"]] },
  { id := "NJ57.pain"
    question := "六十难四种头心痛的条件及旦夕所指是什么？"
    evidence := [⟨"NJ57", 347, "六十難曰：頭心之病，有厥痛，有真痛，何謂也？"⟩,
      ⟨"NJ57", 348, "然，手三陽之脈，受風寒，伏留而不去者，則名厥頭痛；入連在腦者，名真頭痛。其五藏氣相干，名厥心痛；其痛甚，但在心，手足青者，即名真心痛。其真心痛者，旦發夕死，夕發旦死。"⟩]
    premises := ["真头痛承手三阳受风寒的语境。真心痛合取痛甚、但在心、手足青。旦夕专承真心痛。"]
    result := "仅有心痛甚不能得真心痛。旦夕互换则所述时点交换，未给真头痛套此时限。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``pain_cases]
    data := tableData pain [["痛甚","但在心"],["痛甚","但在心","手足青"],["真心痛","旦发"],["真头痛","旦发"]] },
  { id := "NJ57.methods"
    question := "六十一难两组神圣称谓能否唯一反查诊法？"
    evidence := [⟨"NJ57", 351, "六十一難曰：經言望而知之謂之神，聞而知之謂之聖，問而知之謂之工，切脈而知之謂之巧，何謂也？"⟩,
      ⟨"NJ57", 352, "然，望而知之者，望見其五色，以知其病。聞而知之者，聞其五音，以別其病。問而知之者，問其所欲五味，以知其病所起所在也。切脈而知之者，診其寸口，視其虛實，以知其病，病在何藏府也。經言以外知之曰聖，以內知之曰神，此之謂也。"⟩]
    premises := ["望闻问切与外内之知分两组，保留各自前提。"]
    result := "闻而知之、以外知之均称圣。仅见称谓不足以唯一反查该表的输入。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``methods_cases]
    data := tableData methods [["闻而知"],["以外知"],["圣"]] },
  { id := "NJ57.overlap"
    question := "五十八难各有其苦能否单凭并列判定湿温与温病绝不重叠？"
    evidence := [⟨"NJ57", 334, "五十八難曰：傷寒有幾？其脈有變不？"⟩,
      ⟨"NJ57", 335, "然，傷寒有五，有中風，有傷寒，有濕溫，有熱病，有溫病，其所苦各不同。"⟩]
    premises := ["只检验名录的逻辑后果。各类均有实例，表现有异不解释为病例集合互斥。"]
    result := "同一五项名录可配重叠和分离两种模型。分称和总称未据同字合并。跨书同名的关系另需前提。"
    status := .insufficient
    proofs := [``five, ``open_overlap]
    data := Json.strings kinds }]

end MedicalHarness.Studies.NJ57
