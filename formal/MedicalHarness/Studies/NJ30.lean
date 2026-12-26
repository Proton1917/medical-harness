import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ30
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def flow : Table := [
  (["清"], ["营","脉中"]),
  (["浊"], ["卫","脉外"]),
  (["营周不息","五十复大会","阴阳相贯"], ["相随"])]

theorem flow_cases :
    applyTable flow ["清","浊","营周不息","五十复大会","阴阳相贯"] = ["营","脉中","卫","脉外","相随"] ∧
    applyTable flow ["清"] = ["营","脉中"] ∧
    applyTable flow ["浊"] = ["卫","脉外"] := by decide

def burners : Table := [
  (["三焦"], ["水谷道路","气所终始"]),
  (["上焦"], ["心下胃上口","主内不出","治在膻中玉堂下一寸六分"]),
  (["中焦"], ["胃中脘","主腐熟水谷","治在脐旁"]),
  (["下焦"], ["膀胱上口","主分别清浊","主出不内","治在脐下一寸"]),
  (["下焦","有在脐下三字"], ["在脐下"])]

theorem burners_cases :
    applyTable burners ["下焦"] = ["膀胱上口","主分别清浊","主出不内","治在脐下一寸"] ∧
    applyTable burners ["下焦","有在脐下三字"] = ["膀胱上口","主分别清浊","主出不内","治在脐下一寸","在脐下"] := by decide

def chest : Table := [
  (["心"], ["血","营","膈上"]),
  (["肺"], ["气","卫","膈上"]),
  (["营卫相随上下"], ["通行经络","营周于外"])]

theorem chest_cases :
    applyTable chest ["心"] = ["血","营","膈上"] ∧
    applyTable chest ["肺"] = ["气","卫","膈上"] ∧
    applyTable chest ["膈上"] = [] := by decide

def water : Table := [
  (["肝","得水"], ["沉","非纯木","乙角庚柔","行阴道多"]),
  (["肺","得水"], ["浮","非纯金","辛商丙柔","行阳道多"]),
  (["木","得水"], ["浮"]),
  (["金","得水"], ["沉"]),
  (["肺","熟后"], ["复沉","辛归庚"]),
  (["肝","熟后"], ["复浮","乙归甲"])]

theorem water_cases :
    applyTable water ["肝","得水"] = ["沉","非纯木","乙角庚柔","行阴道多"] ∧
    applyTable water ["木","得水"] = ["浮"] ∧
    applyTable water ["肺","得水"] = ["浮","非纯金","辛商丙柔","行阳道多"] ∧
    applyTable water ["金","得水"] = ["沉"] ∧
    applyTable water ["肺","熟后"] = ["复沉","辛归庚"] ∧
    applyTable water ["肝","熟后"] = ["复浮","乙归甲"] := by decide

def features : Table := [
  (["肝"], ["青","臊","酸","呼","泣"]),
  (["心"], ["赤","焦","苦","言","汗"]),
  (["脾"], ["黄","香","甘","歌","涎"]),
  (["肺"], ["白","腥","辛","哭","涕"]),
  (["肾"], ["黑","腐","碱","呻","唾"]),
  (["肝","所藏"], ["魂"]),
  (["心","所藏"], ["神"]),
  (["脾","所藏"], ["意","智"]),
  (["肺","所藏"], ["魄"]),
  (["肾","所藏"], ["精","志"])]

theorem features_cases :
    applyTable features ["肾"] = ["黑","腐","碱","呻","唾"] ∧
    applyTable features ["脾","所藏"] = ["黄","香","甘","歌","涎","意","智"] := by decide

def offices : Table := [
  (["小肠"], ["受盛","心","赤肠"]),
  (["大肠"], ["传写行道","肺","白肠"]),
  (["胃"], ["水谷","脾","黄肠"]),
  (["胆"], ["清净","肝","青肠"]),
  (["膀胱"], ["津液","肾","黑肠"]),
  (["心肺"], ["通行阳气","居上"]),
  (["大小肠"], ["传阴气","居下"])]

theorem offices_cases :
    applyTable offices ["小肠"] = ["受盛","心","赤肠"] ∧
    applyTable offices ["胆"] = ["清净","肝","青肠"] ∧
    applyTable offices ["大小肠"] = ["传阴气","居下"] := by decide


theorem distinct :
    applyTable flow ["清"] ≠ applyTable flow ["浊"] ∧
    "相随" ∈ applyTable flow ["清","浊","营周不息","五十复大会","阴阳相贯"] := by decide
theorem seven :
    ((features.take 5).map fun r => r.2.length) = [5,5,5,5,5] ∧
    ((features.take 5).flatMap Prod.snd).length = 25 ∧
    ((features.drop 5).flatMap Prod.snd).length = 7 ∧
    ((features.drop 5).flatMap Prod.snd).Nodup := by decide
theorem onlyOne :
    ((offices.take 5).map fun r => r.2.head?).Nodup ∧
    ((offices.take 5).filter fun r => r.2.contains "清净").map Prod.fst = [["胆"]] := by decide

def findings : List Finding := [
  { id := "NJ30.flow"
    question := "三十难营卫相随是否要求同在脉中？"
    evidence := [⟨"NJ30", 188, "三十難曰：榮氣之行，常與衛氣相隨不？"⟩,
      ⟨"NJ30", 189, "然，經言人受氣於穀，穀入於胃，乃傳與五藏六府，五藏六府皆受於氣，其清者為榮，濁者為衛。榮行脈中，衛行脈外，營周不息，五十而復大會，陰陽相貫，如環之無端，故知榮衛相隨也。"⟩]
    premises := ["原词“榮衛”在本题按“营卫”解释，清浊承谷入胃后所传之气。相随取营周不息、五十复大会的解释。"]
    result := "营行脉中而卫行脉外，仍可相随。五十未另定时长。"
    status := .refuted
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``flow_cases, ``distinct]
    data := tableData flow [["清","浊","营周不息","五十复大会","阴阳相贯"],["清"],["浊"]] },
  { id := "NJ30.burners"
    question := "三十一难三焦所在、所主与其治可否混作一项？"
    evidence := [⟨"NJ30", 192, "三十一難曰：三焦者何稟，何主（或作「生」。）？何始，何終？其始常在何許？可曉以不？"⟩,
      ⟨"NJ30", 193, "然，三焦者，水穀之道路，氣之所終始也。上焦者，在心下，下膈，在胃上口，主內而不出，其治在膻中，玉堂下一寸六分，直兩乳間陷者是。中焦者，在胃中脘，不上不下，主腐熟水穀，其治在齊旁。下焦者，在齊下（或無此三字。），當膀胱上口，主分別清濁，主出而不內，以傳道也，其治在齊下一寸。故名曰三焦，其府在氣街（一本曰衝。）（前注四字或作正文。）。"⟩]
    premises := ["问辞主或作生，按答语所主列功能。下焦在脐下可省，正文取气街，冲字另作异文校注。"]
    result := "上焦主入，中焦主腐熟，下焦主出而分清浊。省下焦在脐下仍保留其治脐下一寸。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``burners_cases]
    data := tableData burners [["下焦"],["下焦","有在脐下三字"]] },
  { id := "NJ30.chest"
    question := "三十二难心肺在膈上的解释是否将心肺等同？"
    evidence := [⟨"NJ30", 196, "三十二難曰：五藏俱等，而心肺獨在膈上者，何也？"⟩,
      ⟨"NJ30", 197, "然，心者血，肺者氣。血為榮，氣為衛，相隨上下，謂之榮衛，通行經絡，營周於外，故令心肺在膈上也。"⟩]
    premises := ["血为营、气为卫分别承接心、肺。共同位置只作属性。"]
    result := "同在膈上，所配血气及营卫各异。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``chest_cases]
    data := tableData chest [["心"],["肺"],["膈上"]] },
  { id := "NJ30.water"
    question := "三十三难象木、象金能否直接替换得水浮沉？"
    evidence := [⟨"NJ30", 200, "三十三難曰：肝青象木，肺白象金。肝得水而沉，木得水而浮；肺得水而浮，金得水而沉。其意何也？"⟩,
      ⟨"NJ30", 201, "然，肝者，非為純木也。乙角也，庚之柔。大言陰與陽，小言夫與婦。釋其微陽，而吸其微陰之氣，其意樂金。又行陰道多，故令肝得水而沉也。肺者，非為純金也。辛商也，丙之柔。大言陰與陽，小言夫與婦。釋其微陰，婚而就火，其意樂火，又行陽道多，故令肺得水而浮也。"⟩,
      ⟨"NJ30", 202, "肺熟而復沉，肝熟而復浮者，何也？故知辛當歸庚，乙當歸甲也。"⟩]
    premises := ["区分肝肺得水、木金得水及熟后追问。乙角庚柔与辛商丙柔按答辞的解释记录。"]
    result := "肝象木却沉，肺象金却浮，均反于取象对象。熟后所述又反转。不能把取象当严格等同。"
    status := .refuted
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``water_cases]
    data := tableData water [["肝","得水"],["木","得水"],["肺","得水"],["金","得水"],["肺","熟后"],["肝","熟后"]] },
  { id := "NJ30.features"
    question := "三十四难五脏各项与七神如何计数？"
    evidence := [⟨"NJ30", 205, "三十四難曰：五藏各有聲、色、臭、味、液（或無「液」字。），可（或作「皆可」。）曉知以不？"⟩,
      ⟨"NJ30", 206, "然，《十變》言：肝色青，其臭臊，其味酸，其聲呼，其液泣。心色赤，其臭焦，其味苦，其聲言，其液汗。脾色黃，其臭香，其味甘，其聲歌，其液涎。肺色白，其臭腥，其味辛，其聲哭，其液涕。腎色黑，其臭腐，其味鹼，其聲呻，其液唾。是五藏聲、色、臭、味、液（或無「液」字。）也。"⟩,
      ⟨"NJ30", 207, "五藏有七神，各何所藏耶？"⟩,
      ⟨"NJ30", 208, "然，藏者，人之神氣所舍藏也。故肝藏魂，肺藏魄，心藏神，脾藏意與智，腎藏精與志也。"⟩]
    premises := ["按答引十变顺序列色、臭、味、声、液。题目或总括省液，不删答内明列的液。底本原词“鹼”显示为“碱”。","七神按所藏对象逐项计。"]
    result := "五行各列五项，共二十五处对应。脾和肾各藏两项，余三各一，合七。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``features_cases, ``seven]
    data := tableData features [["肾"],["脾","所藏"]] },
  { id := "NJ30.offices"
    question := "三十五难诸腑是否同为清净之腑？"
    evidence := [⟨"NJ30", 211, "三十五難曰：五藏各有所，府皆相近，而心肺獨去大腸、小腸遠者，何也？"⟩,
      ⟨"NJ30", 212, "然，經言心榮肺衛，通行陽氣，故居在上。大腸、小腸傳陰氣而下，故居在下，所以相去而遠也。"⟩,
      ⟨"NJ30", 213, "又諸府者，皆陽也，清淨之處。今大腸、小腸、胃與膀胱，皆受不凈，其意何也？"⟩,
      ⟨"NJ30", 214, "然，諸府者謂是，非也。經言小腸者，受盛之府也；大腸者，傳寫行道之府也；膽者，清凈之府也；胃者，水穀之府也；膀胱者，津液之府也。一府猶無兩名，故知非也。小腸者，心之府；大腸者，肺之府；胃者，脾之府；膽者，肝之府；膀胱者，腎之府。"⟩,
      ⟨"NJ30", 215, "小腸謂赤腸，大腸謂白腸，膽者謂青腸，胃者謂黃腸，膀胱者謂黑腸，下焦之所治也。"⟩]
    premises := ["先按经言解释上下距离，另按答辞区分五腑名、所配脏及色名。一腑无两名限于该组所主。"]
    result := "清净之腑仅列胆。五个职名各异，同居下方的大肠小肠也各有职名。赤肠等色名另列，不当作第二个职名。"
    status := .refuted
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``offices_cases, ``onlyOne]
    data := tableData offices [["小肠"],["胆"],["大小肠"]] }]

end MedicalHarness.Studies.NJ30
