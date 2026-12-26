import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB02C
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨534, ["下后","虚烦不眠","心中懊憹"], ["栀子豉汤"]⟩,
  ⟨534, ["本条栀子豉汤","少气"], ["加甘草"]⟩,
  ⟨534, ["本条栀子豉汤","呕"], ["加姜汁"]⟩,
  ⟨541, ["阳明温病","干呕","口苦","渴","尚未可下"], ["黄连黄芩汤"]⟩,
  ⟨541, ["不渴","舌滑"], ["属湿温"]⟩,
  ⟨546, ["阳明温病","舌黄燥","肉色绛","不渴"], ["邪在血分、清营汤"]⟩,
  ⟨546, ["本条舌滑"], ["不可与清营汤、湿温中求"]⟩,
  ⟨549, ["阳明斑"], ["化斑汤"]⟩,
  ⟨551, ["阳明温病","下后疹续出"], ["银翘散去豆豉加细生地大青叶元参丹皮"]⟩,
  ⟨553, ["斑疹","用升提"], ["衄","厥","呛咳","昏痉"]⟩,
  ⟨553, ["斑疹","用壅补"], ["瞀乱"]⟩,
  ⟨555, ["斑疹","阳明证悉具","外出不快","内壅特甚"], ["调胃承气汤微和、得通则已"]⟩,
  ⟨555, ["本条大泄"], ["内陷"]⟩,
  ⟨558, ["阳明温毒","发痘"], ["如斑疹法随其所在而攻"]⟩,
  ⟨560, ["阳明温毒","杨梅疮"], ["随偏而调、重加败毒兼利湿"]⟩,
  ⟨562, ["阳明温病","不甚渴","腹不满","无汗","小便不利","心中懊憹"], ["必发黄"]⟩,
  ⟨562, ["本条已黄"], ["栀子柏皮汤"]⟩,
  ⟨568, ["阳明温病","无汗","渴欲饮水","腹满","舌燥黄","小便不利"], ["必发黄、茵陈蒿汤"]⟩,
  ⟨568, ["阳明温病","但头汗出","身无汗","渴欲饮水","腹满","舌燥黄","小便不利"], ["必发黄、茵陈蒿汤"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def sweat (head body : Option Bool) : Bool :=
  (head == some false || head == some true) && body == some false

theorem locations (h b : Option Bool) :
    sweat h b = true ↔ (h = some true ∨ h = some false) ∧ b = some false := by
  simp [sweat, or_comm]

theorem examples :
    sweat (some true) (some false) = true ∧ sweat (some false) (some false) = true ∧
    sweat (some true) none = false ∧ sweat (some true) (some true) = false ∧
    answers paths[4] ["舌滑"] = [] ∧ answers paths[4] ["渴","舌滑"] = [] := by decide


def findings : List Finding := [
  { id := "WB02C.branches"
    question := "第二十八条只知头汗出够不够？第十九条只知舌滑能否判湿温？"
    evidence := [
      ⟨"WB02C", 534, "十八、下後虛煩不眠，心中懊憹，甚至反復顛倒，梔子豉湯主之；若少氣者，加甘草；若嘔者，加薑汁。"⟩,
      ⟨"WB02C", 541, "十九、陽明溫病，乾嘔口苦而渴，尚未可下者，黃連黃芩湯主之。不渴而舌滑者屬濕溫。"⟩,
      ⟨"WB02C", 546, "二十、陽明溫病，舌黃燥，肉色絳，不渴者，邪在血分，清營湯主之。若滑者，不可與也，當於濕溫中求之。"⟩,
      ⟨"WB02C", 549, "二一、陽明斑者，化斑湯主之。"⟩,
      ⟨"WB02C", 551, "二二、陽明溫病，下後疹續出者，銀翹散去豆豉，加細生地、大青葉、元參、丹皮湯主之。"⟩,
      ⟨"WB02C", 553, "二三、斑疹，用升提，則衄，或厥，或嗆咳，或昏痙，用壅補則瞀亂。"⟩,
      ⟨"WB02C", 555, "二四、斑疹陽明證悉具，外出不快，內壅特甚者，調胃承氣湯微和之，得通則已，不可令大泄，大泄則內陷。"⟩,
      ⟨"WB02C", 558, "二五、陽明溫毒發痘者，如斑疹法。隨其所在而攻之。"⟩,
      ⟨"WB02C", 560, "二六、陽明溫毒，楊梅瘡者，以上法隨其所偏而調之，重加敗毒，兼與利濕。"⟩,
      ⟨"WB02C", 562, "二七、陽明溫病，不甚渴，腹不滿，無汗，小便不利，心中懊憹者，必發黃，黃者梔子柏皮湯主之。"⟩,
      ⟨"WB02C", 568, "二八、陽明溫病，無汗，或但頭汗出，身無汗，渴欲飲水，腹滿舌燥黃，小便不利者，必發黃，茵陳蒿湯主之。"⟩,
      ⟨"WB02C", 569, "此與上條異者，在口渴腹滿耳。上條口不甚渴，腹不滿，胃不甚實，故不可下；此則胃家已實而黃不得退，熱不得越，無出表之理，故從事於下趨大小便也。"⟩]
    premises := [
      "无汗按头身皆无，但头汗出按头有身无，未录与明无分开。第二十八条其余症候仍需齐备。",
      "第十九条后句按不渴与舌滑同见读，不把不甚渴改为不渴。"]
    result := "头汗出仍要核实身无汗。两种汗况都可满足本项，身汗未知或同出均不满足。舌滑单独或与渴同见都不满足第十九条后句。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``locations, ``examples]
    data := describeAll paths }]

end MedicalHarness.Studies.WB02C
