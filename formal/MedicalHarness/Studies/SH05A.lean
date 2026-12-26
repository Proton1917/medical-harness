import MedicalHarness.Studies.SHCore

namespace MedicalHarness.Studies.SH05A
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies.SHCore

/-- 本题论域为太阳病。未发热须有明文，缺记录另取 none。 -/
def cold (fever : Option Bool) (chill ache retch tight : Bool) :=
  fever.isSome && chill && ache && retch && tight

def warmth (fever chill : Option Bool) (thirst : Bool) :=
  fever == some true && chill == some false && thirst

theorem cases3 : cold true true true true true ∧ cold false true true true true ∧
    warmth true false true := by decide

theorem eitherFever (f : Bool) (a b c d : Bool) :
    cold (some f) a b c d ↔ a ∧ b ∧ c ∧ d := by simp [cold,and_assoc]

theorem apart (f c : Option Bool) (a b t w : Bool)
    (h : warmth f c w) : ¬(c = some true ∧ cold f true a b t) := by
  rintro ⟨hc,_⟩
  simp [warmth,hc] at h

theorem silence : ¬cold none true true true true ∧ ¬warmth true none true := by decide

def readings : List Branch := [
  ⟨171, [["太阳病"]], "脉浮、头项强痛而恶寒"⟩,
  ⟨173, [["太阳病"],["发热"],["汗出"],["恶风"],["脉缓"]], "中风"⟩,
  ⟨175, [["太阳病"],["已发热","未发热"],["恶寒"],["体痛"],["呕逆"],["脉阴阳俱紧"]], "伤寒"⟩,
  ⟨177, [["伤寒一日"],["太阳受之"],["脉静"]], "不传"⟩,
  ⟨177, [["伤寒一日"],["太阳受之"],["颇欲吐","躁烦"],["脉数急"]], "传"⟩,
  ⟨179, [["伤寒二三日"],["不见阳明证"],["不见少阳证"]], "不传"⟩,
  ⟨181, [["太阳病"],["发热"],["渴"],["不恶寒"]], "温病"⟩,
  ⟨181, [["此温病"],["发汗已"],["身灼热"]], "风温"⟩,
  ⟨181, [["风温"],["被下"]], "小便不利、直视失溲"⟩,
  ⟨181, [["风温"],["被火"]], "微黄，剧如惊痫"⟩,
  ⟨181, [["风温"]], "阴阳脉俱浮，自汗、身重、多眠、鼻鼾、语言难出"⟩,
  ⟨181, [["风温"],["火熏"],["一逆"]], "尚引日"⟩,
  ⟨181, [["风温"],["火熏"],["再逆"]], "促命期"⟩,
  ⟨183, [["发热"],["恶寒"]], "发于阳，七日愈"⟩,
  ⟨183, [["无热"],["恶寒"]], "发于阴，六日愈"⟩,
  ⟨185, [["太阳病"],["头痛"],["七日以上自愈"]], "行经尽"⟩,
  ⟨185, [["太阳病"],["欲作再经"]], "原文记针足阳明，使经不传"⟩,
  ⟨187, [["太阳病"]], "欲解从巳至未上"⟩,
  ⟨189, [["风家"],["表解"],["不了了"]], "十二日愈"⟩,
  ⟨191, [["身大热"],["反欲得衣"]], "热在皮肤，寒在骨髓"⟩,
  ⟨191, [["身大寒"],["反不欲近衣"]], "寒在皮肤，热在骨髓"⟩]

theorem branchModels : ∀ r ∈ readings, fires r firstOnly ∧
    ∀ i, i < r.groups.length → ¬fires r (withoutGroup i) := table (by decide)

def findings : List Finding := [
  ⟨"SH05A.fever", "伤寒是否必已发热？与温病支能否同据一次恶寒观察？",
   [⟨"SH05A", 169, "辨太陽病脈證並治上第五"⟩,
    ⟨"SH05A", 175, "〔3〕太陽病，或已發熱，或未發熱，必惡寒，體痛，嘔逆，脈陰陽俱緊者，名為傷寒。"⟩,
    ⟨"SH05A", 181, "〔6〕太陽病，發熱而渴，不惡寒者，為溫病。若發汗已，身灼熱者，名風溫。風溫為病，脈陰陽俱浮，自汗出，身重，多眠睡，鼻息必鼾，語言難出。若被下者，小便不利，直視失溲，若被火者，微發黃色，劇則如驚癇，時瘈瘲，若火熏之，一逆尚引日，再逆促命期。"⟩],
   ["限定太阳病。两支各取原文合取，已发和未发并列。未记不自动视为未发。恶寒和不恶寒在同一观察相斥。"],
   "明载未发热的输入也满足伤寒命名条件。温病要求不恶寒，不能与明载恶寒并取。第6条仅采用本书原文。",
   .refuted, [``cases3, ``eitherFever, ``apart, ``silence],
   obj [("display",str "伤寒"),("fever_yes_no_unknown",array ([some true,some false,none].map fun f => flag (cold f true true true true)))]⟩,
  ⟨"SH05A.conditions", "按本批逐项列出的读法，每支选足条件与逐组删去有何差别？",
   [⟨"SH05A", 171, "〔1〕太陽之為病，脈浮，頭項強痛而惡寒。"⟩,
    ⟨"SH05A", 173, "〔2〕太陽病，發熱，汗出，惡風，脈緩者，名為中風。"⟩,
    ⟨"SH05A", 175, "〔3〕太陽病，或已發熱，或未發熱，必惡寒，體痛，嘔逆，脈陰陽俱緊者，名為傷寒。"⟩,
    ⟨"SH05A", 177, "〔4〕傷寒一日，太陽受之，脈若靜者，為不傳。頗欲吐，若躁煩，脈數急者，為傳也。"⟩,
    ⟨"SH05A", 179, "〔5〕傷寒二三日，陽明、少陽證不見者，為不傳也。"⟩,
    ⟨"SH05A", 181, "〔6〕太陽病，發熱而渴，不惡寒者，為溫病。若發汗已，身灼熱者，名風溫。風溫為病，脈陰陽俱浮，自汗出，身重，多眠睡，鼻息必鼾，語言難出。若被下者，小便不利，直視失溲，若被火者，微發黃色，劇則如驚癇，時瘈瘲，若火熏之，一逆尚引日，再逆促命期。"⟩,
    ⟨"SH05A", 183, "〔7〕病有發熱惡寒者，發於陽也；無熱惡寒者，發於陰也。發於陽，七日愈；發於陰，六日愈。以陽數七，陰數六故也。"⟩,
    ⟨"SH05A", 185, "〔8〕太陽病，頭痛至七日以上自愈者，以行其經盡故也。若欲作再經者，針足陽明，使經不傳則愈。"⟩,
    ⟨"SH05A", 187, "〔9〕太陽病，欲解時，從巳至未上。"⟩,
    ⟨"SH05A", 189, "〔10〕風家，表解而不了了者，十二日愈。"⟩,
    ⟨"SH05A", 191, "〔11〕病人身大熱，反欲得衣者，熱在皮膚，寒在骨髓也；身大寒，反不欲近衣者，寒在皮膚，熱在骨髓也。"⟩],
   ["同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。",
    "每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。",
    "第4条暂让数急统辖欲吐、躁烦两支。第6条火熏次数与第8条再经针法单列，未推广到其他病程。"],
   "各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。",
   .proved, [``branchModels, ``SHCore.exactTest, ``SHCore.witness, ``SHCore.missing, ``SHCore.table],
   branchData readings⟩]

end MedicalHarness.Studies.SH05A
