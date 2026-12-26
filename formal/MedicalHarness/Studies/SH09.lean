import MedicalHarness.Studies.SHCore

namespace MedicalHarness.Studies.SH09
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies.SHCore

/-- 仅取伤寒三日、三阳为尽。 -/
def reading (expected eats noVomiting entered : Prop) :=
  expected ∧ (eats → noVomiting → ¬entered)

theorem reverse : reading True True True False := ⟨trivial,fun _ _ => id⟩

theorem mismatch {e a v t : Prop} (h : reading e a v t) (ha : a) (hv : v) :
    e ∧ ¬t := ⟨h.1,h.2 ha hv⟩

theorem noDefault : reading True True False True ∧ reading True True False False :=
  ⟨⟨trivial,fun _ => False.elim⟩,⟨trivial,fun _ => False.elim⟩⟩

theorem extra {e a v t : Prop} (h : reading e a v t) (ha : a) (hv : v)
    (realized : e → t) : False := h.2 ha hv (realized h.1)

def readings : List Branch := [
  ⟨966, [["少阳病"]], "口苦、咽干、目眩"⟩,
  ⟨968, [["少阳中风"],["两耳无闻"],["目赤"],["胸满"],["烦"]], "不可吐下"⟩,
  ⟨968, [["少阳中风"],["两耳无闻"],["目赤"],["胸满"],["烦"],["吐","下"]], "悸而惊"⟩,
  ⟨970, [["伤寒"],["弦细"],["头痛"],["发热"]], "属少阳"⟩,
  ⟨970, [["少阳"]], "不可发汗"⟩,
  ⟨970, [["少阳"],["发汗"]], "谵语"⟩,
  ⟨970, [["少阳"],["发汗"],["谵语"],["胃和"]], "愈"⟩,
  ⟨970, [["少阳"],["发汗"],["谵语"],["胃不和"]], "烦而悸"⟩,
  ⟨972, [["本太阳不解"],["转入少阳"],["胁下硬满"],["干呕"],["不能食"],["往来寒热"],["未吐"],["未下"],["沉紧"]], "小柴胡汤"⟩,
  ⟨974, [["已吐","已下","已发汗","已温针"],["谵语"],["柴胡证罢"]], "坏病"⟩,
  ⟨976, [["三阳合病"]], "浮大，上关上，但欲眠，目合则汗"⟩,
  ⟨978, [["伤寒六七日"],["无大热"],["躁烦"]], "阳去入阴"⟩,
  ⟨980, [["伤寒三日"],["三阳为尽"]], "三阴当受邪"⟩,
  ⟨980, [["伤寒三日"],["三阳为尽"],["反能食"],["不呕"]], "三阴不受邪"⟩,
  ⟨982, [["伤寒三日"],["少阳脉小"]], "欲已"⟩,
  ⟨984, [["少阳病"]], "欲解从寅至辰上"⟩]

theorem branchModels : ∀ r ∈ readings, fires r firstOnly ∧
    ∀ i, i < r.groups.length → ¬fires r (withoutGroup i) := table (by decide)

def findings : List Finding := [
  ⟨"SH09.receive", "三阴当受邪能否推出已受邪？",
   [⟨"SH09", 964, "辨少陽病脈證並治第九"⟩,
    ⟨"SH09", 972, "〔266〕本太陽病不解，轉入少陽者，脇下鞕滿，乾嘔不能食，往來寒熱，尚未吐下，脈沈緊者，與小柴胡湯。"⟩,
    ⟨"SH09", 980, "〔270〕傷寒三日，三陽為盡，三陰當受邪，其人反能食而不嘔，此為三陰不受邪也。"⟩],
   ["伤寒三日、三阳为尽为共同前提。第270条“当”指预期，“反能食而不呕”要求两项。第266条转入少阳作已经发生。"],
   "能食且不呕的实例满足预期而不受邪。强令预期必实现才有矛盾。仅能食时，受与不受均未排除。",
   .refuted, [``reverse, ``mismatch, ``noDefault, ``extra],
   obj [("display",str "三阴受邪"),("cases",array ([false,true].map fun v => obj [("no_vomiting",flag v),("possible",array (([true,false].filter fun t => !v || !t).map flag))]))]⟩,
  ⟨"SH09.conditions", "按本批逐项列出的读法，每支选足条件与逐组删去有何差别？",
   [⟨"SH09", 966, "〔263〕少陽之為病，口苦，咽乾，目眩也。"⟩,
    ⟨"SH09", 968, "〔264〕少陽中風，兩耳無所聞，目赤，胸中滿而煩者，不可吐下，吐下則悸而驚。"⟩,
    ⟨"SH09", 970, "〔265〕傷寒，脈弦細，頭痛發熱者，屬少陽。少陽不可發汗，發汗則譫語，此屬胃，胃和則愈；胃不和，煩而悸。"⟩,
    ⟨"SH09", 972, "〔266〕本太陽病不解，轉入少陽者，脇下鞕滿，乾嘔不能食，往來寒熱，尚未吐下，脈沈緊者，與小柴胡湯。"⟩,
    ⟨"SH09", 974, "〔267〕若已吐、下、發汗、溫針，譫語，柴胡湯證罷，此為壞病，知犯何逆，以法治之。"⟩,
    ⟨"SH09", 976, "〔268〕三陽合病，脈浮大，上關上，但欲眠睡，目合則汗。"⟩,
    ⟨"SH09", 978, "〔269〕傷寒六七日，無大熱，其人躁煩者，此為陽去入陰故也。"⟩,
    ⟨"SH09", 980, "〔270〕傷寒三日，三陽為盡，三陰當受邪，其人反能食而不嘔，此為三陰不受邪也。"⟩,
    ⟨"SH09", 982, "〔271〕傷寒三日，少陽脈小者，欲已也。"⟩,
    ⟨"SH09", 984, "〔272〕少陽病，欲解時，從寅至辰上。"⟩],
   ["同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。",
    "每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。",
    "第267条各处理暂作选支。第268条保留两个上字，依校读取浮大脉上及关部。"],
   "各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。",
   .proved, [``branchModels, ``SHCore.exactTest, ``SHCore.witness, ``SHCore.missing, ``SHCore.table],
   branchData readings⟩]

end MedicalHarness.Studies.SH09
