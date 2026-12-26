import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW19
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨441, [⟨.site, "上部"⟩, ⟨.subject, "天候"⟩], ⟨.site, "两额"⟩⟩,
  ⟨445, [⟨.site, "上部"⟩, ⟨.subject, "天候"⟩], ⟨.relation, "候头角之气"⟩⟩,
  ⟨441, [⟨.site, "上部"⟩, ⟨.subject, "地候"⟩], ⟨.site, "两颊"⟩⟩,
  ⟨445, [⟨.site, "上部"⟩, ⟨.subject, "地候"⟩], ⟨.relation, "候口齿之气"⟩⟩,
  ⟨441, [⟨.site, "上部"⟩, ⟨.subject, "人候"⟩], ⟨.site, "耳前"⟩⟩,
  ⟨445, [⟨.site, "上部"⟩, ⟨.subject, "人候"⟩], ⟨.relation, "候耳目之气"⟩⟩,
  ⟨441, [⟨.site, "中部"⟩, ⟨.subject, "天候"⟩], ⟨.site, "手太阴"⟩⟩,
  ⟨443, [⟨.site, "中部"⟩, ⟨.subject, "天候"⟩], ⟨.relation, "候肺"⟩⟩,
  ⟨441, [⟨.site, "中部"⟩, ⟨.subject, "地候"⟩], ⟨.site, "手阳明"⟩⟩,
  ⟨443, [⟨.site, "中部"⟩, ⟨.subject, "地候"⟩], ⟨.relation, "候胸中之气"⟩⟩,
  ⟨441, [⟨.site, "中部"⟩, ⟨.subject, "人候"⟩], ⟨.site, "手少阴"⟩⟩,
  ⟨443, [⟨.site, "中部"⟩, ⟨.subject, "人候"⟩], ⟨.relation, "候心"⟩⟩,
  ⟨441, [⟨.site, "下部"⟩, ⟨.subject, "天候"⟩], ⟨.site, "足厥阴"⟩⟩,
  ⟨441, [⟨.site, "下部"⟩, ⟨.subject, "天候"⟩], ⟨.relation, "候肝"⟩⟩,
  ⟨441, [⟨.site, "下部"⟩, ⟨.subject, "地候"⟩], ⟨.site, "足少阴"⟩⟩,
  ⟨441, [⟨.site, "下部"⟩, ⟨.subject, "地候"⟩], ⟨.relation, "候肾"⟩⟩,
  ⟨441, [⟨.site, "下部"⟩, ⟨.subject, "人候"⟩], ⟨.site, "足太阴"⟩⟩,
  ⟨441, [⟨.site, "下部"⟩, ⟨.subject, "人候"⟩], ⟨.relation, "候脾胃之气"⟩⟩,
  ⟨422, [⟨.context, "病甚"⟩, ⟨.absence, "胃气俱至"⟩], ⟨.sign, "真脏之气独见"⟩⟩,
  ⟨422, [⟨.sign, "真脏之气独见"⟩], ⟨.kind, "病胜脏"⟩⟩,
  ⟨453, [⟨.number, "一候后"⟩], ⟨.kind, "病"⟩⟩,
  ⟨453, [⟨.number, "二候后"⟩], ⟨.kind, "病甚"⟩⟩,
  ⟨453, [⟨.number, "三候后"⟩], ⟨.kind, "病危"⟩⟩]

theorem station1 :
    (∀ m, Valid rules [⟨.site, "上部"⟩, ⟨.subject, "天候"⟩] m → m ⟨.relation, "候头角之气"⟩) ∧
    OpenAt rules [⟨.site, "中部"⟩, ⟨.subject, "天候"⟩] ⟨.relation, "候头角之气"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem station2 :
    (∀ m, Valid rules [⟨.site, "上部"⟩, ⟨.subject, "地候"⟩] m → m ⟨.relation, "候口齿之气"⟩) ∧
    OpenAt rules [⟨.site, "中部"⟩, ⟨.subject, "地候"⟩] ⟨.relation, "候口齿之气"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem station3 :
    (∀ m, Valid rules [⟨.site, "上部"⟩, ⟨.subject, "人候"⟩] m → m ⟨.relation, "候耳目之气"⟩) ∧
    OpenAt rules [⟨.site, "中部"⟩, ⟨.subject, "人候"⟩] ⟨.relation, "候耳目之气"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem station4 :
    (∀ m, Valid rules [⟨.site, "中部"⟩, ⟨.subject, "天候"⟩] m → m ⟨.relation, "候肺"⟩) ∧
    OpenAt rules [⟨.site, "下部"⟩, ⟨.subject, "天候"⟩] ⟨.relation, "候肺"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem station5 :
    (∀ m, Valid rules [⟨.site, "中部"⟩, ⟨.subject, "地候"⟩] m → m ⟨.relation, "候胸中之气"⟩) ∧
    OpenAt rules [⟨.site, "下部"⟩, ⟨.subject, "地候"⟩] ⟨.relation, "候胸中之气"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem station6 :
    (∀ m, Valid rules [⟨.site, "中部"⟩, ⟨.subject, "人候"⟩] m → m ⟨.relation, "候心"⟩) ∧
    OpenAt rules [⟨.site, "下部"⟩, ⟨.subject, "人候"⟩] ⟨.relation, "候心"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem station7 :
    (∀ m, Valid rules [⟨.site, "下部"⟩, ⟨.subject, "天候"⟩] m → m ⟨.relation, "候肝"⟩) ∧
    OpenAt rules [⟨.site, "上部"⟩, ⟨.subject, "天候"⟩] ⟨.relation, "候肝"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem station8 :
    (∀ m, Valid rules [⟨.site, "下部"⟩, ⟨.subject, "地候"⟩] m → m ⟨.relation, "候肾"⟩) ∧
    OpenAt rules [⟨.site, "上部"⟩, ⟨.subject, "地候"⟩] ⟨.relation, "候肾"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem station9 :
    (∀ m, Valid rules [⟨.site, "下部"⟩, ⟨.subject, "人候"⟩] m → m ⟨.relation, "候脾胃之气"⟩) ∧
    OpenAt rules [⟨.site, "上部"⟩, ⟨.subject, "人候"⟩] ⟨.relation, "候脾胃之气"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem single :
    (∀ m, Valid rules [⟨.context, "病甚"⟩, ⟨.absence, "胃气俱至"⟩] m → m ⟨.sign, "真脏之气独见"⟩) ∧
    OpenAt rules [⟨.context, "病甚"⟩] ⟨.sign, "真脏之气独见"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem lag :
    (∀ m, Valid rules [⟨.number, "三候后"⟩] m → m ⟨.kind, "病危"⟩) ∧
    OpenAt rules [⟨.number, "二候后"⟩] ⟨.kind, "病危"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.site, "上部"⟩, ⟨.subject, "天候"⟩],
  [⟨.site, "中部"⟩, ⟨.subject, "天候"⟩],
  [⟨.site, "上部"⟩, ⟨.subject, "地候"⟩],
  [⟨.site, "中部"⟩, ⟨.subject, "地候"⟩],
  [⟨.site, "上部"⟩, ⟨.subject, "人候"⟩],
  [⟨.site, "中部"⟩, ⟨.subject, "人候"⟩],
  [⟨.site, "下部"⟩, ⟨.subject, "天候"⟩],
  [⟨.site, "下部"⟩, ⟨.subject, "地候"⟩],
  [⟨.site, "下部"⟩, ⟨.subject, "人候"⟩],
  [⟨.context, "病甚"⟩, ⟨.absence, "胃气俱至"⟩],
  [⟨.context, "病甚"⟩],
  [⟨.number, "三候后"⟩],
  [⟨.number, "二候后"⟩]]

def findings : List Finding := [
  { id := "SW19.positions"
    question := "天地人三候能否脱离上中下部指认所候？"
    evidence := [⟨"SW19", 440, "歧伯曰：「有下部，有中部，有上部，部各有三候。三候者，有天，有地，有人也。必指而導之，乃以為真。"⟩,
      ⟨"SW19", 441, "「上部天，兩額之動脈。上部地，兩頰之動脈。上部人，耳前之動脈。中部天，手太陰也。中部地，手陽明也。中部人，手少陰也。下部天，足厥陰也。下部地，足少陰也。下部人，足太陰也。故下部之天，以候肝。地以候腎。人以候脾胃之氣。」"⟩,
      ⟨"SW19", 442, "帝曰：「中部之候奈何？」"⟩,
      ⟨"SW19", 443, "歧伯曰：「亦有天，亦有地，亦有人。天以候肺，地以候胸中之氣，人以候心。」"⟩,
      ⟨"SW19", 444, "帝曰：「上部以何候之？」"⟩,
      ⟨"SW19", 445, "歧伯曰：「亦有天，亦有地，亦有人。天以候頭角之氣，人以候耳目之氣，地以候口齒之氣。三部者各有天，各有地，各有人。三而成天，三而成地，三而成人。三而三之，合則為九，九分為九野，九野為九藏。故神藏五，形藏四，合為九藏。五藏已敗，其色必夭，夭必死矣。」"⟩]
    premises := ["三候以部位和天地人共同索引。上部原文天人地顺序重排为天地人，所候随原名移动。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "逐处核对九个组合。每次保持候名不变、只换部位，原来的所候即失去本表支持。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``station1, ``station2, ``station3, ``station4, ``station5, ``station6, ``station7, ``station8, ``station9]
    data := examples },
  { id := "SW19.pulse"
    question := "病甚本身是否足以说明真脏独见，二候后与三候后能否互用？"
    evidence := [⟨"SW19", 420, "「真肝脈至，中外急如循刀刃，責責然，如按琴瑟弦，色青白不澤，毛折乃死。真心脈至，堅而搏，如循薏苡子，累累然，色赤黑不澤，毛折乃死。真肺脈至，大而虛，如以毛羽中人膚，色白赤不澤，毛折乃死。真腎脈至，搏而絕，如指彈石，辟辟然，色黑黃不澤，毛折乃死。真脾脈至，弱而乍數乍疏，色黃青不澤，毛折乃死。諸真藏脈見者，皆死不治也。」"⟩,
      ⟨"SW19", 421, "黃帝曰：「見真藏曰死，何也？」"⟩,
      ⟨"SW19", 422, "歧伯曰：「五藏者，皆稟氣於胃。胃者，五藏之本也。藏氣者不能自致於手太陰，必因於胃氣，乃至於手太陰也。故五藏各以其時，自為而至於手太陰也。故邪氣勝者，精氣衰也，故病甚者，胃氣不能與之俱至於手太陰，故真藏之氣獨見，獨見者，病勝藏也，故曰死。」"⟩,
      ⟨"SW19", 453, "「九候之相應也，上下若一，不得相失。一候後則病，二候後則病甚，三候後則病危，所謂後者，應不俱也。察其府藏，以知死生之期。必先知經脈，然後知病脈。真藏脈見者，勝死。足太陽氣絕者，其足不可屈伸，死必戴眼。」"⟩]
    premises := ["病甚与胃气不俱至合读作独见的充分情形。后依原文指应不俱。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "删去胃气不俱至不能按此读法断定独见，二候后记病甚，三候后另记病危。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``single, ``lag]
    data := examples }]

end MedicalHarness.Studies.SW19

