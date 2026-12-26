import MedicalHarness.Research

namespace MedicalHarness.Studies.LS77
open MedicalHarness.Research MedicalHarness.Export

/-- 行、列均按底本阅读次序，从一开始。第一图有卦名，第二图有方位和数。
中央的两个空位均不补字。 -/
structure Cell where
  term : Option String
  palace : String
  trigram : Option String
  direction : Option String
  numeral : Option Nat
  deriving DecidableEq, Repr

abbrev Board := List (List Cell)

def first (q p t : String) : Cell := ⟨some q,p,some t,none,none⟩
def second (q p d : String) (n : Nat) : Cell := ⟨some q,p,none,some d,some n⟩

def figureA : Board :=
  [[first "立夏" "陰洛" "巽", first "夏至" "上天" "離", first "立秋" "玄委" "坤"],
   [first "春分" "倉門" "震", ⟨none,"招搖",none,none,none⟩, first "秋分" "倉果" "兌"],
   [first "立春" "天留" "艮", first "冬至" "叶蟄" "坎", first "立冬" "新洛" "乾"]]

def figureB : Board :=
  [[second "立夏" "陰洛" "東南方" 4, second "夏至" "上天" "南方" 9, second "立秋" "玄委" "西南方" 2],
   [second "春分" "倉門" "東方" 3, ⟨none,"招搖",none,some "中央",none⟩, second "秋分" "倉果" "西方" 7],
   [second "立春" "天留" "東北方" 8, second "冬至" "叶蟄" "北方" 1, second "立冬" "新洛" "西北方" 6]]

/-- 从冬至起按节序参照，独立核对图中各格。 -/
def rim : List Nat := [7,6,3,0,1,2,5,8]

def walk (g : Board) := rim.filterMap fun i => g.flatten[i]?

def complete (g : Board) : Bool :=
  g.map List.length == [3,3,3] &&
  decide (g.flatten.map Cell.palace).Nodup &&
  g.flatten[4]?.map Cell.palace == some "招搖" &&
  (walk g).map Cell.palace == ["叶蟄","天留","倉門","陰洛","上天","玄委","倉果","新洛"] &&
  (walk g).filterMap Cell.term == ["冬至","立春","春分","立夏","夏至","立秋","秋分","立冬"]

def checkA (g : Board) : Bool :=
  complete g && (walk g).filterMap Cell.trigram == ["坎","艮","震","巽","離","坤","兌","乾"] &&
  g.flatten[4]? == some ⟨none,"招搖",none,none,none⟩ &&
  g.flatten.all (fun c => c.direction.isNone && c.numeral.isNone)

def checkB (g : Board) : Bool :=
  complete g && (walk g).filterMap Cell.numeral == [1,8,3,4,9,2,7,6] &&
  (walk g).filterMap Cell.direction == ["北方","東北方","東方","東南方","南方","西南方","西方","西北方"] &&
  g.flatten[4]? == some ⟨none,"招搖",none,some "中央",none⟩ &&
  g.flatten.all (fun c => c.trigram.isNone)

def mirror (g : Board) := g.map List.reverse
def removeMiddle (g : Board) := g.modify 1 (fun row => row.eraseIdx 1)
def displace (g : Board) := g.modify 0 fun row =>
  match row with
  | a :: b :: c => b :: a :: c
  | _ => row

set_option maxRecDepth 4096 in
theorem diagrams : checkA figureA ∧ checkB figureB ∧
    figureA.flatten.map (fun c => (c.term,c.palace)) =
      figureB.flatten.map (fun c => (c.term,c.palace)) ∧
    (figureB.flatten.filterMap Cell.numeral).sum = 40 := by decide

set_option maxRecDepth 4096 in
theorem mutations :
    checkA (mirror figureA) = false ∧ checkB (mirror figureB) = false ∧
    checkA (removeMiddle figureA) = false ∧ checkB (removeMiddle figureB) = false ∧
    checkA (displace figureA) = false ∧ checkB (displace figureB) = false := by decide

theorem missing_cell {g : Board} (h : g.map List.length ≠ [3,3,3]) :
    checkA g = false ∧ checkB g = false := by simp [checkA,checkB,complete,h]

def encode (g : Board) : Json :=
  .rows (g.map fun row => .array (row.map fun c =>
    .obj [("term",.optional Json.str c.term),("palace",.str c.palace),
      ("trigram",.optional Json.str c.trigram),("direction",.optional Json.str c.direction),
      ("numeral",.optional Json.num c.numeral)]))

def stays : List (String × Nat) :=
  [("叶蟄",46),("天留",46),("倉門",46),("陰洛",45),
   ("天宮",46),("玄委",46),("倉果",46),("新洛",45)]

def align (s : String) := if s == "天宮" then "上天" else s

theorem year :
    (stays.map Prod.snd).sum = 366 ∧
    stays.map Prod.fst ≠ (walk figureB).map Cell.palace ∧
    stays.map (fun x => align x.1) = (walk figureB).map Cell.palace := by decide

def dayNumber (offset : Nat) := offset % 9 + 1

theorem periodic (offset : Nat) : dayNumber (offset+9) = dayNumber offset ∧
    1 ≤ dayNumber offset ∧ dayNumber offset ≤ 9 := by unfold dayNumber; omega

def winds := [("南方","大弱風","心","脈"),("西南方","謀風","脾","肌"),
  ("西方","剛風","肺","皮膚"),("西北方","折風","小腸","手太陽脈"),
  ("北方","大剛風","腎","骨與肩背之膂筋"),("東北方","凶風","大腸","兩脇腋骨下及肢節"),
  ("東方","嬰兒風","肝","筋紐"),("東南方","弱風","胃","肌肉")]

theorem directions : (winds.map Prod.fst).Nodup ∧ (winds.map Prod.fst).drop 4 ++ (winds.map Prod.fst).take 4 =
    (walk figureB).filterMap Cell.direction := by decide

def windClass (home origin : Nat) : Option Bool :=
  if home = origin then some true else
  if (home+4)%8 = origin then some false else none

theorem contrast : windClass 0 0 = some true ∧ windClass 4 0 = some false ∧
    windClass 2 0 = none := by decide

def findings : List Finding := [
  { id := "LS77.boards"
    question := "两幅文字图按各自字段能复原九格，并识别镜像、缺格及错位吗？"
    evidence := [⟨"LS77", 2827, "合八風虛實邪正"⟩,
      ⟨"LS77", 2829, "立夏　巽　陰洛　│　夏至　離　上天　│　立秋　坤　玄委"⟩,
      ⟨"LS77", 2830, "春分　震　倉門　│　中央　　招搖　　│　秋分　兌　倉果"⟩,
      ⟨"LS77", 2831, "立春　艮　天留　│　冬至　坎　叶蟄　│　立冬　乾　新洛"⟩,
      ⟨"LS77", 2833, "立夏四　陰洛　東南方　│　夏至九　上天　南方　　│　立秋二　玄委　西南方"⟩,
      ⟨"LS77", 2834, "春分三　倉門　東方　　│　招搖　　中央　　　　　│　秋分七　倉果　西方"⟩,
      ⟨"LS77", 2835, "立春八　天留　東北方　│　冬至一　叶蟄　北方　　│　立冬六　新洛　西北方"⟩]
    premises := ["各按底本三行三列，图上南下北，左东右西。第一图用卦名，第二图用数字与方位。中央招摇不补卦或五。",
      "另从下中冬至起沿左下、左中、左上、上中、右上、右中、右下核对八个外围位置。"]
    result := "两图逐格宫名、节气相合。四角按左上、右上、左下、右下分别为四、二、八、六。八个明列数字合四十。两图各自拒绝左右镜像、删除中央和互换上行首两格。"
    status := .proved
    proofs := [``diagrams, ``mutations, ``missing_cell]
    data := Json.obj [("first",encode figureA),("second",encode figureB),("rimZeroBased",.array (rim.map Json.num))] },
  { id := "LS77.stays"
    question := "太一常居八宫与日游九日如何区分？图文宫名能否逐字相合？"
    evidence := [⟨"LS77", 2833, "立夏四　陰洛　東南方　│　夏至九　上天　南方　　│　立秋二　玄委　西南方"⟩,
      ⟨"LS77", 2834, "春分三　倉門　東方　　│　招搖　　中央　　　　　│　秋分七　倉果　西方"⟩,
      ⟨"LS77", 2835, "立春八　天留　東北方　│　冬至一　叶蟄　北方　　│　立冬六　新洛　西北方"⟩,
      ⟨"LS77", 2837, "太一常以冬至之日，居叶蟄之宮四十六日，明日居天留四十六日，明日居倉門四十六日，明日居陰洛四十五日，明日居天宮四十六日，明日居玄委四十六日，明日居倉果四十六日，明日居新洛四十五日，明日復居叶蟄之宮，曰冬至矣。太一日遊，以冬至之日，居叶蟄之宮，數所在日從一處，至九日，復反於一，常如是無已，終而復始。"⟩]
    premises := ["按每宫连续居日累加，回叶蛰日属下一周。先不改字，再仅对夏至一格试用天宫对应上天。日游按首日偏移零起，九日返一。"]
    result := "六段四十六日、两段四十五日合三百六十六日。正文第五站天宫与图上上天不同，单独取对应后八站同序。九日循环另计，不据此推定中央数字。"
    status := .refuted
    proofs := [``year, ``periodic]
    data := Json.obj [("stays",.rows (stays.map fun (p,d) =>
        .obj [("raw",.str p),("days",.num d),("candidate",.str (align p))])),
        ("total",.num (stays.map Prod.snd).sum),("daily",.array ((List.range 10).map (Json.num ∘ dayNumber)))] },
  { id := "LS77.winds"
    question := "仅凭来风方位能判虚实吗？"
    evidence := [⟨"LS77", 2833, "立夏四　陰洛　東南方　│　夏至九　上天　南方　　│　立秋二　玄委　西南方"⟩,
      ⟨"LS77", 2834, "春分三　倉門　東方　　│　招搖　　中央　　　　　│　秋分七　倉果　西方"⟩,
      ⟨"LS77", 2835, "立春八　天留　東北方　│　冬至一　叶蟄　北方　　│　立冬六　新洛　西北方"⟩,
      ⟨"LS77", 2838, "太一移日，天必應之以風雨，以其日風雨則吉，歲美民安少病矣。先之則多雨，後之則多旱。太一在冬至之日有變，占在君。太一在春分之日有變，占在相。太一在中宮之日有變，占在吏。太一在秋分之日有變，占在將。太一在夏至之日有變，占在百姓。所謂有變者，太一居五宮之日，病風折樹木，揚沙石，各以其所主，占貴賤。因視風所從來而占之，風從其所居之鄉來為實風，主生，長養萬物。從其衝後來為虛風，傷人者也，主殺，主害者，謹候虛風而避之，故聖人日避虛邪之道，如避矢石然，邪弗能害，此之謂也。"⟩,
      ⟨"LS77", 2839, "是故太一入徙立於中宮，乃朝八風，以占吉凶也。風從南方來，名曰大弱風，其傷人也，內舍於心，外在於脈，氣主熱。風從西南方來，名曰謀風，其傷人也，內舍於脾，外在於肌，其氣主為弱。風從西方來，名曰剛風，其傷人也，內舍於肺，外在於皮膚，其氣主為燥。風從西北方來，名曰折風，其傷人也，內舍於小腸，外在於手太陽脈，脈絕則溢，脈閉則結不通，善暴死。風從北方來，名曰大剛風，其傷人也，內舍於腎，外在於骨與肩背之膂筋，其氣主為寒也。風從東北方來，名曰凶風，其傷人也，內舍於大腸，外在於兩脇腋骨下及肢節。風從東方來，名曰嬰兒風，其傷人也，內舍於肝，外在於筋紐，其氣主為身濕。風從東南方來，名曰弱風，其傷人也，內舍於胃，外在肌肉，其氣主體重。此八風皆從其虛之鄉來，乃能病人，三虛相搏，則為暴病卒死，兩實一虛，病則為淋露寒熱。犯其雨濕之地，則為痿。故聖人避風，如避矢石焉。其有三虛而偏中於邪風，則為擊仆偏枯矣。"⟩]
    premises := ["八风按南方起的原序列内舍与外在，图按北方起对照。将冲后暂读作八方相距四位，限太一居外围一宫。",
      "同方取实、对向取虚，其他情况不补判断。中宫朝八风另述，致病仍有虚乡等条件。"]
    result := "八风顺次循环四位与图中方位相合。同一北来风，居北判实、居南判虚、居东未定。不能拿风名直接决定虚实或病已发生。"
    status := .refuted
    proofs := [``directions, ``contrast]
    data := Json.rows (winds.map fun (d,w,i,o) =>
      .obj [("direction",.str d),("wind",.str w),("inside",.str i),("outside",.str o)]) }]

end MedicalHarness.Studies.LS77
