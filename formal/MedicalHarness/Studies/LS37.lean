import MedicalHarness.Research

namespace MedicalHarness.Studies.LS37
open MedicalHarness.Research MedicalHarness.Export

/-- 依经文次序，月、地支、左侧、阳经、经名。 -/
def months : List (Nat × String × Bool × Bool × String) :=
  [(1,"寅",true,true,"少陽"), (6,"未",false,true,"少陽"),
   (2,"卯",true,true,"太陽"), (5,"午",false,true,"太陽"),
   (3,"辰",true,true,"陽明"), (4,"巳",false,true,"陽明"),
   (7,"申",false,false,"少陰"), (12,"丑",true,false,"少陰"),
   (8,"酉",false,false,"太陰"), (11,"子",true,false,"太陰"),
   (9,"戌",false,false,"厥陰"), (10,"亥",true,false,"厥陰")]

def days : List (String × String × String) :=
  [("甲","左","少陽"),("己","右","少陽"),("乙","左","太陽"),("戊","右","太陽"),
   ("丙","左","陽明"),("丁","右","陽明"),("庚","右","少陰"),("癸","左","少陰"),
   ("辛","右","太陰"),("壬","左","太陰")]

def FootBan (m : Nat) (left yang : Bool) :=
  1 ≤ m ∧ m ≤ 12 ∧ left = decide (m ≤ 3 ∨ 10 ≤ m) ∧ yang = decide (m ≤ 6)

instance (m : Nat) (l y : Bool) : Decidable (FootBan m l y) := by
  unfold FootBan
  infer_instance

theorem covered : months.length = 12 ∧ (months.map Prod.fst).Nodup ∧
    months.all (fun (m,_,l,y,_) => decide (FootBan m l y)) ∧
    days.length = 10 ∧ (days.map Prod.fst).Nodup ∧
    days.all (fun (_,_,n) => n != "厥陰") := by decide

theorem boundary : FootBan 3 true true ∧ ¬FootBan 3 false true ∧
    ¬FootBan 4 true true ∧ FootBan 4 false true ∧ ¬FootBan 7 false true ∧
    FootBan 7 false false := by decide

theorem unique {i : Nat} {l y l' y' : Bool} (a : FootBan i l y)
    (b : FootBan i l' y') : l = l' ∧ y = y' :=
  ⟨a.2.2.1.trans b.2.2.1.symm, a.2.2.2.trans b.2.2.2.symm⟩

def Profiles (slim strong agile heavy quick deep : Prop) :=
  (slim → quick) ∧ (strong ∧ agile → quick) ∧ (strong ∧ heavy → deep)

theorem profile_examples :
    Profiles True False False False True False ∧
    Profiles False True True False True False ∧
    Profiles False True False True False True := by simp [Profiles]

def organs := [("鼻","肺","喘息鼻張"),("目","肝","眥青"),("口脣","脾","脣黃"),
  ("舌","心","舌卷短，顴赤"),("耳","腎","顴與顏黑")]

theorem different_fields : (organs.map Prod.fst).Nodup ∧
    ("耳","腎","顴與顏黑") ∈ organs ∧ ("舌","心","舌卷短，顴赤") ∈ organs := by decide

def jet (fullYin longYang shoot : Prop) := (fullYin → shoot) ∧ (longYang → ¬shoot)

theorem two_flows : jet True False True ∧ jet False True False := by simp [jet]

theorem mixed_conditions {x y z : Prop} (h : jet x y z) (a : x) (b : y) : False :=
  h.2 b (h.1 a)

def findings : List Finding := [
  { id := "LS37.month"
    question := "足经逐月所主与四段无刺之侧和阴阳相合吗？"
    evidence := [⟨"LS37", 2537, "黃帝曰：余聞天為陽，地為陰，日為陽，月為陰，其合之於人，奈何。歧伯曰：腰以上為天，腰以下為地，故天為陽，地為陰。故足之十二經脈以應十二月，月生於水，故在下者為陰。手之十指，以應十日，日主火，故在上者為陽。"⟩,
      ⟨"LS37", 2538, "黃帝曰：合之於脈，奈何。歧伯曰：寅者，正月之生陽也，主左足之少陽。未者，六月，主右足之少陽。卯者，二月，主左足之太陽。午者，五月，主右足之太陽。辰者，三月，主左足之陽明。巳者，四月，主右足之陽明，此兩陽合於前，故曰陽明。申者，七月之生陰也，主右足之少陰。丑者，十二月，主左足之少陰。酉者，八月，主右足之太陰。子者，十一月，主左足之太陰。戌者，九月，主右足之厥陰。亥者，十月，主左足之厥陰，此兩陰交盡，故曰厥陰。"⟩,
      ⟨"LS37", 2539, "甲主左手之少陽，己主右手之少陽，乙主左手之太陽，戊主右手之太陽，丙主左手之陽明，丁主右手之陽明，此兩火并合，故為陽明。庚主右手之少陰，癸主左手之少陰，辛主右手之太陰，壬主左手之太陰。"⟩,
      ⟨"LS37", 2541, "黃帝曰：以治奈何。歧伯曰：正月二月三月，人氣在左，無刺左足之陽。四月五月六月，人氣在右，無刺右足之陽。七月八月九月，人氣在右，無刺右足之陰。十月十一月十二月，人氣在左，無刺左足之陰。黃帝曰：五行以東方甲乙木王春，春者，蒼色，主肝，肝者，足厥陰也。今乃以甲為左手之少陽，不合於數，何也。歧伯曰：此天地之陰陽也，非四時五行之以次行也。且夫陰陽者，有名而無形，故數之可十，推之可百，數之可千，推之可萬，此之謂也。"⟩]
    premises := ["逐月所主按原序保留。无刺限定整侧足经的阴阳类，月表仅检查所列经落在该类内。十日另配手，甲不改按五行类推。"]
    result := "十二月逐条满足对应禁令的侧别与阴阳类，任一月命中的这两项唯一。三月换四月侧别变，六月换七月阴阳变。十日表无手厥阴项。"
    status := .proved
    proofs := [``covered, ``boundary, ``unique]
    data := Json.obj [("months",.rows (months.map fun (m,s,l,y,n) =>
        .obj [("month",.num m),("branch",.str s),("left",.flag l),("yang",.flag y),("name",.str n)])),
        ("days",.rows (days.map fun (s,l,n) => .strings [s,l,n]))] },
  { id := "LS37.profiles"
    question := "浅而疾能唯一倒推瘦人吗？"
    evidence := [⟨"LS37", 2520, "黃帝曰：願聞人之白黑肥瘦小長，各有數乎。歧伯曰：年質壯大，血氣充盈，膚革堅固，因加以邪，刺此者，深而留之，此肥人也。廣肩，腋項肉薄，皮厚而黑色，脣臨臨然，其血黑以濁，其氣濇以遲，其為人也，貪於取與。刺此者，深而留之，多益其數也。黃帝曰：刺瘦人奈何。歧伯曰：瘦人者，皮薄色少，肉廉廉然，薄脣輕言，其血清氣滑，易脫於氣，易損於血，刺此者，淺而疾之。黃帝曰：刺常人奈何。歧伯曰：視其白黑，各為調之，其端正敦厚者，其血氣和調，刺此者，無失常數也。黃帝曰：刺壯士真骨者，奈何。歧伯曰：刺壯士真骨，堅肉緩節監監然，此人重則氣濇血濁，刺此者，深而留之，多益其數。勁則氣滑血清，刺此者，淺而疾之。黃帝曰：刺嬰兒奈何。歧伯曰：嬰兒者，其肉脆，血少氣弱，刺此者，以毫鍼，淺刺而疾發鍼，日再可也。"⟩,
      ⟨"LS37", 2533, "清者其氣滑，濁者其氣濇，此氣之常也。"⟩]
    premises := ["瘦人取皮薄等限定的整体描述，壮士真骨另分重与劲。气清浊的常例不代替人群判断。"]
    result := "瘦人与壮士劲者同见浅疾，壮士重者则另见深留。单凭相同处置不能合并人群。"
    status := .refuted
    proofs := [``profile_examples]
    data := Json.strings ["瘦人","壮士劲","壮士重"] },
  { id := "LS37.blood"
    question := "血络出血射与不射的两组条件可无条件叠用吗？"
    evidence := [⟨"LS37", 2515, "黃帝曰：願聞五官。歧伯曰：鼻者，肺之官也。目者，肝之官也。口脣者，脾之官也。舌者，心之官也。耳者，腎之官也。黃帝曰：以官何候。歧伯曰：以候五藏。故肺病者，喘息鼻張。肝病者，眥青。脾病者，脣黃。心病者，舌卷短，顴赤。腎病者，顴與顏黑。黃帝曰：五脈安出，五色安見，其常色殆者何如。歧伯曰：五官不辨，闕庭不張，小其明堂，蕃蔽不見，又埤其墻，墻下無基，垂角去外，如是者，雖平常殆，況加病哉。黃帝曰：五色之見於明堂，以觀五藏之氣，左右高下，各有形乎。歧伯曰：五藏之在中也，各以次舍左右上下，各如其度也。"⟩,
      ⟨"LS37", 2525, "黃帝曰：願聞其奇邪而不在經者。歧伯曰：血絡是也。黃帝曰：刺血絡而仆者，何也。血出而射者，何也。血少黑而濁者，何也。血出清而半為汁者，何也。發鍼而腫者，何也。血出若多若少而面色蒼蒼者，何也。發鍼而面色不變而煩悗者，何也。多出血而不動搖者，何也。願聞其故。"⟩,
      ⟨"LS37", 2526, "歧伯曰：脈氣盛而血虛者，刺之則脫氣，脫氣則仆。血氣俱盛而陰氣多者，其血滑，刺之則射。陽氣畜積，久留而不寫者，血黑以濁，故不能射。新飲而液滲於絡，而未合和於血也，故血出而汁別焉。其不新飲者，身中有水，久則為腫。陰氣積於陽，其氣因於絡，故刺之血未出而氣先行，故腫。陰陽之氣，其新相得而未和合，因而寫之，則陰陽俱脫，表裏相離，故脫色而蒼蒼然。刺之血出多，色不變而煩悗者，刺絡而虛經，虛經之屬於陰者。陰脫故煩悶。陰陽相得而合為痹者，此為內溢於經，外注於絡，如是者，陰陽俱有餘，雖多出血而弗能虛也。"⟩,
      ⟨"LS37", 2532, "胃之清氣，上出於口，肺之濁氣，下注於經，內積於海。"⟩]
    premises := ["五官与病候分列，耳对应肾不等于黑见于耳。血络论取同一次施刺，血气俱盛而阴气多与阳气蓄积久留不泻分别作触发条件。气浊不自动当作血黑浊。"]
    result := "两组条件各有实例，在同一次操作上另加二者并存会同时要求射与不射。此冲突依赖共时及同一事件。"
    status := .conflict
    proofs := [``different_fields, ``two_flows, ``mixed_conditions]
    data := Json.rows (organs.map fun (a,b,c) => .strings [a,b,c]) }]

end MedicalHarness.Studies.LS37
