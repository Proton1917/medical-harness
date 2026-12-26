import MedicalHarness.Research

namespace MedicalHarness.Studies.LS08
open MedicalHarness.Research MedicalHarness.Export

def houses : List (String × String × String) :=
  [("肝","血","魂"), ("脾","榮","意"), ("心","脈","神"), ("肺","氣","魄"), ("腎","精","志")]

def wounds : List (String × String × String) :=
  [("心","怵惕思慮","神"), ("脾","憂愁而不解","意"), ("肝","悲哀動中","魂"),
   ("肺","喜樂無極","魄"), ("腎","盛恕而不止","志")]

theorem correspondence :
    (wounds.map Prod.fst).Nodup ∧ (houses.map Prod.fst).Nodup ∧
    wounds.all (fun (o,_,a) => houses.any fun (p,_,b) => o == p && a == b) ∧
    houses.all (fun (o,_,a) => wounds.any fun (p,_,b) => o == p && a == b) := by decide

def Worry (grief persists injury confusion : Prop) :=
  (grief ∧ persists → injury) ∧ (injury → confusion)

theorem duration : Worry True True True True ∧ Worry True False False False ∧
    Worry True False True True := by simp [Worry]

theorem forward {g p i c : Prop} (rule : Worry g p i c) (both : g ∧ p) : c :=
  rule.2 (rule.1 both)

/-- 以首病位置和两次处置时刻编码顺序，不断言处置已发生。 -/
def Order (yinFirst : Bool) (yin yang : Nat) : Prop :=
  if yinFirst then yin < yang else yang < yin

theorem orders : Order true 1 2 ∧ Order false 2 1 := by simp [Order]

theorem reverse (i j : Nat) : Order true i j → ¬Order false i j := by
  simp [Order]
  omega

def paired (limit neck wrist : Nat) := limit ≤ neck ∧ limit ≤ wrist

theorem nested (n w : Nat) (high : paired 4 n w) : paired 3 n w := by
  unfold paired at *
  omega

theorem edge : paired 4 4 4 ∧ paired 3 3 4 ∧ ¬paired 4 3 4 ∧ ¬paired 3 4 2 := by
  simp [paired]

def findings : List Finding := [
  { id := "LS08.hurt"
    question := "所藏、所舍和受伤对象如何对应，忧愁本身能决定伤意吗？"
    evidence := [⟨"LS08", 2215, "心怵惕思慮，則傷神，神傷則恐懼自失，破䐃脫肉，毛悴色夭，死於冬。脾憂愁而不解，則傷意，意傷則悗亂，四支不舉，毛悴色夭，死於春。肝悲哀動中，則傷魂，魂傷則狂忘不精。不精則不正，當人陰縮而攣筋，兩脇骨不舉，毛悴色夭，死於秋。肺喜樂無極，則傷魄，魄傷則狂，狂者意不存人，皮革焦，毛悴色夭，死於夏。腎盛恕而不止，則傷志，志傷則喜忘，其前言腰脊不可以俛仰屈伸，毛卒色夭，死於季夏。恐懼而不解，則傷精，精傷則骨痠痿厥，精時自下。是故五藏，主藏精者也，不可傷，傷則失守而陰虛，陰虛則無氣，無氣則死矣。是故用鍼者，察觀病人之態，以知精神魂魄之存亡，得失之意，五者以傷，鍼不可以治之也。"⟩,
      ⟨"LS08", 2216, "肝藏血，血舍魂，肝氣虛則恐，實則怒，脾藏榮，榮舍意，脾氣虛則四肢不用，五藏不安，實則腹脹經溲不利。心藏脈，脈舍神，心氣虛則悲，實則笑不休。肺藏氣，氣舍魄，肺氣虛則鼻塞不利少氣，實則喘喝胸盈仰息。腎藏精，精舍志，腎氣虛則厥，實則脹，五藏不安。必審五藏之病形，以知其氣之虛實，謹而調之也。"⟩]
    premises := ["按脏名对齐五项。保留原词盛恕，不改作盛怒。",
      "脾例取忧愁且不解足以伤意，伤意足以悗乱。所舍关系本身不作伤害前提。"]
    result := "五项的所舍与相应受伤对象一致。忧愁不解可推伤意及悗乱，缺少持续条件时伤与不伤都有模型。"
    status := .insufficient
    proofs := [``correspondence, ``duration, ``forward]
    data := Json.obj [("houses",.rows (houses.map fun (o,h,s) => .strings [o,h,s])),
      ("wounds",.rows (wounds.map fun (o,c,s) => .strings [o,c,s]))] },
  { id := "LS08.first"
    question := "改变先起病一方能否沿用相同处置日序？"
    evidence := [⟨"LS08", 2226, "病先起陰者，先治其陰，而後治其陽，病先起陽者，先治其陽，而後治其陰。"⟩]
    premises := ["先后解释为严格先于，仅记录要求的日序。两组各有相容安排。"]
    result := "若阴先治取第一日、阳第二日，阳先起病例要求相反。任意一对固定时刻不能兼容两者。"
    status := .refuted
    proofs := [``orders, ``reverse]
    data := Json.strings ["阴先阳后","阳先阴后"] },
  { id := "LS08.level"
    question := "终始的三倍和四倍两组俱盛条件互推吗？"
    evidence := [⟨"LS08", 2221, "人迎與太陰脈口俱盛四倍以上，命曰關格"⟩,
      ⟨"LS08", 2221, "人迎與脈口俱盛三倍以上，命曰陰陽俱溢"⟩]
    premises := ["暂将两处脉口对应，以上含本数，取整数倍，只比较触发条件。"]
    result := "四倍组蕴含三倍组。人迎三倍、脉口四倍不能逆推，两处一高一低也不能只看较高值。"
    status := .refuted
    proofs := [``edge, ``nested]
    data := Json.strings ["关格","阴阳俱溢"] }]

end MedicalHarness.Studies.LS08
