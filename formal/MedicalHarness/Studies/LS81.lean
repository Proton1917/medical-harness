import MedicalHarness.Research

namespace MedicalHarness.Studies.LS81
open MedicalHarness.Research MedicalHarness.Export

/-- 本篇各处病名按原序。腋下另以不溃限定后条，关节泛例不补病名。 -/
def lesions := [("嗌中","猛疽"),("頸","夭疽"),("項","腦爍"),("肩及臑","疵癰"),
  ("腋下赤堅","米疽"),("堅而不潰","馬刀挾纓癭"),("胸","井疽"),("膺","甘疽"),
  ("脇","敗疵"),("股脛","股脛疽"),("尻","銳疽"),("股陰","赤施"),("膝","疵癰"),
  ("脛","兔齧"),("內踝","走緩"),("足上下","四淫"),("足傍","厲癰"),("足指","脫癰")]

theorem duplicate : lesions.length = 18 ∧
    (lesions.filter (·.2 == "疵癰")).map Prod.fst = ["肩及臑","膝"] ∧
    (lesions.map Prod.snd).eraseDups.length = 17 := by decide

theorem site_not_forced : ¬∃ f : String → String, ∀ s n, (s,n) ∈ lesions → f n = s := by
  rintro ⟨f,h⟩
  have a := h "肩及臑" "疵癰" (by decide)
  have b := h "膝" "疵癰" (by decide)
  exact (by decide : "肩及臑" ≠ "膝") (a.symm.trans b)

structure Stage where
  pus : Prop
  drained : Prop
  tendon : Prop
  bone : Prop
  marrow : Prop

def Progression (s : Stage) :=
  (s.pus ∧ ¬s.drained → s.tendon) ∧ (s.tendon → s.bone) ∧ (s.bone → s.marrow)

theorem early : Progression ⟨True, True, False, False, False⟩ := by simp [Progression]
theorem late : Progression ⟨True, False, True, True, True⟩ := by simp [Progression]

theorem retained {s : Stage} (h : Progression s) (p : s.pus) (d : ¬s.drained) : s.marrow :=
  h.2.2 (h.2.1 (h.1 ⟨p,d⟩))

/-- 只抽取篇末可相互区分的几项。骨髓受累是将“陷骨髓”与“筋髓枯”联系的额外读法。 -/
structure Signs where
  pus : Prop
  affected : Prop
  visceralInjury : Prop
  deep : Prop
  visceraLinked : Prop
  depleted : Prop
  thin : Prop
  hard : Prop

def Yong (s : Signs) := s.pus ∧ ¬s.affected ∧ ¬s.visceralInjury ∧ s.thin
def Ju (s : Signs) := s.deep ∧ s.affected ∧ s.visceraLinked ∧ s.depleted ∧ s.hard

theorem both_models :
    Yong ⟨True,False,False,False,False,False,True,False⟩ ∧
    Ju ⟨True,True,True,True,True,True,False,True⟩ := by simp [Yong, Ju]

theorem same_phase {x : Signs} (a : Yong x) (b : Ju x) : False := a.2.1 b.2.1

def findings : List Finding := [
  { id := "LS81.site"
    question := "疵痈一名能唯一确定部位和局部描述吗？"
    evidence := [⟨"LS81", 2870, "黃帝曰：願盡聞癰疽之形，與忌日名。歧伯曰：癰發於嗌中，名曰猛疽。猛疽不治，化為膿，膿不寫，塞咽，半日死。其化為膿者，寫則合豕膏，冷食，三日而已。發於頸，名曰夭疽，其癰大以赤黑，不急治，則熱氣下入淵腋，前傷任脈，內薰肝肺，薰肝肺，十餘日而死矣。陽留大發，消腦留項，名曰腦爍，其色不樂，項痛而如刺以鍼，煩心者，死不可治。發於肩及臑，名曰疵癰，其狀赤黑，急治之，此令人汗出至足，不害五藏，癰發四五日，逞焫之。發於腋下赤堅者，名曰米疽，治之以砭石，欲細而長，疏砭之，塗已豕膏，六日已，勿裹之。其癰堅而不潰者，為馬刀挾纓癭，急治之。發於胸，名曰井疽，其狀如大豆，三四日起，不早治，下入腹，不治，七日死矣。發於膺，名曰甘疽，色青，其狀如穀實𦸈𧁾，常苦寒熱，急治之，去其寒熱，十歲死，死後出膿。發於脇，名曰敗疵，敗疵者，女子之病也，灸之，其病大癰膿，治之，其中乃有生肉，大如赤小豆，剉䔖𧄍草根各一升，以水一斗六升煮之，竭為取三升，則強飲厚衣，坐於釜上令汗出至足，已。發於股脛，名曰股脛疽，其狀不甚，變而癰膿搏骨，不急治，三十日死矣。發於尻，名曰銳疽，其狀赤堅大，急治之，不治，三十日死矣。發於股陰，名曰赤施，不急治，六十日死，在兩股之內，不治，十日而當死，發於膝，名曰疵癰，其狀大，癰色不變，寒熱，如堅石，勿石，石之者死。須其柔，乃石之者，生。諸癰疽之發於節而相應者，不可治也，發於陽者，百日死，發於陰者，三十日死。發於脛，名曰兔齧，其狀赤至骨，急治之，不治害人也。發於內踝，名曰走緩，其狀癰也，色不變，數石其輸，而止其寒熱，不死。發於足上下，名曰四淫，其狀大癰，急治之，百日死。發於足傍，名曰厲癰，其狀不大，初如小指發，急治之，去其黑者，不消輒益，不治，百日死。發於足指，名脫癰，其狀赤黑，死不治，不赤黑，不死，不衰，急斬之，不則死矣。"⟩]
    premises := ["以明列名称及所在部位或限定词逐项登记。腋下坚而不溃另录，未列专名的发于节者不补造名称。"]
    result := "十八项中十七个不同名。肩及臑一条状赤黑，膝一条色不变且有坚、柔的阶段区别。两处同名，不能据名唯一取部位。"
    status := .refuted
    proofs := [``duplicate, ``site_not_forced]
    data := Json.rows (lesions.map fun (s,n) => .obj [("siteOrCondition",.str s),("raw",.str n)]) },
  { id := "LS81.progress"
    question := "化脓本身能否推出筋烂、骨伤、髓消？"
    evidence := [⟨"LS81", 2869, "寒邪客經絡之中，則血泣，血泣則不通，不通則衛氣歸之，不得復反，故癰腫寒氣化為熱，熱勝則腐肉，肉腐則為膿，膿不寫則爛筋，筋爛則傷骨，骨傷則髓消"⟩]
    premises := ["只取化脓以后的三次推移，后件指后续阶段。脓不泻为推进条件，未记泻否不按未泻处理。"]
    result := "有脓且不泻可沿链推及髓消。另有有脓已泻而无三项后果的模型，不能删去不泻。"
    status := .refuted
    proofs := [``early, ``late, ``retained]
    data := Json.strings ["脓不泻","筋烂","骨伤","髓消"] },
  { id := "LS81.distinguish"
    question := "篇末痈与疽在同一时点能否同时满足所列区别条件？"
    evidence := [⟨"LS81", 2871, "黃帝曰：夫子言癰疽，何以別之，歧伯曰：營衛稽留於經脈之中，則血泣而不行，不行則衛氣從之而不通，壅遏而不得行，故熱。大熱不止，熱勝，則肉腐，肉腐則為膿，然不能陷骨髓，不為燋枯，五藏不為傷，故命曰癰。黃帝曰：何謂疽。歧伯曰：熱氣淳盛，下陷肌膚，筋髓枯，內連五藏，血氣竭，當其癰下，筋骨良肉皆無餘，故命曰疽。疽者，上之皮大以堅，上如牛領之皮，癰者，其皮上薄以澤，此其候也。"⟩]
    premises := ["痈取脓成而未陷骨髓、五脏不伤、皮薄泽。疽取下陷、筋髓枯、内连五脏、血气竭及皮大坚。",
      "暂将筋髓枯视为已累及骨髓。内连与受伤分列，前段髓消不直接认作筋髓枯。"]
    result := "两个情形分别可满足。取骨髓受累这一对应后，同一病灶同一阶段不能兼具两组条件。仅凭化脓不能决定属于哪一组。"
    status := .proved
    proofs := [``both_models, ``same_phase]
    data := Json.strings ["痈","疽","同一病灶同一阶段"] }]

end MedicalHarness.Studies.LS81
