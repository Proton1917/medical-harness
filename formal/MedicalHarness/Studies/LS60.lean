import MedicalHarness.Research

namespace MedicalHarness.Studies.LS60
open MedicalHarness.Research MedicalHarness.Export

def flavors := [("酸","筋","癃"),("鹹","血","渴"),("辛","氣","洞心"),("苦","骨","變嘔"),("甘","肉","悗心")]

/-- 对任取一行，只把这味的摄入和多食作为各自前提，所走与病候各自为结果。 -/
def Law (ate much goes sign : Prop) :=
  (much → ate) ∧ (ate → goes) ∧ (much → sign)

theorem cases_ok :
    Law True True True True ∧ Law True False True False ∧ Law False False False True ∧
    Law True False True True := by simp [Law]

theorem combined {a m g s : Prop} (rules : Law a m g s) (h : m) : g ∧ s :=
  ⟨rules.2.1 (rules.1 h),rules.2.2 h⟩

theorem no_equivalence : ¬∀ a m g s, Law a m g s → (g ↔ s) := by
  intro all
  exact (all True False True False cases_ok.2.1).mp trivial

theorem register : (flavors.map Prod.fst).Nodup ∧ flavors.length = 5 ∧
    (flavors.map (·.2.1)).Nodup ∧ (flavors.map (·.2.2)).Nodup := by decide

def losses := ["形肉已奪","大奪血之後","大汗出之後","大泄之後","新產及大血"]
def Ban (cases : List String) := ∃ x, x ∈ cases ∧ x ∈ losses

theorem rule {x : String} (h : x ∈ losses) : Ban [x] := ⟨x,by simp,h⟩

theorem before_after : Ban ["大汗出之後"] ∧ ¬Ban ["汗出"] := by
  exact ⟨rule (by decide), by simp [Ban,losses]⟩

def beats (outgoing incoming : Nat) := 2*outgoing + 2*incoming

theorem matching (n : Nat) : beats n n = 4*n := by unfold beats; omega

theorem half_breath (n : Nat) : beats (n+1) n ≠ 4*n := by unfold beats; omega

def findings : List Finding := [
  { id := "LS60.flavors"
    question := "五味之所走与多食所致的病候能直接互推吗？"
    evidence := [⟨"LS60", 2701, "黃帝問於少俞曰：五味入於口也，各有所走，各有所病。酸走筋，多食之，令人癃。鹹走血，多食之，令人渴。辛走氣，多食之，令人洞心。苦走骨，多食之，令人變嘔。甘走肉，多食之，令人悗心。余知其然也，不知其何由，願聞其故。"⟩,
      ⟨"LS60", 2702, "少俞答曰：酸入於胃，其氣澀以收，上之兩焦，弗能出入也，不出即留於胃中，胃中和溫，則下注膀胱，膀胱之胞薄以懦，得酸則縮綣，約而不通，水道不行，故癃。陰者，積筋之所終也，故酸入而走筋矣。"⟩,
      ⟨"LS60", 2703, "黃帝曰：鹹走血，多食之，令人渴，何也。少俞曰：鹹入於胃，其氣上走中焦，注於脈，則血氣走之，血與鹹相得，則凝，凝則胃中汁注之，注之則胃中竭，竭則咽路焦，故舌本乾而善渴。血脈者，中焦之道也，故鹹入而走血矣。"⟩,
      ⟨"LS60", 2704, "黃帝曰：辛走氣，多食之，令人洞心，何也。少俞曰：辛入於胃，其氣走於上焦，上焦者，受氣而營諸陽者也，薑韭之氣薰之，營衛之氣，不時受之，久留心下，故洞心。辛與氣俱行，故辛入而與汗俱出。"⟩,
      ⟨"LS60", 2705, "黃帝曰：苦走骨，多食之，令人變嘔，何也。少俞曰：苦入於胃，五穀之氣，皆不能勝苦，苦入下脘，三焦之道，皆閉而不通，故變嘔。齒者，骨之所終也，故苦入而走骨，故入而復出知其走骨也。"⟩,
      ⟨"LS60", 2706, "黃帝曰：甘走肉，多食之，令人悗心，何也。少俞曰：甘入於胃，其氣弱小，不能上至於上焦，而與穀留於胃中者，令人柔潤者也，胃柔則緩，緩則蠱動，蠱動則令人悗心。其氣外通於肉，故甘走肉。"⟩]
    premises := ["黄帝列出既知之说，少俞逐条答其故。答中省略多食的致病解释暂承问句范围。",
      "每味按摄入推所走、多食推相应病候，多食蕴含摄入。不假定病候只由该味引发。"]
    result := "多食可同时得到两项。普通摄入而无该病候、未摄入却有该病候都是相容模型，故不能互推。"
    status := .refuted
    proofs := [``cases_ok, ``combined, ``no_equivalence, ``register]
    data := Json.rows (flavors.map fun (t,d,s) =>
      .obj [("raw",.str t),("destination",.str d),("afterExcess",.str s)]) },
  { id := "LS60.loss"
    question := "只记汗出就能按五夺触发不可泻吗？"
    evidence := [⟨"LS60", 2681, "腹脹身熱脈大，是一逆也。"⟩,
      ⟨"LS60", 2686, "黃帝問於歧伯曰：余聞刺有五禁，何謂五禁。歧伯曰：禁其不可刺也。黃帝曰：余聞刺有五奪。歧伯曰：無寫其不可奪者也。黃帝曰：余聞刺有五過。歧伯曰：補寫無過其度。黃帝曰：余聞刺有五逆。歧伯曰：病與脈相逆，命曰五逆。黃帝曰：余聞刺有九宜。歧伯曰：明知九鍼之論，是謂九宜。"⟩,
      ⟨"LS60", 2688, "黃帝曰：何謂五奪。歧伯曰：形肉已奪，是一奪也。大奪血之後，是二奪也。大汗出之後，是三奪也。大泄之後，是四奪也。新產及大血，是五奪也，此皆不可寫。"⟩,
      ⟨"LS60", 2689, "熱病脈靜，汗已出，脈盛躁，是一逆也。"⟩]
    premises := ["五夺五个触发项限于不可泻，不把玉版或五禁的五逆条当五夺。汗出与大汗出之后保留程度和时序。"]
    result := "五夺任一条均能触发本表禁令。只记汗出不具第三项的程度与先后，不能据此表触发，也不据此许可。"
    status := .refuted
    proofs := [``rule, ``before_after]
    data := Json.strings losses },
  { id := "LS60.breath"
    question := "动输的一呼一吸能在任意呼吸记录中直接换算成四动吗？"
    evidence := [⟨"LS60", 2694, "故人一呼，脈再動，一吸，脈亦再動，呼吸不已，故動而不止。"⟩]
    premises := ["一呼二动、一吸二动，按完整次数相加。只核算脉动，不换算气行距离。"]
    result := "完整配对时每息四动。多一呼而吸数未变则多两动，不能把半息略去。"
    status := .refuted
    proofs := [``matching, ``half_breath]
    data := Json.obj [("paired",.num (beats 1 1)),("extraExhale",.num (beats 2 1))] }]

end MedicalHarness.Studies.LS60
