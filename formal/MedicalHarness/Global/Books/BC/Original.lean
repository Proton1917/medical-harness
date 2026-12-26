import MedicalHarness.Studies.BC001
import MedicalHarness.Studies.BC216

/-! 序录的词界和服药顺序，久服句的共同主语。
按字面合记不意味着是否可拆已由本地标点唯一决定。 -/
namespace MedicalHarness.Global.Books.BC.Original
open MedicalHarness.Studies MedicalHarness.Studies.BCCore

def phrases := [("大腹","水腫"),("腸澼","下利"),("鬼疰","喉痹"),("血閉","陰蝕"),("白堊","冬灰")]

def members (split : Bool) (p : String × String) :=
  if split then [p.1,p.2] else [p.1 ++ p.2]

def examples := (BC000.rules.filter (·.1 == 17)).map (·.2.2.2)

set_option maxRecDepth 5000 in
theorem evidence :
    "大腹水腫" ∈ examples ∧ "腸澼下利" ∈ examples ∧ "鬼疰喉痹" ∈ examples ∧
    "女子帶下、崩中、血閉陰蝕" ∈ examples ∧ BC000.slots[324]? = some "白堊" ∧
    BC000.slots[325]? = some "冬灰" ∧
    has BC216.rows ⟨216,.main,"石硫黃",.uncertain,"","","主益肝明月"⟩ = true := by decide

theorem boundaries (pair : String × String) (h : pair ∈ phrases) :
    String.join (members false pair) = String.join (members true pair) ∧
    (members false pair).length = 1 ∧ (members true pair).length = 2 ∧
    ∀ t ∈ members true pair, t ∉ members false pair := by
  simp only [phrases,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- 两处证据共享一个合读命题，翻倍引文不增加满足条件。 -/
theorem paired_sources (p : String × String) (holds : String → Prop) :
    (∀ t ∈ members false p ++ members false p, holds t) ↔ holds (p.1 ++ p.2) := by
  simp [members]

def herbal := [BC001.rows[5],BC001.rows[7]]

theorem shared_context :
    has herbal ⟨6,.context,"乾地黃",.effect,"久服","","輕身"⟩ = true ∧
    has herbal ⟨6,.context,"乾地黃",.effect,"久服","","不老"⟩ = true ∧
    has herbal ⟨8,.context,"菟絲子",.effect,"久服","明","目"⟩ = true ∧
    has herbal ⟨8,.context,"菟絲子",.effect,"久服","","輕身"⟩ = true ∧
    has herbal ⟨8,.context,"菟絲子",.effect,"久服","延","年"⟩ = true := by decide

/-- 采用读法可以回接主药，候选读法接生者或汁。同一句不能按功效任意换主语。 -/
def owner (main nearby : String) (pickMain : Bool) := if pickMain then main else nearby

def reports (main nearby : String) (terms : List String) (pickMain long : Bool) :=
  if long then terms.map fun t => (owner main nearby pickMain,t) else []

theorem attribution (main nearby : String) (terms : List String) (pickMain long : Bool)
    (drug term : String) :
    (drug,term) ∈ reports main nearby terms pickMain long ↔
      long = true ∧ drug = owner main nearby pickMain ∧ term ∈ terms := by
  cases long <;> simp [reports] <;> grind

theorem cannot_mix {a b x y t u : String} {terms : List String} {choice long : Bool}
    (hx : (x,t) ∈ reports a b terms choice long) (hy : (y,u) ∈ reports a b terms choice long) :
    x = y :=
  ((attribution _ _ _ _ _ _ _).mp hx).2.1.trans ((attribution _ _ _ _ _ _ _).mp hy).2.1.symm

theorem time_source :
    ((BC000.rules.filter (·.1 == 16)).map fun r => (r.2.2.1,r.2.2.2)) =
    [("病在胸膈以上者","先食後服藥"), ("病在心腹以下者","先服藥而後食"),
     ("病在四肢、血脈者","宜空腹而在旦"), ("病在骨髓者","宜飽滿而在夜")] := by decide

/-- 若另要求同一次服药及同一餐同时遵守两项先后建议，两种病位前件同时成立才冲突。
不对病位本身作互斥假设。 -/
theorem order_iff (upper lower : Bool) :
    (∃ meal dose : Nat, (upper = true → meal < dose) ∧ (lower = true → dose < meal)) ↔
    ¬(upper = true ∧ lower = true) := by
  constructor
  · rintro ⟨meal,dose,h,k⟩ ⟨u,l⟩
    exact Nat.lt_asymm (h u) (k l)
  · intro h
    cases upper <;> cases lower
    · exact ⟨0,0,by simp⟩
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
    · exact False.elim (h ⟨rfl,rfl⟩)

end MedicalHarness.Global.Books.BC.Original
