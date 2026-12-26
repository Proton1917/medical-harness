import MedicalHarness.Research
import MedicalHarness.Studies.SW03
import MedicalHarness.Studies.WB00B
import MedicalHarness.Studies.SW05

namespace MedicalHarness.Studies.X05
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
open SW03

def linked (c : Course) := ∀ t, c.warm t → c.illWarm t

theorem calendar :
    SW02.sample.atTime 2 = .winter ∧ SW02.sample.atTime 3 = .spring :=
  ⟨rfl,(SW05.winterSpring (t:=2) SW02.coherent rfl).1⟩

def keeper : Course := ⟨fun _ => False, (· = 0), fun _ => False, fun _ => False⟩

theorem separate_people :
    (Seasons staggered ∧ linked staggered ∧ staggered.cold 0) ∧
    (Seasons keeper ∧ linked keeper ∧ keeper.stored 0) :=
  ⟨⟨anotherYear.1,anotherYear.2.2.2,anotherYear.2.1⟩,
    ⟨⟨fun _ h => h.elim,fun _ _ => id⟩,fun _ h => h,rfl⟩⟩

theorem transfer {c : Course} (r : Seasons c) (l : linked c) (w : Nat) :
    WB00B.Literal (c.cold w) (c.stored w) (c.illWarm (w+1)) :=
  ⟨fun h => l _ (r.1 _ h), r.2 w⟩

theorem aligned {c d : Course} {w v : Nat} (r : Seasons c) (samePerson : c = d)
    (sameWinter : w = v) (a : c.cold w) (b : d.stored v) (l : linked c) : False := by
  subst d v
  exact WB00B.conflict (transfer r l w) a b

/-- 吴氏“惟藏精者足以避之”试作例外，不改经文。 -/
def qualified (c : Course) :=
  (∀ w, c.cold w → ¬c.stored w → c.warm (w+1)) ∧
  (∀ w, c.stored w → ¬c.illWarm (w+1))

theorem transfer_exception {c : Course} (r : qualified c) (l : linked c) (w : Nat) :
    WB00B.ExceptionReading (c.cold w) (c.stored w) (c.illWarm (w+1)) :=
  ⟨fun h k => l _ (r.1 _ h k),r.2 w⟩

def both : Course := { keeper with cold := (· = 0) }

theorem exemption :
    qualified both ∧ linked both ∧ both.cold 0 ∧ both.stored 0 ∧
    ¬both.illWarm 1 ∧ ¬Seasons both :=
  ⟨⟨fun _ h no => (no h).elim,fun _ _ => id⟩,fun _ h => h,rfl,rfl,id,
    fun r => r.1 0 rfl⟩

def findings : List Finding := [
  ⟨"X05.spring","冬伤寒与藏精要加哪些对应才出现相反结论？",
    [⟨"SW03",82,"藏於精者，春不病溫"⟩,⟨"SW05",106,"冬傷於寒，春必溫病"⟩,
     ⟨"WB00B",28,"冬傷於寒，春必病溫"⟩,⟨"WB00B",31,"藏於精者，春不病溫"⟩],
    ["沿用素问第三、四篇的两种结果谓词，按第五篇取紧随冬季的春季。","两句均无例外。同一人同一冬两条件共现。另加温病足以算病温。"],
    "两项条件在同一病程同冬成立，且打通结果词义时矛盾。分人、隔年或不作词义对应，各有相容例。转引词序单独保留。",
    .conflict,[``calendar,``witness,``anotherYear,``separate_people,``transfer,``aligned],
    obj [("winter",num 2),("spring",num 3),("original",str "春必溫病"),("quotation",str "春必病溫")]⟩,
  ⟨"X05.exception","把后书解释读作例外能否容许同冬共现？",
    [⟨"WB00B",32,"冬傷寒則春病溫，惟藏精者足以避之"⟩,⟨"SW03",82,"春不病溫"⟩,⟨"SW05",106,"春必溫病"⟩],
    ["只在未藏精时沿用冬伤寒的充分条件。仍保留藏精者春不病温。"],
    "同冬两项都成立而次春不病温的模型满足例外读法，不能同时满足无例外读法。吴氏的解释不改写素问。",
    .proved,[``transfer_exception,``exemption],obj [("cold",flag true),("stored",flag true),("ill_in_spring",flag false)]⟩]

end MedicalHarness.Studies.X05
