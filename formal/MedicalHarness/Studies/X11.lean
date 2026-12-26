import MedicalHarness.Research
import MedicalHarness.Studies.SH06C
import MedicalHarness.Studies.JG13

namespace MedicalHarness.Studies.X11
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
structure Episode where
  described : Bool
  category : Bool
  prohibited : Bool
  acted : Bool
  bleeding : Bool

def Ban (x : Episode) := x.category = true → x.prohibited = true
def Sequel (x : Episode) := x.category = true → x.acted = true → x.bleeding = true
def Shared (x : Episode) := Ban x ∧ Sequel x

def actual (acted bleeding : Bool) : Episode := ⟨true,true,true,acted,bleeding⟩
def separate : Episode := ⟨true,false,false,true,false⟩

theorem models :
    Shared (actual true true) ∧ Shared (actual false true) ∧
    Shared (actual false false) ∧ Shared separate := by
  unfold Shared Ban Sequel
  decide

theorem action_needed :
    ∀ b, ∃ x, Shared x ∧ x.category = true ∧ x.prohibited = true ∧
      x.acted = false ∧ x.bleeding = b := by
  intro b
  refine ⟨actual false b,?_,rfl,rfl,rfl,rfl⟩
  cases b
  · exact models.2.2.1
  · exact models.2.1

theorem matches_84 (x : Episode) : Shared x ↔
    (x.category = true → SH06C.rules84 (x.prohibited = true) (x.acted = true) (x.bleeding = true)) :=
  ⟨fun h p => ⟨h.1 p,h.2 p⟩,fun h => ⟨fun p => (h p).1,fun p => (h p).2⟩⟩

theorem matches_jin (x : Episode) : Shared x ↔
    JG13.rule9 (x.category = true) (x.prohibited = true) (x.acted = true) (x.bleeding = true) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.restraint,h.effect⟩⟩

theorem following {x : Episode} (r : Shared x) (p : x.category = true) (a : x.acted = true) :
    x.prohibited = true ∧ x.bleeding = true :=
  SH06C.consequence ((matches_84 x).mp r p) a

theorem description_link {x : Episode} (r : Shared x) (d : x.described = true)
    (link : x.described = true → x.category = true) : x.prohibited = true :=
  r.1 (link d)

theorem description_open : ∀ b, ∃ x, Shared x ∧ x.described = true ∧
    x.acted = true ∧ x.prohibited = b ∧ x.bleeding = b := by
  rintro (_|_)
  · exact ⟨separate,models.2.2.2,rfl,rfl,rfl,rfl⟩
  · exact ⟨actual true true,models.1,rfl,rfl,rfl,rfl⟩

/-- 各书均要求同一组蕴含，不要求两书所有具体病例完全相同。 -/
theorem two_books {s j : Episode} (hs : Shared s) (hj : Shared j)
    (same : s.category = j.category) (done : s.acted = j.acted)
    (p : s.category = true) (a : s.acted = true) :
    (s.prohibited = true ∧ s.bleeding = true) ∧ (j.prohibited = true ∧ j.bleeding = true) :=
  ⟨following hs p a,JG13.rule9After ((matches_jin j).mp hj) (same.symm.trans p) (done.symm.trans a)⟩

def evidence : List Quote := [⟨"SH06C",456,"淋家，不可發汗，發汗必便血"⟩,
  ⟨"JG13",2332,"淋家不可發汗，發汗則必便血"⟩]

def casesData := rows ([actual true true,actual false true,actual false false,separate].map fun x =>
  obj [("described",flag x.described),("category",flag x.category),("prohibited",flag x.prohibited),
    ("acted",flag x.acted),("bleeding",flag x.bleeding)])

def findings : List Finding := [
  ⟨"X11.action","两书禁汗句可以复用哪两个推论？",evidence,
    ["分别把淋家读作禁汗的充分条件，把淋家已发汗读作便血的充分条件。","联合对比时另令两处淋家身份、动作发生情况相同。"],
    "两书均能给出禁令，已发汗时也都推出便血。没有发汗时便血与不便血各有模型，禁令也不保证动作未发生。",
    .proved,[``models,``matches_84,``matches_jin,``following,``two_books,``action_needed],casesData⟩,
  ⟨"X11.subject","第十三篇对淋病的描述能直接替代淋家吗？",
    evidence ++ [⟨"JG13",2328,"淋之為病，小便如粟狀，小腹弦急，痛引臍中"⟩],
    ["把第十三篇第七条所述症候合记为一项，与第九条的淋家分开。","另试满足描述即可归入淋家。"],
    "加上归类假设能推出禁令。撤去后，固定症候与已发汗，禁令和后果仍可有不同取值。",
    .insufficient,[``JG13.noAutomaticLink,``description_link,``description_open],casesData⟩]

end MedicalHarness.Studies.X11
