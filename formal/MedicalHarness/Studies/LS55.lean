import MedicalHarness.Research
import MedicalHarness.Prevention

namespace MedicalHarness.Studies.LS55
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Prevention

/-- 把未盛读作此病未到过盛期，把已衰读作此前经历过盛期且此刻入衰。 -/
def BeforePeak {D : Type} (h : History D) (d : D) (o : Organ) (t : Nat) :=
  h.ill d o t ∧ Pending h t (.phase d o .peak)

def AfterPeak {D : Type} (h : History D) (d : D) (o : Organ) (t : Nat) :=
  (∃ i, i < t ∧ h.enters d o .peak i) ∧ h.enters d o .decline t

def stages : History Unit where
  ill := fun _ o t => o = .liver ∧ 1 ≤ t ∧ t ≤ 3
  enters := fun _ o s t => o = .liver ∧
    ((s = .onset ∧ t = 1) ∨ (s = .peak ∧ t = 2) ∨ (s = .decline ∧ t = 3))
  expects := fun _ _ _ _ _ => False

theorem sequence : Lingshu ranks ∧ UpperReading stages 0 ranks .whole ∧
    BeforePeak stages () .liver 1 ∧ AfterPeak stages () .liver 3 := by
  refine ⟨lingshu_model.1, ?_, ⟨by simp [stages], ?_⟩, ⟨2, by decide, by simp [stages]⟩,
    by simp [stages]⟩
  · simp [UpperReading, Pending, stages]
  · intro i hi h
    simp [stages] at h
    omega

theorem separate {D : Type} {h : History D} {d : D} {o : Organ} {t : Nat}
    (early : BeforePeak h d o t) (late : AfterPeak h d o t) : False := by
  obtain ⟨i, lt, hit⟩ := late.1
  exact early.2 i (Nat.le_of_lt lt) hit

theorem same_grade {r : Window → Rank} (law : Lingshu r) :
    r .notYetStrong = r .declining ∧ r .declining ≠ r .beforeIllness := by
  rw [law.2.1, law.2.2.1, law.1]
  exact ⟨rfl, by intro eq; cases eq⟩

def labels : List (Window × String × String) :=
  [(.beforeIllness, "未病", "未病"), (.notYetStrong, "未盛", "未盛"),
   (.declining, "已衰", "已衰"), (.attacking, "方襲", "方袭"),
   (.full, "形之盛", "形之盛"), (.contrary, "病之與脈相逆", "病与脉相逆")]

def grade : Rank → String
  | .upper => "上工"
  | .next => "其次"
  | .lower => "下工"

/-- 四条无刺分别给出充分条件。是否真的施刺另记。 -/
structure Scene where
  heat : Bool
  sweat : Bool
  pulse : Bool
  contrary : Bool
  ban : Bool
  performed : Bool

def Law (x : Scene) := (x.heat ∨ x.sweat ∨ x.pulse ∨ x.contrary) → x.ban = true

def sample (b : Bool) : Scene := ⟨false, false, false, true, true, b⟩

theorem open_action : ∀ b, Law (sample b) ∧ (sample b).contrary ∧
    (sample b).performed = b := fun _ => ⟨fun _ => rfl, rfl, rfl⟩

theorem overlap {r : Window → Rank} (law : Lingshu r) {x : Scene}
    (rule : Law x) (bad : x.contrary) : x.ban ∧ r .contrary = .lower :=
  ⟨rule (.inr (.inr (.inr bad))), law.2.2.2.2.2⟩

def findings : List Finding := [
  { id := "LS55.sequence"
    question := "两处其次是否允许把未盛和已衰合并为同一时机？"
    evidence := [⟨"LS55", 2647, "黃帝問於伯高曰：余聞氣有逆順，脈有盛衰，刺有大約，可得於聞乎。伯高曰：氣之逆順者，所以應天地陰陽四時五行也。脈之盛衰者，所以候血氣之虛實有餘不足也。刺之大約者，必明知病之可刺，與其未可刺，與其已不可剌也。"⟩,
      ⟨"LS55", 2648, "黃帝曰：候其可刺奈何。伯高曰：上工，刺其未病者也。其次，刺其未盛者也。其次，刺其已衰者也。下工，刺其方襲者也，與其形之盛者也，與其病之與脈相逆者也。故曰，方其盛也，勿敢毀傷，刺其已衰，事必大昌。故曰，上工治未病，不治已病，此之謂也。"⟩]
    premises := ["伯高先分气之逆顺、脉之盛衰和可刺、未可刺、已不可刺，列表按末答的六个对象分别记评语。",
      "未盛取已病而至今未历盛期，已衰另要求先盛后衰。未病指全身或另一个目标由独立前提指定。"]
    result := "同级不能合并。例中第零刻全身未病，第一刻肝病未盛，第二刻入盛，第三刻入衰。跨书例中肝病时脾或其发病阶段仍可为所防目标，全身无病的读法与同人同时已有肝病冲突。"
    status := .refuted
    proofs := [``sequence, ``separate, ``same_grade, ``joint_organ_model, ``joint_phase_model, ``lingshu_jingui_conflict]
    data := Json.rows (labels.map fun (w, raw, label) =>
      Json.obj [("raw", .str raw), ("label", .str label), ("grade", .str (grade (ranks w)))]) },
  { id := "LS55.action"
    question := "病与脉相逆而被列入下工对象，能确定已实施针刺吗？"
    evidence := [⟨"LS55", 2648, "黃帝曰：候之奈何。伯高曰：兵法曰：無迎逢逢之氣，無擊堂堂之陣。刺法曰：無刺熇熇之熱，無刺漉漉之汗，無刺渾渾之脈，無刺病與脈相逆者。"⟩,
      ⟨"LS55", 2648, "與其病之與脈相逆者也"⟩]
    premises := ["兵法为引喻。刺法四项各自触发禁令，末项与下工末项按同一关系读。",
      "不另假定人人遵守禁令或确有一次操作。"]
    result := "相逆同时对应禁令和下工评语。遵守与违反两例都满足本组前提。"
    status := .insufficient
    proofs := [``open_action, ``overlap]
    data := Json.rows ([true,false].map fun b =>
      Json.obj [("ban", .flag (sample b).ban), ("performed", .flag (sample b).performed)]) }]

end MedicalHarness.Studies.LS55
