import MedicalHarness.Studies.SW65
import MedicalHarness.Studies.LS42

/-! 两表按起病处一一配对。日数、时称与传到的部位各有独立的比较条件。 -/
namespace MedicalHarness.Studies.X18
open MedicalHarness.Research MedicalHarness.Export

def name (r : LS42.Course) := if r.start == "腎" then "肾" else r.start
def intervals (r : LS42.Course) := r.visits.map Prod.fst ++ [r.waits]

theorem sum_days (r : LS42.Course) : (intervals r).sum = LS42.elapsed r := by
  simp [intervals,LS42.elapsed]

def matched := SW65.transfers.flatMap fun a =>
  (LS42.routes.filter (fun b => a.origin == name b)).map (a,·)

theorem pairing :
    (SW65.transfers.map (·.origin)).Nodup ∧ (LS42.routes.map name).Nodup ∧
    matched.map (·.1.origin) = SW65.transfers.map (·.origin) ∧
    (matched.map (fun p => name p.2)).Nodup ∧ matched.length = LS42.routes.length ∧
    SW65.transfers.map (·.origin) ≠ LS42.routes.map name := by decide

theorem match_iff {a : SW65.Transfer} {b : LS42.Course} :
    (a,b) ∈ matched ↔ a ∈ SW65.transfers ∧ b ∈ LS42.routes ∧ a.origin = name b := by
  simp [matched,and_assoc]
  constructor
  · rintro ⟨_,ha,_,hb,he,rfl,rfl⟩
    exact ⟨ha,hb,he⟩
  · rintro ⟨ha,hb,he⟩
    exact ⟨a,ha,b,hb,he,rfl,rfl⟩

def changed (f : SW65.Transfer → LS42.Course → Bool) :=
  (matched.filter fun p => f p.1 p.2).map (·.1.origin)

def summer (b : LS42.Course) (adopt : Bool) :=
  if adopt && b.start == "腎" && b.summer == "早晡" then "晏晡"
  else if b.summer == "蚤食" then "早食" else b.summer

theorem differences :
    changed (fun a b => a.intervals.take 3 != (intervals b).take 3) = [] ∧
    changed (fun a b => a.intervals != intervals b) = ["胃"] ∧
    changed (fun a b => a.intervals.sum != LS42.elapsed b) = ["胃"] ∧
    changed (fun a b => a.summer != summer b false) = ["肾"] ∧
    changed (fun a b => a.summer != summer b true) = [] ∧
    changed (fun a b => a.winter != (if b.winter == "雞鳴" then "鸡鸣" else b.winter)) = ["胃"] := by
  decide

theorem same_first_three {a : SW65.Transfer} {b : LS42.Course}
    (p : (a,b) ∈ matched) : a.intervals.take 3 = (intervals b).take 3 := by
  apply Classical.byContradiction
  intro ne
  have h : a.origin ∈ changed (fun x y => x.intervals.take 3 != (intervals y).take 3) :=
    List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr ⟨p, by simp [ne]⟩,rfl⟩
  rw [differences.1] at h
  exact List.not_mem_nil h

theorem equality_iff (xs : List Nat) (m n : Nat) :
    (xs ++ [m]).sum = (xs ++ [n]).sum ↔ m = n := by simp

theorem stomach : ([5,3,5] ++ [6] : List Nat).sum = 19 ∧
    ([5,3,5] ++ [2] : List Nat).sum = 15 ∧
    ∀ n, ([5,3,5] ++ [n] : List Nat).sum = 19 ↔ n = 6 :=
  ⟨rfl,rfl,fun n => equality_iff [5,3,5] n 6⟩

def detail := Json.rows (matched.map fun (a,b) =>
  .obj [("起病",.str a.origin),("素问日数",.array (a.intervals.map Json.num)),
    ("灵枢日数",.array ((intervals b).map Json.num)),("素问总日",.num a.intervals.sum),
    ("灵枢总日",.num (LS42.elapsed b)),("素问冬",.str a.winter),("灵枢冬原词",.str b.winter),
    ("素问夏",.str a.summer),("灵枢夏原词",.str b.summer),("灵枢夏校读",.str (summer b true))])

def evidence : List Quote := [
  ⟨"SW65",1320,"心病先心痛"⟩,⟨"SW65",1321,"肺病喘欬"⟩,⟨"SW65",1322,"冬日入，夏早食"⟩,
  ⟨"SW65",1323,"脾病，身痛體重"⟩,⟨"SW65",1324,"冬大晨，夏晏晡"⟩,
  ⟨"SW65",1325,"五日身體重。六日不已，死。冬夜半後，夏日昳"⟩,
  ⟨"SW65",1326,"膀胱病，小便閉"⟩,
  ⟨"LS42",2546,"病先發於胃，五日而之腎，三日而之膂膀胱，五日而上之心，二日不已，死，冬夜半，夏日昳"⟩,
  ⟨"LS42",2546,"冬大晨，夏早晡"⟩,⟨"LS42",2546,"冬日入，夏蚤食"⟩]

def findings : List Finding := [
  ⟨"X18.days","两篇病传按起病处配对后，七条所记日数能否全部相同？",evidence,
   ["逐段累加，末段不已另计。两表按起病处配对，不按行序配对。间传另论。",
    "末段各按本篇记数，不用同名或时点相似推定病候、所传部位或实际预后相同。"],
   "七组前三段日数都相同。胃起病一组前段合十三日，末候六日和二日分别得到十九日和十五日。若前三段不变，要合十九日，末候必须为六日。",
   .refuted,[``SW65.durations,``LS42.chronology,``sum_days,``pairing,``match_iff,``differences,
     ``same_first_three,``equality_iff,``stomach],detail⟩,
  ⟨"X18.hours","肾起病的夏时校作晏晡后，是否还须改动冬时和日数？",evidence,
   ["只在肝起病的时称中把蚤食读作早食。肾起病处依马莳本和《灵枢识》校作晏晡。",
    "鸡鸣只作字形对应。夜半后、夜半两个时称不互换。两篇冬、夏与累计日数分别比较。"],
   "校读后七组夏时逐项相合，肾起病的两处仍合十二日。胃起病的夜半后与夜半仍有差异，校改夏时不能消去四日之差。",
   .proved,[``pairing,``match_iff,``differences,``stomach],detail⟩]

end MedicalHarness.Studies.X18
