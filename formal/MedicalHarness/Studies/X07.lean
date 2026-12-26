import MedicalHarness.Research
import MedicalHarness.Studies.NJ01
import MedicalHarness.Studies.LS15

namespace MedicalHarness.Studies.X07
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
/-- 分项分别为手阳、手阴、足阳、足阴、跷、督任，以寸计。 -/
def sections (chi : Nat) : List Nat :=
  [6*(5*chi), 6*(3*chi+5), 6*(8*chi), 6*(6*chi+5), 2*(7*chi+5), 2*(4*chi+5)]

def lap (zhang chi : Nat) := (16*zhang+2)*chi

theorem measures {z c : Nat} (hz : z = 10) (hc : c = 10) :
    (sections c).sum = lap z c ∧ lap z c = NJ01.travel 270 ∧
    50 * lap z c = NJ01.travel 13500 ∧ NJ01.travel 13500 = 810*z*c := by
  subst z c
  exact ⟨rfl, NJ01.day.2.2.2.2.symm, NJ01.day.2.2.1, NJ01.day.2.1⟩

theorem circulation (n : Nat) : NJ01.travel (270*n) = n*(sections 10).sum := by
  rw [Nat.mul_comm 270 n]
  exact (LS15.counts n).1

theorem number_iff (b n : Nat) : NJ01.travel b = n * LS15.circuit ↔ b = n*270 :=
  LS15.exact_rounds b n

theorem wrong_scale : (sections 10).sum ≠ lap 9 10 := by decide

/-- 主体代号可取同一值或不同值。比较单位相同的量不要求主体同一。 -/
structure Account where
  vessel : Bool
  qi : Bool
  length : Bool → Nat → Nat

def Faithful (a : Account) :=
  (∀ n, a.length a.vessel n = NJ01.travel n) ∧
  (∀ n, a.length a.qi (270*n) = n*(sections 10).sum)

def sample (i : Bool) : Account := ⟨true,i,fun _ => NJ01.travel⟩

theorem coherent (i : Bool) : Faithful (sample i) := ⟨fun _ => rfl,circulation⟩

theorem references :
    (∃ a, Faithful a ∧ a.vessel = a.qi) ∧ (∃ a, Faithful a ∧ a.vessel ≠ a.qi) :=
  ⟨⟨sample true,coherent _,rfl⟩,⟨sample false,coherent _,by decide⟩⟩

theorem compare {a : Account} (h : Faithful a) (n : Nat) :
    a.length a.vessel (270*n) = a.length a.qi (270*n) := by
  rw [h.1,h.2,circulation]

def evidence : List Quote := [⟨"NJ01",5,"呼吸定息，脈行六寸"⟩,
  ⟨"NJ01",5,"榮衛行陽二十五度，行陰亦二十五度，為一周也"⟩,
  ⟨"LS15",2348,"脈再動，氣行三寸"⟩,⟨"LS15",2348,"二百七十息，氣行十六丈二尺"⟩,
  ⟨"LS15",2348,"一萬三千五百息，氣行五十營於身"⟩,
  ⟨"LS15",2349,"凡行八百一十丈也"⟩,⟨"LS15",2357,"凡都合一十六丈二尺"⟩]

def findings : List Finding := [
  ⟨"X07.length","脉度六项与两书按息数计算的行度相合吗？",evidence,
    ["一丈十尺，一尺十寸。呼吸合为一息，行六寸，按匀速累加。","周身一次按二百七十息计。阴阳各二十五度合称的一周另记。"],
    "六项共一千六百二十寸，合十六丈二尺。任意整数周相合，一万三千五百息为五十周、八百一十丈。改一丈为九尺便不合。",
    .proved,[``measures,``circulation,``number_iff,``wrong_scale,``NJ01.mistaken],
    obj [("sections_cun",array ((sections 10).map num)),("by_breath",rows
      ([1,10,270,540,2700,13500].map fun n => obj [("breaths",num n),
        ("pulse_movements",num (LS15.pulses n)),("distance_cun",num (NJ01.travel n))]))]⟩,
  ⟨"X07.reference","数值相合是否足以认定脉行与气行同指？",evidence,
    ["脉动次数与行度分别计量。行度共用寸，主体标识可相同或不同。"],
    "同指与分指均可满足整数周行度相同的约束。术语对应须另证。",.insufficient,
    [``coherent,``references,``compare],rows ([true,false].map fun i => obj [
      ("same_subject",flag ((sample i).vessel == (sample i).qi)),
      ("distance_cun",num ((sample i).length (sample i).qi 13500))])⟩]

end MedicalHarness.Studies.X07
