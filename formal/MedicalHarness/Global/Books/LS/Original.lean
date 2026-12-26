import MedicalHarness.Global.Semantics.Theory
import MedicalHarness.Studies.LS50

/-! 底本的计数序号、分句与缺省主语。未定参数有不同补全，
不能挑选一个值，直接当作该项已查明的所指。 -/
namespace MedicalHarness.Global.Books.LS.Original
open MedicalHarness.Studies

/-- 六处共用一个计数对象。改变计数单位不改变次序，单位同一需另给对应。 -/
def series {α : Type} (axis : α) := LS50.back.map fun (site,n) => (site,axis,n)

theorem projection {α : Type} (axis : α) :
    (series axis).map (fun r => (r.1,r.2.2)) = LS50.back ∧
    (series axis).map (fun r => r.2.2) = [3,5,7,9,11,14] := by
  constructor <;> rfl

theorem same_axis {α : Type} (a b : α) : series a = series b ↔ a = b := by
  constructor
  · intro eq
    exact congrArg (fun rows : List (String × α × Nat) =>
      ((rows.head?).map (fun r => r.2.1)).getD a) eq
  · rintro rfl
    rfl

/-- 底本「甚为挛」保留甚的空位。即使已知痛甚，痛与空位不对齐时，
允许挛或不挛。采用支补明痛，才可就这一次观察应用。 -/
def signLaw {α : Type} (referent : α) (severe : α → Prop) (spasm : Prop) :=
  severe referent → spasm

theorem binding_iff {α : Type} (referent pain : α) :
    (∀ severe : α → Prop, ∀ spasm : Prop,
       severe pain → signLaw referent severe spasm → spasm) ↔ referent = pain := by
  constructor
  · intro h
    exact h (· = pain) (referent = pain) rfl id
  · rintro rfl _ _ observed law
    exact law observed

theorem unresolved {α : Type} {referent pain : α} (separate : referent ≠ pain) :
    Underdetermined (signLaw referent (· = pain)) (fun x => x) :=
  ⟨⟨True,fun _ => trivial,trivial⟩,⟨False,separate,id⟩⟩

/-- 《胀论》以下降判断反查两个必要条件。达到了两条件不能反推一定下降。
「不陷」和未给定位分开。 -/
def necessary (claim reached hit : Prop) := claim → reached ∧ hit

theorem criteria :
    necessary True True True ∧ necessary False True True ∧
    (∀ c a b, necessary c a b → (¬a ∨ ¬b) → ¬c) := by
  exact ⟨fun h => ⟨h,h⟩,fun h => h.elim,fun _ _ _ h bad c =>
    bad.elim (fun n => n (h c).1) (fun n => n (h c).2)⟩

/-- 「一时」只约束起算后的时长上界；未给定单位时不能直接换作一日。
这里的长度是任意共同刻度上的正数，不规定古时制的现代时长。 -/
theorem bound_iff (unit day : Nat) :
    (∀ elapsed, elapsed ≤ unit → elapsed ≤ day) ↔ unit ≤ day :=
  ⟨fun h => h unit (Nat.le_refl _), fun h _ e => Nat.le_trans e h⟩

/-- 四淫百日死的两种底本试读。仅比较未另列条件和承接急治后，
采用读法的「未急治」是独立的明示证据。 -/
def condition (linked : Bool) (treated : Prop) := linked = true → treated

theorem common_condition (treated : Prop) :
    (∀ linked, condition linked treated) ↔ treated :=
  ⟨fun h => h true rfl, fun h _ _ => h⟩

theorem different_conditions :
    condition false False ∧ ¬condition true False ∧
    condition false True ∧ condition true True :=
  ⟨fun e => Bool.noConfusion e,fun h => h rfl,fun _ => trivial,fun _ => trivial⟩

/-- 《口问》「足少阴」若接下句，仅为唏的限定，不能另造一条取处。 -/
theorem attachment (previous : Bool) :
    (if previous then ["手太阴","足少阴"] else ["手太阴"]).contains "足少阴" = true ↔
      previous = true := by cases previous <;> decide

end MedicalHarness.Global.Books.LS.Original
