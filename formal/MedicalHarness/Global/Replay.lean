import MedicalHarness.Global.Binding

/-! 从稀疏列核验整份赋值。所有病例共用同一张规则表，
    每条规则从所需输入中的一列找候选，其余输入再逐项核对。 -/
namespace MedicalHarness.Global.Replay
open MedicalHarness.Global.Joint

abbrev Columns := Std.HashMap Int (List Nat)

def values (m : Columns) (x : Int) := m.getD x []

def checkAt (m : Columns) (r : Law Int) (i : Nat) :=
  !(r.needs.all (fun x => (values m x).contains i)) ||
    r.gives.any (fun y => (values m y).contains i)

theorem at_iff (m : Columns) (r : Law Int) (i : Nat) :
    checkAt m r i ↔ obey (column (values m) i) r := by
  cases r with
  | mk xs head =>
    cases head <;>
      simp [checkAt,obey,contains,column,Option.any] <;> grind

def back (m : Columns) (r : Law Int) :=
  match r.needs with
  | [] => false
  | x::_ => (values m x).all (checkAt m r)

/-- 同一列常被多条规则反复查询。每列只建立一次成员索引，仍沿原列遍历候选。 -/
abbrev Index := Std.HashMap Int (Std.HashSet Nat)

def index (m : Columns) : Index := m.map fun _ xs => Std.HashSet.ofList xs

def present (ix : Index) (x : Int) (i : Nat) := (ix.getD x {}).contains i

theorem present_eq (m : Columns) (x : Int) (i : Nat) :
    present (index m) x i = (values m x).contains i := by
  rw [present,index,Std.HashMap.getD_map,values,Std.HashMap.getD_eq_getD_getElem?]
  cases m[x]? <;> simp [Std.HashSet.contains_ofList]

def indexedBack (m : Columns) (ix : Index) (r : Law Int) :=
  match r.needs with
  | [] => false
  | x::_ => (values m x).all fun i =>
    !(r.needs.all fun k => present ix k i) || r.gives.any fun y => present ix y i

theorem indexed_back_eq (m : Columns) (r : Law Int) :
    indexedBack m (index m) r = back m r := by
  simp only [indexedBack,back,present_eq]
  rfl

/-- 同一列正反不同病例分列。后件仅在另一例出现、同号反向或空前件都不得通过。 -/
private def indexExamples : Bool :=
  let m : Columns := Std.HashMap.ofList [(1,[0,1]),(-2,[0]),(2,[1]),(3,[0])]
  let check := indexedBack m (index m)
  check ⟨[1,-2],some 3⟩ && !check ⟨[1,2],some 3⟩ &&
    !check ⟨[1,-2],some (-3)⟩ && !check ⟨[1,-2],none⟩ &&
    check ⟨[1,4],none⟩ && !check ⟨[],some 3⟩

#guard indexExamples

theorem back_sound (m : Columns) (r : Law Int) (ok : back m r) (i : Nat) :
    obey (column (values m) i) r := by
  cases h : r.needs with
  | nil => simp [back,h] at ok
  | cons a xs =>
    intro ready
    have ha : i ∈ values m a := ready a (by simp [h])
    have all : (values m a).all (checkAt m r) := by simpa [back,h] using ok
    exact ((at_iff m r i).mp (List.all_eq_true.mp all i ha)) ready

theorem sound (m : Columns) (rules : List (Law Int)) (ok : rules.all (back m))
    (input : Nat → Int → Prop) (keep : ∀ i x, input i x → i ∈ values m x) :
    ∀ i, fits (· ∈ rules) (input i) (column (values m) i) :=
  fun i => ⟨keep i, fun r hr => back_sound m r (List.all_eq_true.mp ok r hr) i⟩

/-- 候选反证是一列已登记的规则。逐步加入已证后件；空结论与显式正反同见才拒绝。 -/
def trace (rules : Array (Law Int)) (known : List Int) : List Nat → Bool
  | [] => known.any fun a => known.contains (-a)
  | j::js => match rules[j]? with
    | none => false
    | some r =>
      if r.needs.all (fun x => known.contains x) then
        match r.gives with
        | none => true
        | some b => trace rules (b::known) js
      else false

def consistent (m : Int → Prop) := ∀ a, m a → ¬m (-a)

theorem trace_sound (rules : Array (Law Int)) (m : Int → Prop) (valid : consistent m)
    (all : ∀ r ∈ rules, obey m r) (known : List Int) (steps : List Nat)
    (initial : contains m known) (proof : trace rules known steps) : False := by
  induction steps generalizing known with
  | nil =>
    obtain ⟨a,h,k⟩ := List.any_eq_true.mp proof
    exact valid a (initial a h) (initial (-a) (List.contains_iff_mem.mp k))
  | cons j js ih =>
    rw [trace] at proof
    split at proof
    · contradiction
    · rename_i r hr
      split at proof
      · rename_i need
        obtain ⟨b,eq,fact⟩ := all r (Array.mem_of_getElem? hr)
          (fun x hx => initial x (List.contains_iff_mem.mp (List.all_eq_true.mp need x hx)))
        rw [eq] at proof
        exact ih (b::known) (by simpa [contains] using And.intro fact initial) proof
      · contradiction

end MedicalHarness.Global.Replay
