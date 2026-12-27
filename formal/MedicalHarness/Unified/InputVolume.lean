import MedicalHarness.Unified.NormFree

/-! 可补范围、包含关系和输入计数。输入列表可带有重复项，
    此时每一份出现都计一次。原表用不重复的合法记录。 -/
namespace MedicalHarness.Unified.InputVolume

variable {I X : Type}

/-- 由独立证据和全域不变性，从“相同”进一步恢复全部包含关系。
    从左至右不要求规则可删，反向要用开关放宽的单调性。 -/
theorem range_order (D : X → Prop) (solve : (I → Prop) → X → Prop) (live : I → Prop)
    (one : ∀ i, live i → ∃ x, D x ∧ ∀ a, solve a x ↔ ¬a i)
    (only : ∀ a b, (∀ i, live i → (a i ↔ b i)) → NormFree.agree D solve a b)
    (relax : ∀ a b : I → Prop, (∀ i, a i → b i) → ∀ x, solve b x → solve a x)
    (a b : I → Prop) :
    (∀ x, D x → solve a x → solve b x) ↔ (∀ i, live i → b i → a i) := by
  constructor
  · exact NormFree.reverse_inclusion D solve live one a b
  · intro sub x hx yes
    let c i := a i ∧ b i
    have eq : NormFree.agree D solve c b :=
      only c b fun i hi => ⟨And.right, fun h => ⟨sub i hi h,h⟩⟩
    exact (eq x hx).mp (relax c a (fun _ => And.left) x yes)

open Classical in
noncomputable def volume (ok : X → Prop) (rows : List X) : Nat :=
  (rows.filter (fun x => decide (ok x))).length

/-- 同一输入只能落在保留、失去两侧之一。相容性扩张时可直接按差计数。 -/
theorem increment (a b : X → Prop) (rows : List X)
    (sub : ∀ x ∈ rows, a x → b x) :
    volume b rows = volume a rows + volume (fun x => b x ∧ ¬a x) rows := by
  classical
  unfold volume
  rw [← (List.filter_append_perm (fun x => decide (a x))
    (rows.filter (fun x => decide (b x)))).length_eq,List.length_append,
    List.filter_filter,List.filter_filter]
  congr 2 <;> apply List.filter_congr
  · intro x hx
    by_cases h : a x
    · simp [h,sub x hx h]
    · simp [h]
  · intro x _
    simp [Bool.and_comm]

theorem strict_gain (a b : X → Prop) (rows : List X)
    (sub : ∀ x ∈ rows, a x → b x) (w : ∃ x ∈ rows, b x ∧ ¬a x) :
    volume a rows < volume b rows := by
  classical
  rw [increment a b rows sub]
  obtain ⟨x,hx,yes⟩ := w
  have h : 0 < volume (fun t => b t ∧ ¬a t) rows := by
    unfold volume
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, by simp [yes]⟩)
  omega

/-- 擦去一部分外给坐标。可补性对撤证向下封闭时，
    固定点上的计数是下界，按投影纤维的真实大小加权给上界。 -/
theorem projection_bounds (rows : List X) (ok : X → Prop) (erase : X → X)
    (down : ∀ x ∈ rows, ok x → ok (erase x)) :
    volume (fun x => erase x = x ∧ ok x) rows ≤ volume ok rows ∧
    volume ok rows ≤ volume (fun x => ok (erase x)) rows := by
  constructor
  · have step := increment (fun x => erase x = x ∧ ok x) ok rows (fun _ _ h => h.2)
    omega
  · have step := increment ok (fun x => ok (erase x)) rows down
    omega

/-- z 是内部析取的读值，t 是辅助位。第二列仅在所有来源都不成立时准入。
    求和后恰好只给正确的读值计 1，来源的条数不成为乘数。 -/
def entry (z t : Bool) : Int :=
  if t then (if z then -1 else 1) else (if z then 1 else 0)

theorem selector (z hit : Bool) :
    entry z false + entry z true * (if hit then 0 else 1) =
      (if z = hit then 1 else 0) := by
  cases z <;> cases hit <;> decide

/-- 按当前位分桶，完全不读这一位的因子只乘一次。 -/
theorem contract_bit (common : Int) (read : Bool → Int) :
    common * read false + common * read true = common * (read false + read true) :=
  (Int.mul_add _ _ _).symm

/-- 在恰好记录每个剩余取值一次的表上可以重复使用消元步，保留有号和。 -/
theorem contract_rows (rows : List X) (common : X → Int) (read : X → Bool → Int) :
    (rows.map (fun x => common x * read x false + common x * read x true)).sum =
    (rows.map (fun x => common x * (read x false + read x true))).sum := by
  simp only [contract_bit]

end MedicalHarness.Unified.InputVolume
