import MedicalHarness.Unified.Interface
import MedicalHarness.Unified.SliceBound
import MedicalHarness.Unified.LocalWires

/-! 对三书的共同记录空间做局部变换。完整保留每行时的共同读数、允许筛选时的
对角提取与任意域上的线性上界分开证明。章节中的对数极限由整数界取得。 -/
namespace MedicalHarness.Unified.Tensor
open LocalWires MaskSelection
variable {n m q d : Nat} {A Z : Type}

/-- 任何一方只读自己的串，若三方必须对每行交同一值，则这个值没有信息。 -/
theorem blind (a : A) (x y z : Row A n → Z)
    (sync : ∀ i j k, valid i j k → x i = y j ∧ y j = z k) (i : Row A n) :
    x i = y (fun _ => none) := by
  let j : Row A n := fun p => if (i p).isNone then some a else none
  let k : Row A n := fun p => some ((i p).getD a)
  let l : Row A n := fun p => if (i p).isNone then none else i p
  have v : valid i j k := by
    intro p
    cases e : i p with
    | none => exact ⟨a,.inl ⟨rfl,by simp [j,e],by simp [k,e]⟩⟩
    | some b => exact ⟨b,.inr (.inl ⟨rfl,by simp [j,e],by simp [k,e]⟩)⟩
  have w : valid k j l := by
    intro p
    cases e : i p with
    | none => exact ⟨a,.inr (.inr ⟨by simp [k,e],by simp [j,e],by simp [l,e]⟩)⟩
    | some b => exact ⟨b,.inr (.inl ⟨by simp [k,e],by simp [j,e],by simp [l,e]⟩)⟩
  have u : valid k (fun _ => none) k :=
    fun p => ⟨(i p).getD a,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
  exact (sync _ _ _ v).1.trans ((sync _ _ _ w).1.symm.trans (sync _ _ _ u).1)

/-- 有 n 个位置、至少 k 处整串缺录的所有局部词。 -/
def heavy (q : Nat) : (n k : Nat) → List (Row (Fin q) n)
  | 0,k => if k = 0 then [Fin.elim0] else []
  | n+1,k => ((heavy q n (k-1)).map fun w => Fin.cases none w) ++
    (List.finRange q).flatMap fun i => (heavy q n k).map fun w => Fin.cases (some i) w

theorem heavy_count (q n k : Nat) :
    (heavy q (n+1) k).length = (heavy q n (k-1)).length + q * (heavy q n k).length := by
  simp only [heavy,List.length_append,List.length_map,List.length_flatMap,List.map_const',
    List.sum_replicate_nat,List.length_finRange]

theorem fits_heavy (x : Row (Fin q) n) (k : Nat) (ok : k ≤ size (missing x)) :
    x ∈ heavy q n k := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := Nat.eq_zero_of_le_zero ok
    have e : x = Fin.elim0 := funext fun t => Fin.elim0 t
    simp [heavy,h,e]
  | succ n ih =>
    let y : Row (Fin q) n := fun i => x i.succ
    have e : x = Fin.cases (x 0) y := by
      funext i
      cases i using Fin.cases <;> rfl
    have p : k ≤ (x 0).isNone.toNat + size (missing y) := ok
    rw [heavy,List.mem_append]
    cases a : x 0 with
    | none =>
      simp [a] at p
      exact Or.inl (List.mem_map.mpr ⟨y,ih y (k-1) (by omega),by rw [←a]; exact e.symm⟩)
    | some t =>
      simp [a] at p
      exact Or.inr (List.mem_flatMap.mpr ⟨t,by simp,List.mem_map.mpr ⟨y,ih y k p,
        by rw [←a]; exact e.symm⟩⟩)

/-- 以缺录的权数 q 和每个已录字母的权数 2 计，单列总权为 3q。 -/
theorem weighted (q n k : Nat) (large : 2 ≤ q) :
    q^k * 2^n * (heavy q n k).length ≤ 2^k * (3*q)^n := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [heavy]
  | succ n ih =>
    rw [heavy_count, Nat.pow_succ 2 n,Nat.pow_succ (3*q) n]
    cases k with
    | zero =>
      have h := ih 0
      simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_sub]
      simp only [Nat.pow_zero,Nat.one_mul] at h
      calc
        _ = (2^n * (heavy q n 0).length) * (2*(1+q)) := by
          rw [Nat.mul_add, Nat.mul_add 2 1, Nat.mul_one, Nat.mul_add]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul h (by omega)
    | succ k =>
      rw [Nat.succ_sub_one, Nat.mul_add]
      have x := Nat.mul_le_mul_right (2*q) (ih k)
      have y := Nat.mul_le_mul_right (2*q) (ih (k+1))
      calc
        _ = q^k * 2^n * (heavy q n k).length * (2*q) +
            q^(k+1) * 2^n * (heavy q n (k+1)).length * (2*q) := by
              rw [Nat.pow_succ q k]
              ac_rfl
        _ ≤ _ := Nat.le_trans (Nat.add_le_add x y) (by
          rw [Nat.pow_succ 2 k]
          have col : 2^k * 2 * (3*q)^n * (2*q) = (2^k * (3*q)^n * (2*q)) * 2 := by ac_rfl
          rw [col]
          have three : 2^k * 2 * ((3*q)^n * (3*q)) = (2^k * (3*q)^n * (2*q))*3 := by ac_rfl
          rw [three]; omega)

/-- 三方的缺录总数就是列数。 -/
theorem missing_sum (a b c : Row A n) (v : valid a b c) :
    size (missing a) + size (missing b) + size (missing c) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ)
      (fun p => v p.succ)
    have t := (valid_iff a b c).mp v |>.1 0
    change size (tail (missing a)) + size (tail (missing b)) +
      size (tail (missing c)) = n at h
    change (missing a 0).toNat + (missing b 0).toNat + (missing c 0).toNat = 1 at t
    simp only [size]
    omega

theorem heavy_bound (q m : Nat) (h : 2 ≤ q) :
    (heavy q (3*m) m).length * 4^m ≤ (27*q^2)^m := by
  have w := weighted q (3*m) m h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < 2*q) (n := m))
  rw [Nat.mul_left_comm, ←Nat.mul_pow, show 2*q*4 = q*2^3 by omega,
      ←Nat.mul_pow, show 2*q*(27*q^2) = 2*(3*q)^3 by
        rw [Nat.mul_pow, show 3^3=27 by decide, show 3=2+1 by decide]
        rw [Nat.pow_succ q 2]
        ac_rfl]
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  simpa only [Nat.mul_comm (heavy q (3*m) m).length] using w

open Lean.Grind SliceBound

noncomputable def entries (K : Type) [Field K] (q n : Nat) :
    SliceBound.Tensor K (Row (Fin q) n) := by
  classical
  exact fun x y z => if valid x y z then 1 else 0

theorem upper {K : Type} [Field K] (big : 2 ≤ q)
    (f g h : Linear K (Row (Fin q) (3*m)) (Fin d))
    (goal : restrict f g h (entries K q (3*m)) = diagonal K d) :
    d * 4^m ≤ 3 * (27*q^2)^m := by
  classical
  let all := heavy q (3*m) m
  have s : d ≤ all.length + all.length + all.length := by
    apply support_bound all all all _ f g h goal
    intro a b c ne
    by_cases v : valid a b c
    · have length := missing_sum _ _ _ v
      by_cases i : m ≤ size (missing a)
      · exact .inl (fits_heavy a m i)
      by_cases j : m ≤ size (missing b)
      · exact .inr (.inl (fits_heavy b m j))
      exact .inr (.inr (fits_heavy c m (by omega)))
    · exact False.elim (ne (by simp [entries,v]))
  have bound : all.length * 4^m ≤ (27*q^2)^m := heavy_bound q m big
  have p := Nat.mul_le_mul_right (4^m) s
  simp only [Nat.add_mul] at p
  omega

end MedicalHarness.Unified.Tensor
