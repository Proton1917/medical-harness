import MedicalHarness.Unified.Tensor

/-! 从可协调的缺录位置出发，在每一块内用三个局部等差条件选出对角。
    用有限整数给出同一指数底数的上下界。 -/
namespace MedicalHarness.Unified.TensorLower
open LocalWires MaskSelection SliceBound Lean.Grind

variable {M N m q n : Nat} {K : Type} [Field K]

def pack (a b : Nat) (h : 3*M ≤ N) (ha : a < M) (hb : b < M) :
    Fin N × Fin N × Fin N :=
  (⟨a,by omega⟩,⟨a+b,by omega⟩,⟨a+2*b,by omega⟩)

/-- 只须对差值使用无三项等差集合。三个起点由不同地点独立给出。 -/
theorem singleton {B : List (Fin M)} (h : free B)
    (a b c : Fin M) (i j k : Fin M) (u : i ∈ B) (v : j ∈ B) (w : k ∈ B)
    (left : a.val = c.val) (mid : a.val+i.val = b.val+j.val)
    (right : b.val+2*j.val = c.val+2*k.val) :
    a = b ∧ b = c ∧ i = j ∧ j = k := by
  have e : i.val+j.val = k.val+k.val := by omega
  have p : i+j = k+k := by apply Fin.ext; rw [Fin.val_add,Fin.val_add,e]
  obtain ⟨rfl,rfl⟩ := h _ u _ v _ w p
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),rfl,rfl⟩

def split (a b : Nat) (i : Fin (a*b)) : Fin a × Fin b :=
  have hp : 0 < b := Nat.pos_of_ne_zero (fun h => by have hi := i.isLt; simp [h] at hi)
  (⟨i.val / b,(Nat.div_lt_iff_lt_mul hp).mpr i.isLt⟩,
   ⟨i.val % b,Nat.mod_lt i.val hp⟩)

theorem split_inj (a b : Nat) : Function.Injective (split a b) := by
  intro i j eq
  have q₁ : i.val / b = j.val / b := congrArg (fun x => x.1.val) eq
  have q₂ : i.val % b = j.val % b := congrArg (fun x => x.2.val) eq
  apply Fin.ext
  exact (Nat.mod_add_div i.val b).symm.trans (by rw [q₁,q₂,Nat.mod_add_div])

theorem distinct {X : Type} {l : List X} (ok : l.Nodup) :
    Function.Injective l.get := by
  intro i j eq
  have order := List.pairwise_iff_getElem.mp ok
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => order _ _ j.isLt i.isLt lt eq.symm)
    (Nat.le_of_not_gt fun lt => order _ _ i.isLt j.isLt lt eq)

def pick {X Y : Type} (f : Y → X) : Linear K X Y where
  run a y := a (f y)
  add := by intros; rfl
  scale := by intros; rfl

/-- 沿三侧的实际坐标筛选。直和块、起点及公差共用，未同时读取三方。 -/
theorem attain {L : List (Edge (3*m))} (ok : induced (table m) L)
    (enough : 3*M ≤ q^m) (B : List (Fin M)) (uniq : B.Nodup) (h : free B) :
    Extracts (Tensor.entries K q (3*m)) (L.length * (M * B.length)) := by
  classical
  let D := L.length * (M * B.length)
  let num := split L.length (M * B.length)
  let start := fun j : Fin D => (split M B.length (num j).2).1
  let step := fun j : Fin D => B.get (split M B.length (num j).2).2
  let mask := fun j : Fin D => blockAt L (num j).1
  let triple := fun j : Fin D => pack (start j).val (step j).val enough
    (start j).isLt (step j).isLt
  let x := fun j : Fin D => wire (q := q) ok .x (mask j) (triple j).1 (triple j).2.1
  let y := fun j : Fin D => wire (q := q) ok .y (mask j) (triple j).2.1 (triple j).2.2
  let z := fun j : Fin D => wire (q := q) ok .z (mask j) (triple j).1 (triple j).2.2
  have same (i j : Fin D) (a : mask i = mask j) (b : start i = start j)
      (c : step i = step j) : i = j :=
    split_inj _ _ (Prod.ext (blockAt_injective ok a)
      (split_inj _ _ (Prod.ext b (distinct uniq c))))
  have corresponds (i j k : Fin D) : valid (x i) (y j) (z k) ↔ i = j ∧ j = k := by
    unfold x y z
    rw [wire_iff]
    constructor
    · rintro ⟨s,t,ab,bc,ac⟩
      obtain ⟨a,b,c,d⟩ := singleton h (start i) (start j) (start k)
        (step i) (step j) (step k) (List.get_mem _ _) (List.get_mem _ _)
        (List.get_mem _ _) (congrArg (@Fin.val (q^m)) ab)
        (congrArg (@Fin.val (q^m)) bc) (congrArg (@Fin.val (q^m)) ac)
      exact ⟨same _ _ s a c,same _ _ t b d⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨pick x,pick y,pick z,?_⟩
  funext i j k
  change Tensor.entries K q (3*m) (x i) (y j) (z k) = _
  simp only [Tensor.entries, diagonal,corresponds]

/-- 构造密度下界。每位用奇进制，固定平方和以排除非常数三项等差。 -/
theorem supply (M : Nat) (big : 2 ≤ M) :
    ∃ (v : Nat) (B : List (Fin M)), B.Nodup ∧ free B ∧ 2^((v+1)*(v+1)) ≤ M ∧
        M ≤ (v+2) * 2^(5*v+4) * B.length := by
  obtain ⟨v,a,b⟩ := bracket M big
  let r := 2^v-1
  have positive := Nat.two_pow_pos v
  have fits : (2*r+1)^(v+1) ≤ M := by
    rw [Nat.pow_mul] at a
    exact Nat.le_trans (Nat.pow_le_pow_left (by rw [Nat.pow_succ]; omega) _) a
  obtain ⟨B,uniq,h,lower⟩ := large_free (v+1) r M fits
  refine ⟨v,B,uniq,h,a,?_⟩
  have ratio : M ≤ 2^(3*v+4) * (r+1)^(v+1) := by
    rw [show r+1 = 2^v by omega, ←Nat.pow_mul, ←Nat.pow_add,
      ←show (v+2)*(v+2) = 3*v+4+v*(v+1) by simp only [Nat.add_mul,Nat.mul_add]; omega]
    exact Nat.le_of_lt b
  have bound : (v+1)*(r*r)+1 ≤ (v+2)*2^(v+v) := by
    have small : r ≤ 2^v := by omega
    have t := Nat.mul_le_mul_left (v+1) (Nat.mul_le_mul small small)
    rw [←Nat.pow_add] at t
    rw [show v+2 = (v+1).succ by rfl,Nat.succ_mul (v+1)]
    have z := Nat.two_pow_pos (v+v)
    omega
  refine Nat.le_trans ratio (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_trans lower (Nat.mul_le_mul_right _ bound))) ?_)
  rw [show 5*v+4 = (3*v+4)+(v+v) by omega,Nat.pow_add 2 (3*v+4) (v+v)]
  exact Nat.le_of_eq (by ac_rfl)

def loss (m u v : Nat) :=
  (3*m+1)*14*(u+2)*2^(5*u+4)*25*(v+2)*2^(5*v+4)

/-- 两次筛选一起做。u 和 v 随 m 最多按平方根增长，故相对指数损失趋零。
    下界在坐标选择类已经实现，上界允许任意分别线性处理。 -/
theorem finite_sandwich (K : Type) [Field K] (m q b : Nat) (large : 6 ≤ q^m)
    (bits : q ≤ 2^b) (alphabet : 2 ≤ q) :
    ∃ u v d, (u+1)*(u+1) ≤ 2*m+3 ∧ (v+1)*(v+1) ≤ b*m ∧
      Extracts (Tensor.entries K q (3*m)) d ∧
      (27*q^2)^m ≤ loss m u v * (d * 4^m) ∧
      ∀ z, Extracts (Tensor.entries K q (3*m)) z → z * 4^m ≤ 3 * (27*q^2)^m := by
  let M := q^m/3
  obtain ⟨u,L,small,ok,_,maskBound⟩ := synchronized_masks m
  obtain ⟨v,B,uniq,step,lo,stepBound⟩ := supply M (by unfold M; omega)
  have vb : (v+1)*(v+1) ≤ b*m := by
    have e : M ≤ (2^b)^m := Nat.le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_left bits _)
    rw [←Nat.pow_mul] at e
    exact Nat.le_of_not_gt fun big => Nat.not_lt_of_ge (Nat.le_trans lo e)
       (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) big)
  refine ⟨u,v,_,small,vb,attain ok (by unfold M; omega) B uniq step,?_,
      fun _ ⟨f,g,h,w⟩ => Tensor.upper alphabet f g h w⟩
  have qm : q^m ≤ 5*M := by unfold M; omega
  have factor : (q^m)^2 ≤ 25*M*((v+2)*2^(5*v+4)*B.length) := by
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul qm (Nat.le_trans qm (Nat.mul_le_mul_left _ stepBound)))
      (Nat.le_of_eq (by rw [show 25 = 5*5 by decide]; ac_rfl))
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm 2 m,Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul maskBound factor) (Nat.le_of_eq (by unfold loss; ac_rfl))

theorem actual (K : Type) [Field K] (m : Nat) (h : 0 < m) :
    let q := Interface.total 3 * 3^16 - 1
    ∃ u v d, (u+1)*(u+1) ≤ 2*m+3 ∧ (v+1)*(v+1) ≤ 35*m ∧
      Extracts (Tensor.entries K q (3*m)) d ∧
      (27*q^2)^m ≤ loss m u v * (d * 4^m) ∧
      ∀ z, Extracts (Tensor.entries K q (3*m)) z → z * 4^m ≤ 3 * (27*q^2)^m := by
  rw [Interface.enumerated.2.2.2]
  apply finite_sandwich
  · exact Nat.le_trans (by decide : 6 ≤ (28410835860-1 : Nat)^1)
      (Nat.pow_le_pow_right (by decide) h)
  · decide
  · decide

end MedicalHarness.Unified.TensorLower
