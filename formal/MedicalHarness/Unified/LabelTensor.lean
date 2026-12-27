import MedicalHarness.Unified.Core
import MedicalHarness.Unified.Irredundance

/-! 医学输入与支持的对应由 unified_labels.py 复算。这里证明可能答案的
    联合表示、各家共同可读的量及所需的同步规模。 -/
namespace MedicalHarness.Unified.LabelTensor

/-! 已知的两种病程。保留 J 的前三诊 a、b、c 与第二诊 W 的 d。
    d 的值另由转属发生在第二段而非第一段这一记录确定。
    其余八位固定。以下只谈给定安排中的可行取值。 -/

def path (_a b c d : Bool) : Prop := if d then c else b

/-- 两次局部判断可复原联合支持。左右见证不必是同一个个体。 -/
theorem pair_join (a b c d : Bool) :
    path a b c d ↔ (∃ z, path a b z d) ∧ (∃ z, path a z c d) := by
  cases d <;> simp [path]

/-- 独立抽取两家整段记录会多出实际不存在的组合。 -/
theorem separate_failure :
    (∃ d, path false false true d) ∧ (∃ a b c, path a b c false) ∧
    ¬path false false true false :=
  ⟨⟨true,rfl⟩,⟨true,true,true,rfl⟩,fun p => Bool.noConfusion p⟩

/-- 同一段 J 可以配两种 W，连通全部已实现的配对。 -/
theorem no_common {X : Type} (j : Bool → Bool → Bool → X) (w : Bool → X)
    (coherent : ∀ a b c d, path a b c d → j a b c = w d) :
    ∀ a b c d, path a b c d → j a b c = w true := by
  intro a b c d ok
  rw [coherent a b c d ok, ←coherent true true true d (by cases d <;> rfl)]
  exact coherent _ _ _ _ rfl

/-- 存起病 J、阶段选择和未被强制的那一诊 J。固定阶段后，另一个值可由转属恢复。 -/
def encode (a b c d : Bool) := (a, d, if d then b else c)
def decode (a d z : Bool) := (a, if d then z else true, if d then true else z, d)

theorem recover (a b c d : Bool) :
    path a b c d ↔
    (let r := encode a b c d; decode r.1 r.2.1 r.2.2 = (a,b,c,d)) := by
  cases d <;> simp [encode,decode,path,eq_comm]

theorem all_digits (a d z : Bool) :
    let r := decode a d z
    path r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
    encode r.1 r.2.1 r.2.2.1 r.2.2.2 = (a,d,z) := by
  cases d <;> exact ⟨rfl,rfl⟩

/-- 日期记录即使完全相同，J 仍有两个自由坐标。 -/
theorem observations_short (d : Bool) (a z x y : Bool) :
    decode a d z = decode x d y ↔ a = x ∧ z = y := by
  refine ⟨fun e => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  have back := (all_digits a d z).2
  rw [e] at back
  have eq := Prod.mk.inj (back.symm.trans (all_digits x d y).2)
  exact ⟨eq.1,(Prod.mk.inj eq.2).2⟩

/-- 第二诊尝试用一个布尔值概括整诊，允许任意函数。其余诊次即使完整保留也会碰撞。 -/
theorem one_bit_short (code : Bool → Bool → Bool) :
    ∃ b d u v, path false b true d ∧ path false u true v ∧
      (b,d) ≠ (u,v) ∧ code b d = code u v := by
  let rows := [(true,false),(true,true),(false,true)]
  have legal : ∀ r ∈ rows, path false r.1 true r.2 := by simp [rows,path]
  apply Classical.byContradiction
  intro no
  have bound := Irredundance.count (xs := rows) (ys := [true,false]) (by unfold rows; decide)
    (fun r b => code r.1 r.2 = b)
    (fun r _ => ⟨code r.1 r.2,by cases code r.1 r.2 <;> simp,rfl⟩)
    (fun r hr s hs _ e d => Classical.byContradiction fun ne =>
      no ⟨_,_,_,_,legal r hr,legal s hs,ne,e.trans d.symm⟩)
  exact (by decide : ¬3 ≤ 2) bound

/-- 三值足够保留第二诊。-/
def second (b d : Bool) : Fin 3 := if d then (if b then 2 else 1) else 0

theorem three_exact (a b c d u v : Bool) (x : path a b c d) (y : path a u c v) :
    second b d = second u v ↔ (b,d) = (u,v) := by
  cases b <;> cases d <;> cases u <;> cases v <;> simp [path, second] at *

/-! 日期缺失的一张观察单。I 是可能的落点，每个落点对应一条可独立触发的判断。
    R 指同类问题的多个记录，group 表示哪些记录必须共用观察单的同一日期。
    这里不假定不同记录临床独立，只讨论满足下式的组合域。 -/
variable {I R G K : Type}

def linked (group : R → G) (x : I → R → Prop) :=
  ∃ day : G → I, ∀ r, x (day (group r)) r

/-- 一组可选日期固定后，各家可分别选自己的完整序列，不按每个位置独立拆开。 -/
def Exact (group : R → G) (box : K → I → (R → Prop) → Prop) :=
  ∀ x, linked group x ↔ ∃ k, ∀ i, box k i (x i)

def byDay (group : R → G) (day : G → I) (i : I) (row : R → Prop) :=
  ∀ r, day (group r) = i → row r

theorem by_day_exact (group : R → G) : Exact (I := I) group (byDay group) := by
  intro x
  constructor
  · rintro ⟨day,ok⟩
    exact ⟨day, fun _ r e => e ▸ ok r⟩
  · rintro ⟨day,ok⟩
    exact ⟨day, fun r => ok _ r rfl⟩

/-- 每种日期安排都取只有该项为真的见证。若两种不同安排能共用一个箱子，
    在它们分歧的那一轮交换整行，即得到该轮一项也不真的组合。 -/
theorem minimum_shared (group : R → G) (used : ∀ g, ∃ r, group r = g)
    (box : K → I → (R → Prop) → Prop) (exactBox : Exact group box) :
    ∃ save : (G → I) → K, ∀ f g, save f = save g → f = g := by
  classical
  let one (f : G → I) (i : I) (r : R) := f (group r) = i
  have existsBox (f : G → I) : ∃ k, ∀ i, box k i (one f i) :=
    (exactBox _).mp ⟨f,fun _ => rfl⟩
  suffices apart : ∀ f g k, (∀ i, box k i (one f i)) → (∀ i, box k i (one g i)) → f = g by
    obtain ⟨save,inj,_⟩ := Core.matching (fun f k => ∀ i, box k i (one f i)) existsBox apart
    exact ⟨save,fun _ _ e => inj e⟩
  intro f g k hf hg
  funext v
  obtain ⟨r,rfl⟩ := used v
  let z := fun i => if f (group r) = i then one g i else one f i
  obtain ⟨day,hit⟩ := (exactBox z).mpr ⟨k,fun i => by
    unfold z
    split
    · exact hg i
    · exact hf i⟩
  have atR := hit r
  unfold z at atR
  split at atR
  · rename_i h
    exact h.trans (Eq.symm atR)
  · rename_i h
    exact False.elim (h atR)

/-- 缺任何一条所问序列，投影便是满的。保留全体真子集仍会错误放入全否。 -/
theorem all_proper (group : R → G) (seen : I → Prop) (miss : ∃ i, ¬seen i)
    (x : I → R → Prop) :
    ∃ y, linked group y ∧ ∀ i, seen i → y i = x i := by
  classical
  obtain ⟨i,h⟩ := miss
  exact ⟨fun k => if seen k then x k else fun _ => True,
    ⟨fun _ => i,fun _ => by simp [h]⟩,fun k p => if_pos p⟩

theorem zero_rejected (group : R → G) (r : R) :
    ¬linked group (fun _ : I => fun _ => False) :=
  fun ⟨_,hit⟩ => hit r

/-- 即使公共读数取任意类型，只要每家能各自恢复它，就只能为常量。 -/
theorem constant_readout {X : Type} (group : R → G)
    (f : I → (R → Prop) → X)
    (agrees : ∀ x, linked group x → ∀ i k, f i (x i) = f k (x k))
    (i k : I) (ne : i ≠ k) (row : R → Prop) :
    f i row = f k (fun _ => True) := by
  classical
  let x := fun j => if j = i then row else fun _ => True
  have ok : linked group x := ⟨fun _ => k,fun _ => by simp [x,Ne.symm ne]⟩
  simpa [x,Ne.symm ne] using agrees x ok i k

theorem same_not_independent :
    ∃ x : Bool → Bool → Prop, linked id x ∧ ¬linked (fun _ => ()) x := by
  refine ⟨fun i r => i = r,⟨id,fun _ => rfl⟩,?_⟩
  rintro ⟨d,p⟩
  exact Bool.noConfusion ((p false).symm.trans (p true))

end MedicalHarness.Unified.LabelTensor
