import MedicalHarness.Global.OpenReadings
import MedicalHarness.Global.Fragments

/-! 同一校读案共用一个选择。有限乘积只穷举已列参数，不排斥缺文或缺方的其他补全。 -/
namespace MedicalHarness.Global.Interpretation.Alternatives
open MedicalHarness.Global.OpenReadings

variable {I V M : Type}

/-- 在未知位置引入任意取值。保留所有已见投影。 -/
def complete (known : I → Option V) (fill : I → V) (i : I) :=
  (known i).getD (fill i)

theorem complete_iff (known : I → Option V) (v : I → V) :
    Extends known v ↔ ∃ fill, v = complete known fill := by
  constructor
  · intro h
    refine ⟨v,?_⟩
    funext i
    unfold complete
    cases e : known i with
    | none => rfl
    | some a => exact h i a e
  · rintro ⟨fill,rfl⟩ i x e
    simp [complete,e]

/-- 可任选一个可行缺项值并只改变这一处，
    前提是各处约束逐点分离，其他项已有相容赋值。 -/
def Fits (known : I → Option V) (allowed : I → V → Prop) (v : I → V) :=
  Extends known v ∧ ∀ i, allowed i (v i)

theorem vary (known : I → Option V) (allowed : I → V → Prop) (i : I)
    (blank : known i = none) (v : I → V) (model : Fits known allowed v)
    (a : V) (ok : allowed i a) :
    ∃ u, Fits known allowed u ∧ u i = a ∧ ∀ j, j ≠ i → u j = v j := by
  classical
  let u := fun j => if j = i then a else v j
  refine ⟨u,⟨?_,?_⟩,by simp [u],fun j ne => by simp [u,ne]⟩
  · intro j x e
    have ne : j ≠ i := by rintro rfl; simp [blank] at e
    simpa [u,ne] using model.1 j x e
  · intro j
    by_cases h : j = i
    · subst j; simpa [u] using ok
    · simpa [u,h] using model.2 j

theorem cell_projection (known : I → Option V) (allowed : I → V → Prop) (i : I)
    (blank : known i = none) (base : Possible (Fits known allowed)) :
    ExactProjection (allowed i) (Fits known allowed) (fun v => v i) := by
  obtain ⟨v,h⟩ := base
  intro a
  constructor
  · intro ok
    obtain ⟨u,m,e,_⟩ := vary known allowed i blank v h a ok
    exact ⟨u,m,e⟩
  · rintro ⟨u,h,rfl⟩
    exact h.2 i

/-- 条号和条内分支一并取值。可重复，不暗设一证一条。 -/
def SlotMap (n : Nat) (scope : V → Prop) :=
  Fits (fun _ : Fin n => none) (fun _ => scope)

theorem slot_alternatives {n : Nat} (scope : V → Prop) (slot : Fin n)
    {a b : V} (ha : scope a) (hb : scope b) (different : a ≠ b) :
    ∃ left right, SlotMap n scope left ∧ SlotMap n scope right ∧
      left slot = a ∧ right slot = b ∧ left slot ≠ right slot ∧ ∀ j, j ≠ slot → left j = right j := by
  -- 已有见证还须满足出处范围。直接从常值见证作单项替换。
  have init : SlotMap n scope (fun _ => a) :=
    ⟨fun _ _ h => by contradiction, fun _ => ha⟩
  obtain ⟨u,m,e,k⟩ := vary _ _ slot rfl _ init b hb
  exact ⟨_,u,init,m,rfl,e,e.symm ▸ different,fun j ne => (k j ne).symm⟩

/-- 假定候选仅用于试算时，原方的可接受集合仍由另列的书证约束决定。 -/
theorem proposal_boundary (admissible : V → Prop) (query : V → Prop) {yes no : V}
    (py : admissible yes) (pn : admissible no) (y : query yes) (n : ¬query no) :
    Underdetermined admissible query ∧
    ∀ candidates : List V, (∃ x, admissible x ∧ x ∉ candidates) →
      ¬Forced admissible (· ∈ candidates) :=
  ⟨⟨⟨yes,py,y⟩,⟨no,pn,n⟩⟩,fun _ ⟨x,h,k⟩ f => k (f.2 x h)⟩

/-- 可行候选逐案独立时保留任一案的全部取值。不适用于另有跨案依赖的选择。 -/
theorem product_projection {X : I → Type} (ok : ∀ i, X i → Prop)
    (live : ∀ i, ∃ x, ok i x) (i : I) :
    ExactProjection (ok i) (fun p : (j : I) → X j => ∀ j, ok j (p j)) (fun p => p i) := by
  classical
  intro x
  constructor
  · intro h
    let p := fun j => if e : i = j then e ▸ x else Classical.choose (live j)
    refine ⟨p,?_,by simp [p]⟩
    intro j
    by_cases e : i = j
    · subst j; simpa [p] using h
    · simpa [p,e] using Classical.choose_spec (live j)
  · rintro ⟨p,h,rfl⟩
    exact h i

/-- 枚举函数的每列是一个候选域。空域使该组合族为空。 -/
def rows : List (List Nat) → List (List Nat)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (rows rest).map (x :: ·)

def Valid : List (List Nat) → List Nat → Prop
  | [], [] => True
  | xs :: rest, a :: tail => a ∈ xs ∧ Valid rest tail
  | _, _ => False

theorem rows_iff (xs : List (List Nat)) (v : List Nat) :
    v ∈ rows xs ↔ Valid xs v := by
  induction xs generalizing v with
  | nil => cases v <;> simp [rows,Valid]
  | cons a xs ih =>
    cases v <;> simp [rows,Valid,List.mem_flatMap,ih]

theorem row_count (xs : List (List Nat)) :
    (rows xs).length = (xs.map List.length).foldr (· * ·) 1 := by
  induction xs with
  | nil => rfl
  | cons xs rest ih =>
    rw [rows,List.length_flatMap]
    simp only [List.length_map,ih]
    rw [List.map_const',List.sum_replicate_nat]
    rfl

theorem rows_nodup (xs : List (List Nat)) (clean : ∀ x ∈ xs, x.Nodup) :
    (rows xs).Nodup := by
  induction xs with
  | nil => simp [rows]
  | cons x xs ih =>
    have tail := ih (fun a h => clean a (List.mem_cons_of_mem x h))
    rw [rows,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact tail.imp fun h e => h (List.cons.inj e).2
    · apply (clean x (by simp)).imp
      intro a b h l hl r hr e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hl
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
      exact h (List.cons.inj e).1

def families := [[0,1],[0,1,2],[0,1,2],[0,1,2,3],[0,1,2,3,4],[0,1],[0,1,2],[0,1,2,3]]
def raw := families ++ [List.range 8,List.range 4]
def admitted := families ++ [List.range 7,[1,2]]

theorem finite_counts : (rows raw).length = 276480 ∧ (rows admitted).length = 120960 ∧
    (rows raw).Nodup ∧ (rows admitted).Nodup := by
  rw [row_count,row_count]
  exact ⟨rfl,rfl,rows_nodup _ (by decide),rows_nodup _ (by decide)⟩

/-- 七表示三重对齐。醋蜜的两位按原表顺序，恰有一个单计才合三十六。 -/
def accept : List Nat → Prop
  | [pain,count] => pain ≠ 7 ∧ (count = 1 ∨ count = 2)
  | _ => False

theorem selection (xs : List (List Nat)) (v : List Nat) :
    Valid (xs ++ [List.range 7,[1,2]]) v ↔
    Valid (xs ++ [List.range 8,List.range 4]) v ∧ accept (v.drop xs.length) := by
  induction xs generalizing v with
  | nil =>
    rcases v with _ | ⟨x, _ | ⟨y, _ | tail⟩⟩ <;>
      simp [Valid,accept,List.mem_range] <;> omega
  | cons x xs ih =>
    cases v <;> simp [Valid,ih,and_assoc]

theorem admitted_iff (v : List Nat) :
    v ∈ rows admitted ↔ v ∈ rows raw ∧ accept (v.drop 8) := by
  rw [rows_iff,rows_iff]
  exact selection families v

/-- 任一可能的补全只要保持观测，便可和独立的相容参数共同延展。
    若新增跨案方程，则需要逐个基础模型证明其可扩展。 -/
theorem compatible_projection (base : Theory M) (link : M → V → Prop) :
    ExactProjection base (fun z : M × V => base z.1 ∧ link z.1 z.2) Prod.fst ↔
    ∀ m, base m → ∃ v, link m v := by
  constructor
  · intro h m ok
    obtain ⟨⟨a,b⟩,⟨_,k⟩,rfl⟩ := (h m).mp ok
    exact ⟨b,k⟩
  · intro h m
    constructor
    · intro ok
      obtain ⟨v,k⟩ := h m ok
      exact ⟨(m,v),⟨ok,k⟩,rfl⟩
    · rintro ⟨⟨_,_⟩,⟨ok,_⟩,rfl⟩
      exact ok

/-- 未见原方时，候选外的余域不由检索清单决定。只要在该域也允许目标
    的两种值，单独缩到候选外同样不能断定目标。 -/
theorem beyond_list (listed : List V) (acceptable : V → Prop) (goal : V → Prop)
    (yes : ∃ x, acceptable x ∧ x ∉ listed ∧ goal x)
    (no : ∃ x, acceptable x ∧ x ∉ listed ∧ ¬goal x) :
    Underdetermined (fun x => acceptable x ∧ x ∉ listed) goal ∧
    ¬Forced acceptable (· ∈ listed) := by
  obtain ⟨x,hx,nx,y⟩ := yes
  obtain ⟨z,hz,nz,n⟩ := no
  exact ⟨⟨⟨x,⟨hx,nx⟩,y⟩,⟨z,⟨hz,nz⟩,n⟩⟩,fun f => nx (f.2 x hx)⟩

/-- 四证的两种试算共同保留第120、121条。第166条仅见于第一种。
    条内编号零表示不拆，另两个位置按一二日和三四日分计。 -/
def fourA : List (Nat × Nat) := [(23,0),(120,0),(121,0),(166,0)]
def fourB : List (Nat × Nat) := [(23,0),(120,1),(120,2),(121,0)]

theorem four_scope :
    (∀ xs ∈ [fourA,fourB], xs.length = 4 ∧
      120 ∈ xs.map Prod.fst ∧ 121 ∈ xs.map Prod.fst) ∧
    Underdetermined (fun xs => xs ∈ [fourA,fourB]) (fun xs => 166 ∈ xs.map Prod.fst) :=
  ⟨by decide,⟨fourA,by decide,by decide⟩,⟨fourB,by decide,by decide⟩⟩

/-- 三重同一性试验和醋蜜计数的实际开关。两个“否”不表示医学诊断。 -/
theorem switch_meaning (person site time vinegar honey : Bool) :
    accept [4*person.toNat + 2*site.toNat + time.toNat, 2*vinegar.toNat + honey.toNat] ↔
      ¬(person = true ∧ site = true ∧ time = true) ∧ ingredients vinegar honey = 36 := by
  cases person <;> cases site <;> cases time <;> cases vinegar <;> cases honey <;>
    simp [accept,ingredients]

end MedicalHarness.Global.Interpretation.Alternatives
