import MedicalHarness.Global.Interpretation.Alternatives
import MedicalHarness.Global.Books.NJ.Volumes

/-! 十案共享选择的精确投影。另试验跨方计味、题头禁令的传递。
    传递试设不加入原有据联合表。 -/
namespace MedicalHarness.Unified.Readings

open MedicalHarness.Global MedicalHarness.Global.Interpretation.Alternatives
open MedicalHarness.Global.Books.NJ.Volumes

variable {M : Type}

/-- 第六坐标 0 取四斤四两，1 取二斤四两。余坐标沿用原表。
    读法固定在整份模型上。B 可包括任意多例及其共同约束。 -/
def fourJin (r : List Nat) := r[5]? == some 0

def WithReading (B : Theory M) (r : List Nat) (z : M × Assignment) :=
  B z.1 ∧ r ∈ rows raw ∧ accept (r.drop 8) ∧ fits false (fourJin r) False True z.2

/-- 保持整份原赋值，另给同一读法下的跨书计量。B 不得私下锁定另一肝重。 -/
theorem reading_fibre (B : Theory M) (r : List Nat) :
    ExactProjection (fun m => B m ∧ r ∈ rows admitted) (WithReading B r) Prod.fst := by
  intro m
  constructor
  · rintro ⟨hm,hr⟩
    obtain ⟨hv,ha⟩ := (admitted_iff r).mp hr
    exact ⟨(m,model false (fourJin r) 22123),⟨hm,hv,ha,(releases false _).1⟩,rfl⟩
  · rintro ⟨⟨m,_⟩,⟨hm,hv,ha,_⟩,rfl⟩
    exact ⟨hm,(admitted_iff r).mpr ⟨hv,ha⟩⟩

theorem reading_iff (B : Theory M) (r : List Nat) :
    Possible (WithReading B r) ↔ Possible B ∧ r ∈ rows admitted := by
  constructor
  · rintro ⟨z,h⟩
    have m := (reading_fibre B r z.1).mpr ⟨z,h,rfl⟩
    exact ⟨⟨z.1,m.1⟩,m.2⟩
  · rintro ⟨⟨m,hm⟩,hr⟩
    obtain ⟨z,h,_⟩ := (reading_fibre B r m).mp ⟨hm,hr⟩
    exact ⟨z,h⟩

/-- 对原语言的任意问题保真。查询肝重等受读法支配的量须另算。 -/
theorem old_questions (B q : Theory M) {r : List Nat} (hr : r ∈ rows admitted) :
    Forced B q ↔ Forced (WithReading B r) (q ∘ Prod.fst) := by
  have e : ExactProjection B (WithReading B r) Prod.fst := by
    intro m
    simpa only [hr,and_true] using (reading_fibre B r m)
  exact projection_forced e q

/-- 若旧模型已观测到五脏合重，只能延拓匹配的分支。 -/
theorem measured_iff (B : Theory M) (r : List Nat) (n : Nat) :
    Possible (fun z => WithReading B r z ∧ z.2.totalLiang = n) ↔
    Possible B ∧ r ∈ rows admitted ∧ n = liver (fourJin r) + 115 := by
  constructor
  · rintro ⟨z,h,hn⟩
    obtain ⟨hb,hr⟩ := (reading_iff B r).mp ⟨z,h⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,ht,_,_⟩ := h.2.2.2
    exact ⟨hb,hr,hn.symm.trans (ht.trans (congrArg (· + 115) hl))⟩
  · rintro ⟨⟨m,hm⟩,hr,rfl⟩
    obtain ⟨hv,ha⟩ := (admitted_iff r).mp hr
    exact ⟨(m,model false (fourJin r) 22123),⟨hm,hv,ha,(releases false _).1⟩,rfl⟩

/-- 读法贯穿各处，不能一处取四斤而另一处取二斤。 -/
theorem mixed_mass_impossible (B : Theory M) (r : List Nat) :
    ¬∃ z, WithReading B r z ∧ z.2.liverLiang = 68 ∧ z.2.totalLiang = 151 := by
  rintro ⟨z,h,hl,ht⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hs,_,_⟩ := h.2.2.2
  omega

/-- 主列各计一味。两项可另计的是处理药材用的液体、和丸用的蜜。
    两种跨方同计假设可独立撤去，并不等同苦酒与高米醋。 -/
def Counting (process binder : Prop) (v h u k : Bool) :=
  35 + v.toNat + h.toNat = 36 ∧ 10 + u.toNat + k.toNat = 10 ∧
  (process → v = u) ∧ (binder → h = k)

theorem counting_fibre (process binder : Prop) (v h : Bool) :
    (∃ u k, Counting process binder v h u k) ↔
      v ≠ h ∧ (process → v = false) ∧ (binder → h = false) := by
  constructor
  · rintro ⟨u,k,h1,h2,p,b⟩
    have both : u = false ∧ k = false := by cases u <;> cases k <;> simp_all
    exact ⟨(OpenReadings.vinegar_honey v h).mp h1,fun t => (p t).trans both.1,
      fun t => (b t).trans both.2⟩
  · rintro ⟨ne,p,b⟩
    exact ⟨false,false,(OpenReadings.vinegar_honey v h).mpr ne,rfl,p,b⟩

theorem counting_iff (process binder : Prop) :
    (∃ v h u k, Counting process binder v h u k) ↔ ¬(process ∧ binder) := by
  simp only [counting_fibre]
  constructor
  · rintro ⟨v,h,ne,p,b⟩ ⟨hp,hb⟩
    exact ne ((p hp).trans (b hb).symm)
  · intro ok
    by_cases hp : process
    · exact ⟨false,true,by decide,fun _ => rfl,fun hb => (ok ⟨hp,hb⟩).elim⟩
    · exact ⟨true,false,by decide,fun h => (hp h).elim,fun _ => rfl⟩

/-- 两个总数、两个跨方同计要求，逐项撤一。前两项撤去时只解除合数方程。 -/
theorem counting_releases :
    (35 + 0 + 0 ≠ 36 ∧ 10 + 0 + 0 = 10) ∧
    (35 + 1 + 0 = 36 ∧ 10 + 1 + 0 ≠ 10) ∧
    Counting False True true false false false ∧
    Counting True False false true false false := by simp [Counting]

/-- 位置 1 只单计蜜，2 只单计醋。跨方联系分别限制同一个第十坐标。 -/
def keep (process binder : Bool) : List Nat :=
  (if binder then [] else [1]) ++ (if process then [] else [2])

def linked (process binder : Bool) :=
  families ++ [List.range 7,keep process binder]

def assigned (process binder : Bool) (code : Option Nat) :=
  ∃ v h u k, Counting (process = true) (binder = true) v h u k ∧
    code = some (2 * v.toNat + h.toNat)

theorem keep_iff (p b : Bool) (c : Nat) :
    c ∈ keep p b ↔ c ∈ [1,2] ∧ assigned p b (some c) := by
  constructor
  · intro hc
    cases p <;> cases b <;> simp [keep] at hc
    · rcases hc with rfl | rfl
      · exact ⟨by decide,false,true,false,false,by simp [Counting],rfl⟩
      · exact ⟨by decide,true,false,false,false,by simp [Counting],rfl⟩
    · subst c; exact ⟨by decide,true,false,false,false,by simp [Counting],rfl⟩
    · subst c; exact ⟨by decide,false,true,false,false,by simp [Counting],rfl⟩
  · rintro ⟨_,v,h,u,k,t,e⟩
    have ok := (counting_fibre _ _ v h).mp ⟨u,k,t⟩
    cases p <;> cases b <;> cases v <;> cases h <;> simp_all [keep]

theorem linked_selection (p b : Bool) (xs : List (List Nat)) (r : List Nat) :
    Valid (xs ++ [List.range 7,keep p b]) r ↔
    Valid (xs ++ [List.range 7,[1,2]]) r ∧ assigned p b r[xs.length + 1]? := by
  induction xs generalizing r with
  | nil =>
    rcases r with _ | ⟨x, _ | ⟨y, _ | tail⟩⟩ <;>
      simp [Valid,keep_iff,and_assoc]
  | cons x xs ih => cases r <;> simp [Valid,ih,and_assoc]

theorem linked_iff (B : Theory M) (p b : Bool) (r : List Nat) :
    Possible (fun z => WithReading B r z ∧ assigned p b r[9]?) ↔
    Possible B ∧ r ∈ rows (linked p b) := by
  have key : r ∈ rows (linked p b) ↔ r ∈ rows admitted ∧ assigned p b r[9]? := by
    rw [rows_iff,rows_iff]
    exact linked_selection p b families r
  rw [key]
  constructor
  · rintro ⟨z,h,t⟩
    obtain ⟨ok,hr⟩ := (reading_iff B r).mp ⟨z,h⟩
    exact ⟨ok,hr,t⟩
  · rintro ⟨ok,hr,t⟩
    obtain ⟨z,h⟩ := (reading_iff B r).mpr ⟨ok,hr⟩
    exact ⟨z,h,t⟩

theorem linked_counts (p b : Bool) :
    (rows (linked p b)).Nodup ∧
    (rows (linked p b)).length = (if b then 0 else 60480) + (if p then 0 else 60480) := by
  constructor
  · apply rows_nodup; cases p <;> cases b <;> decide
  · rw [row_count]; cases p <;> cases b <;> rfl

/-- 不痛和注文的痛须在同人同部同时才相抵。观察取值是同一函数。 -/
theorem pain_iff {A : Type} (x y : A) :
    (∃ pain : A → Prop, ¬pain x ∧ pain y) ↔ x ≠ y := by
  constructor
  · rintro ⟨pain,no,yes⟩ rfl
    exact no yes
  · exact fun ne => ⟨(· = y),ne,rfl⟩

/-- 题头是否传递到所回指的每条同次决定，另作开关。若有对应前件实例，
    〔166〕的当吐与题头传下来的禁吐不能同立。 -/
def TitleTest (takes applies required exclusive : Prop) :=
  ∃ trigger advise forbid : Prop, (required → trigger) ∧ (trigger → advise) ∧
    (takes → applies → trigger → forbid) ∧ (exclusive → advise → ¬forbid)

theorem title_iff (takes applies required exclusive : Prop) :
    TitleTest takes applies required exclusive ↔ ¬(takes ∧ applies ∧ required ∧ exclusive) := by
  constructor
  · rintro ⟨_,_,_,t,a,f,e⟩ ⟨ht,ha,hr,he⟩
    exact e he (a (t hr)) (f ht ha (t hr))
  · intro no
    exact ⟨required,required,takes ∧ applies ∧ required,id,id,fun x y z => ⟨x,y,z⟩,
      fun h _ t => no ⟨t.1,t.2.1,t.2.2,h⟩⟩

theorem four_projection (xs : List (Nat × Nat)) (hx : xs ∈ [fourA,fourB]) :
    TitleTest (166 ∈ xs.map Prod.fst) True True True ↔ xs = fourB := by
  rw [title_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> decide

end MedicalHarness.Unified.Readings
