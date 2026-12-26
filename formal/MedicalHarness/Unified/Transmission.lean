import MedicalHarness.Global.Moisture
import MedicalHarness.Studies.X05
import MedicalHarness.Global.Books.Materials

/-! 源流、转述和采纳三层分开。L 为出现位置，Q 为已经核定论域的命题，
    R 为问题所需的出处单位。只沿明确允许传递该命题的边追溯。 -/
namespace MedicalHarness.Unified.Transmission

open MedicalHarness.Global

variable {L Q R : Type}

structure Register (L Q R : Type) where
  base : L → Q → R → Prop
  keeps : L → L → Q → Prop

/-- 转引须有有限的来源链。环引不可凭空产生来源。 -/
inductive From (d : Register L Q R) (q : Q) (r : R) : L → Prop where
  | original {l} : d.base l q r → From d q r l
  | via {l k} : From d q r l → d.keeps l k q → From d q r k

variable (d : Register L Q R) (q : Q) (r : R)

theorem grounded {l : L} (h : From d q r l) : ∃ k, d.base k q r := by
  induction h with
  | original b => exact ⟨_,b⟩
  | via _ _ ih => exact ih

theorem least {p : L → Prop} (init : ∀ k, d.base k q r → p k)
    (step : ∀ k l, p k → d.keeps k l q → p l) {l} (h : From d q r l) : p l := by
  induction h with
  | original b => exact init _ b
  | via _ a ih => exact step _ _ ih a

/-- 归属按命题及出处计，不按传播路径计。同一位置可以有不止一项内容。 -/
def Evidence (s : L → Prop) := ∃ l, s l ∧ From d q r l

def add (s : L → Prop) (l : L) : L → Prop := fun x => s x ∨ x = l

theorem extra (s : L → Prop) (l : L) :
    Evidence d q r (add s l) ↔ Evidence d q r s ∨ From d q r l := by
  simp [Evidence,add,or_and_right,exists_or]

/-- 对任何其余材料，交换两处后保留全部出处答案恰须各自可追到相同的根。 -/
theorem exchange (a b : L) :
    (∀ s q' r', Evidence d q' r' (add s a) ↔ Evidence d q' r' (add s b)) ↔
    ∀ q' r', From d q' r' a ↔ From d q' r' b := by
  constructor
  · intro f x y
    simpa [Evidence,add] using f (fun _ => False) x y
  · intro h s x y
    rw [extra,extra,h x y]

/-- 可查到某说与把该说当作本次规律分开。选择采纳时仍要保留同一出处和读法。 -/
def Applied (s : L → Prop) (endorse : L → Q → Prop) :=
  ∃ l, s l ∧ From d q r l ∧ endorse l q

theorem reported (s : L → Prop) (e : L → Q → Prop) (h : Applied d q r s e) :
    Evidence d q r s := by
  obtain ⟨l,a,b,_⟩ := h
  exact ⟨l,a,b⟩

/-- 仅有引文相同，若采纳在位置上不一致，就不能交换同一条规律。 -/
theorem different_stance (a b : L) (e : L → Q → Prop)
    (same : ∀ x y, From d x y a ↔ From d x y b) (h : From d q r a)
    (yes : e a q) (no : ¬e b q) :
    Evidence d q r (· = a) ∧ Evidence d q r (· = b) ∧
    Applied d q r (· = a) e ∧ ¬Applied d q r (· = b) e := by
  refine ⟨⟨a,rfl,h⟩,⟨b,rfl,(same q r).mp h⟩,⟨a,rfl,h,yes⟩,?_⟩
  rintro ⟨_,rfl,_,x⟩
  exact no x

/-- 未知的源流只在给定的读法族内比较。一个共同见证不足以宣称两路独立。 -/
def TwoOrigins (s : L → Prop) :=
  ∃ a b, a ≠ b ∧ Evidence d q a s ∧ Evidence d q b s

/-- 两处同一命题，一处确定根，另一处只在已证另有根时贡献第二来源。 -/
theorem two_sites {a b : L} (only : ∀ x, From d q x a ↔ x = r) :
    TwoOrigins d q (fun l => l = a ∨ l = b) ↔ ∃ u, u ≠ r ∧ From d q u b := by
  constructor
  · rintro ⟨u,v,ne,⟨_,hu,h⟩,⟨_,hv,k⟩⟩
    by_cases p : u = r
    · have nv : v ≠ r := fun w => ne (p.trans w.symm)
      rcases hv with rfl | rfl
      · exact (nv ((only _).mp k)).elim
      · exact ⟨v,nv,k⟩
    · rcases hu with rfl | rfl
      · exact (p ((only _).mp h)).elim
      · exact ⟨u,p,h⟩
  · rintro ⟨u,n,f⟩
    exact ⟨u,r,n,⟨b,.inr rfl,f⟩,a,.inl rfl,(only r).mpr rfl⟩

/-- 八个位置仅用于核对题目，不进入医学谓词。顺序见文献表。 -/
inductive Place where
  | first | consequence | explicitLi | parallelLi
  | advise | longWu | shortWu | exceptionWu
  deriving DecidableEq

open Place

/-- 固定四处原文，李氏两处任选一，吴氏两处任选一。
    另问明确引书或“发汗则病痉”时，候选位置相应收窄。 -/
def Needs (named spasm : Prop) (s : Place → Prop) :=
  s first ∧ s consequence ∧ s advise ∧ s exceptionWu ∧
  (s explicitLi ∨ (¬named ∧ s parallelLi)) ∧ (s longWu ∨ (¬spasm ∧ s shortWu))

def packet (u v : Place) := [first,consequence,advise,exceptionWu,u,v]

def Allowed (named spasm : Prop) (u v : Place) :=
  (u = explicitLi ∨ (¬named ∧ u = parallelLi)) ∧
  (v = longWu ∨ (¬spasm ∧ v = shortWu))

theorem coverage (n t : Prop) (s : Place → Prop) :
    Needs n t s ↔ ∃ u v, Allowed n t u v ∧ ∀ x ∈ packet u v, s x := by
  constructor
  · rintro ⟨a,b,c,e,h,k⟩
    rcases h with m|⟨p,m⟩ <;> rcases k with l|⟨r,l⟩
    · exact ⟨explicitLi,longWu,⟨.inl rfl,.inl rfl⟩,by simp [packet,a,b,c,e,m,l]⟩
    · exact ⟨explicitLi,shortWu,⟨.inl rfl,.inr ⟨r,rfl⟩⟩,by simp [packet,a,b,c,e,m,l]⟩
    · exact ⟨parallelLi,longWu,⟨.inr ⟨p,rfl⟩,.inl rfl⟩,by simp [packet,a,b,c,e,m,l]⟩
    · exact ⟨parallelLi,shortWu,⟨.inr ⟨p,rfl⟩,.inr ⟨r,rfl⟩⟩,by simp [packet,a,b,c,e,m,l]⟩
  · rintro ⟨u,v,⟨h,k⟩,z⟩
    simp only [packet,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at z
    obtain ⟨a,b,c,e,m,l⟩ := z
    refine ⟨a,b,c,e,?_,?_⟩ <;> grind only

theorem six_different {n t : Prop} {u v : Place} (h : Allowed n t u v) :
    (packet u v).Nodup ∧ (packet u v).length = 6 := by
  rcases h with ⟨rfl|⟨_,rfl⟩,rfl|⟨_,rfl⟩⟩ <;> decide

theorem distinct_bound {α : Type} [DecidableEq α] (chosen xs : List α)
    (nd : chosen.Nodup) (sub : ∀ x ∈ chosen, x ∈ xs) : chosen.length ≤ xs.length := by
  induction chosen generalizing xs with
  | nil => simp
  | cons a as ih =>
    have m := sub a (by simp)
    obtain ⟨no,rem⟩ := List.nodup_cons.mp nd
    have rest : ∀ x ∈ as, x ∈ xs.erase a := by
      intro x hx
      have neq : x ≠ a := by intro e; subst x; exact no hx
      exact (List.mem_erase_of_ne neq).mpr (sub x (List.mem_cons_of_mem _ hx))
    have bound := ih _ rem rest
    rw [List.length_erase_of_mem m] at bound
    have pos := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem six_required (n t : Prop) (xs : List Place) (h : Needs n t (· ∈ xs)) :
    6 ≤ xs.length := by
  obtain ⟨u,v,a,b⟩ := (coverage _ _ _).mp h
  obtain ⟨nd,len⟩ := six_different a
  rw [← len]
  exact distinct_bound _ _ nd b

/-- 每组都足够，且撤去任何一处都不够。结合 coverage 得到全部极小组。 -/
theorem packets_minimal (n t : Prop) (u v : Place) (h : Allowed n t u v) :
    Needs n t (· ∈ packet u v) ∧ ∀ x ∈ packet u v, ¬Needs n t (· ∈ (packet u v).erase x) := by
  refine ⟨(coverage _ _ _).mpr ⟨u,v,h,fun _ => id⟩,?_⟩
  intro x m e
  have low := six_required _ _ _ e
  rw [List.length_erase_of_mem m, (six_different h).2] at low
  exact (by decide : ¬6 ≤ 6 - 1) low

/-- 转引保留两条季节命题，并不保证注家按两条全称命题联合使用。 -/
theorem winter_switch :
    ∃ c, Studies.X05.qualified c ∧ Studies.X05.linked c ∧
      c.cold 0 ∧ c.stored 0 ∧
      Studies.WB00B.ExceptionReading (c.cold 0) (c.stored 0) (c.illWarm 1) ∧
      ¬Studies.WB00B.Literal (c.cold 0) (c.stored 0) (c.illWarm 1) := by
  obtain ⟨a,b,h,k,_⟩ := Studies.X05.exemption
  exact ⟨_,a,b,h,k,Studies.X05.transfer_exception a b 0,fun r => Studies.WB00B.conflict r h k⟩

/-- 两处湿家转述至少保留一处就能核实报告。采纳和明否兼寒另给。
    固定湿家身烦疼、同人同法同次、宜禁互斥并启用兼寒例外。 -/
def wetSetting (accept nonCold : Prop) : Moisture.Setting :=
  ⟨True,True,True,nonCold,True,True,True,accept,True⟩

theorem wet_switch (a b accept nc : Prop) :
    Possible (Moisture.TheoryAt (wetSetting ((a ∨ b) ∧ accept) nc)) ↔
      ¬((a ∨ b) ∧ accept ∧ nc) := by
  rw [Moisture.decision_iff]
  simp [Moisture.clash,wetSetting,and_assoc]


/-- 张氏引仲景的宿食治法。some false 为伤寒，some true 为金匮，none 为张氏。
    追到哪一书和两书是否另有不同来源，都是待验选项。只比较所引共句。 -/
def lineage (distinct source : Bool) : Register (Option Bool) Unit Bool where
  base l _ u := (l = some false ∧ u = false) ∨ (l = some true ∧ u = distinct)
  keeps l k _ := l = some source ∧ k = none

def root (distinct : Bool) (l : Option Bool) (source : Bool) :=
  l.getD source && distinct

theorem trace_iff (distinct source u : Bool) (l : Option Bool) :
    From (lineage distinct source) () u l ↔ u = root distinct l source := by
  have main (b : Bool) : From (lineage distinct source) () (b && distinct) (some b) := by
    cases b
    · exact .original (.inl ⟨rfl,rfl⟩)
    · exact .original (.inr ⟨rfl,by simp⟩)
  constructor
  · intro h
    induction h with
    | original w =>
      rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [root]
    | via _ e ih =>
      rcases e with ⟨rfl,rfl⟩
      exact ih
  · rintro rfl
    cases l with
    | none => exact .via (main source) ⟨rfl,rfl⟩
    | some b => exact main b

theorem quoted_once (distinct source : Bool) :
    ¬TwoOrigins (lineage distinct source) ()
      (fun l => l = some source ∨ l = none) := by
  rw [two_sites _ _ _ (trace_iff distinct source · (some source))]
  simp [trace_iff,root]

/-- 两个现存平行位置若归于同一根，转引再多也不产生第二根。 -/
theorem origin_uncertainty (distinct source : Bool) :
    TwoOrigins (lineage distinct source) () (fun _ => True) ↔ distinct = true := by
  constructor
  · rintro ⟨a,b,d,⟨l,_,h⟩,⟨k,_,j⟩⟩
    cases distinct with
    | false =>
      simp [trace_iff,root] at h j
      exact (d (h.trans j.symm)).elim
    | true => rfl
  · rintro rfl
    exact ⟨false,true,Bool.false_ne_true,⟨some false,trivial,.original (.inl ⟨rfl,rfl⟩)⟩,
      some true,trivial,.original (.inr ⟨rfl,rfl⟩)⟩

/-- 底本芍药的毒性与吴氏所引“无毒”另作对照。沿用有据背景、采信、
    同范围、相斥的既有形式。这里不从“苦平”引出任何毒性。 -/
theorem peony (accept same exclusive : Bool) :
    Studies.BCCore.has Studies.BC121.rows ⟨130,.main,"芍藥",.toxicity,"","","有小毒"⟩ = true ∧
    ((∃ reportedHere appliedHere, Books.Materials.Nature accept same exclusive reportedHere appliedHere)
      ↔ ¬(accept = true ∧ same = true ∧ exclusive = true)) :=
  ⟨by decide, Books.Materials.nature_iff _ _ _⟩


/-- 采纳也能给出双向交换判据。比较时连发言者的采纳条件一起带入。 -/
theorem applied_exchange (e : L → Q → Prop) (a b : L) :
    (∀ s x y, Applied d x y (add s a) e ↔ Applied d x y (add s b) e) ↔
      ∀ x y, (From d x y a ∧ e a x) ↔ (From d x y b ∧ e b x) := by
  constructor
  · intro h x y
    simpa [Applied,add] using h (fun _ => False) x y
  · intro h s x y
    simp only [Applied,add,or_and_right,exists_or,exists_eq_left,h x y]

/-- 《难经》任病原句按并列后件读。省去内苦结只保留男女两分支。
    同一证明也适用于“肾先绝”蕴含肾绝时省去先后限制的局部比较。 -/
theorem omitted_conclusion (guard retained more : Prop) :
    ((guard → retained ∧ more) ↔ ((guard → retained) ∧ (guard → more))) ∧
    (((guard → retained) → (guard → retained ∧ more)) ↔
      (guard → retained → more)) := by
  grind only

theorem omitted_not_negative (more : Prop) :
    ∃ g r : Prop, g ∧ (g → r) ∧ ((g → r ∧ more) ↔ more) :=
  ⟨True,True,trivial,id,by simp⟩


open MedicalHarness.Studies.WBCore

/-- 不改动底本，问两个读法在什么证据域上能对第五证给出相同禁刺依据。 -/
theorem fifth_domain (D : List String → Prop) :
    (∀ g, D g →
       ("不可刺" ∈ answers (Books.WB.fifth false) g ↔
        "不可刺" ∈ answers Studies.X16.earlier g)) ↔
    (∀ g, D g → "热病" ∈ g → "呕" ∈ g → "下血" ∈ g →
       ("汗大出" ∈ g ↔ "汗不出" ∈ g)) := by
  simp only [Books.WB.fifth_exact, ← Studies.X16.same_inputs, Studies.X16.exact_condition]
  simp only [Bool.false_eq_true,if_false]
  constructor
  · intro h g a
    have k := h g a
    grind only
  · intro h g a
    have k := h g a
    grind only

/-- 一次诊察两项汗证相斥，若两读法还一致，就无法在这一域激活第五条。 -/
theorem fifth_silent (D : List String → Prop)
    (consistent : ∀ g, D g → "汗大出" ∈ g → "汗不出" ∉ g)
    (same : ∀ g, D g → ("不可刺" ∈ answers (Books.WB.fifth false) g ↔
      "不可刺" ∈ answers Studies.X16.earlier g)) :
    ∀ g, D g → "不可刺" ∉ answers Studies.X16.earlier g := by
  intro g a h
  have x := (same g a).mpr h
  rw [Books.WB.fifth_exact] at x
  rw [← Studies.X16.same_inputs, Studies.X16.exact_condition] at h
  exact consistent g a x.2.1 h.2.1

end MedicalHarness.Unified.Transmission
