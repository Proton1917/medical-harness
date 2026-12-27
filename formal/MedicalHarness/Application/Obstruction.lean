import MedicalHarness.Unified.Core
import MedicalHarness.Studies.SHMoreSteps

/-! 一次决定可以有多个有据方案。先在解释域内找无共同方案的极小子组，
    再研究哪些实际报告仍可能覆盖整组。 -/
namespace MedicalHarness.Application.Obstruction

open MedicalHarness.Global MedicalHarness.Unified

universe u v w t
variable {X : Type u} {A : Type v} {V : Type w} {Q : Type t}
variable (ok : X → A → Prop) (T : X → Prop)

def Common := ∃ a, ∀ x, T x → ok x a

/-- 空解释域单列。即使方案类型为空，也不把空解释域当作阻碍。 -/
def Block := Possible T ∧ ¬Common ok T

def Minimal := Block ok T ∧
  ∀ S : X → Prop, (∀ x, S x → T x) → Block ok S → ∀ x, T x → S x

/-- 逐项试删。已经决定保留的项在余下的每个受阻子组中都不可再删。 -/
private theorem shrink (todo : List X) (bad : Block ok T)
    (locked : ∀ S : X → Prop, (∀ x, S x → T x) → Block ok S →
      ∀ x, T x → x ∉ todo → S x) :
    ∃ B : X → Prop, (∀ x, B x → T x) ∧ Minimal ok B := by
  induction todo generalizing T with
  | nil => exact ⟨T,fun _ => id,bad,fun S sub b x h => locked S sub b x h (by simp)⟩
  | cons y ys ih =>
    by_cases del : ∃ S : X → Prop, (∀ x, S x → T x) ∧ Block ok S ∧ ¬S y
    · obtain ⟨S,sub,b,missing⟩ := del
      have rest : ∀ U : X → Prop, (∀ x, U x → S x) → Block ok U →
          ∀ x, S x → x ∉ ys → U x := by
        intro U part h x hx n
        apply locked U (fun z hz => sub z (part z hz)) h x (sub x hx)
        exact fun he => (List.mem_cons.mp he).elim (fun e => missing (e ▸ hx)) n
      obtain ⟨B,inside,m⟩ := ih S b rest
      exact ⟨B,fun z hz => sub z (inside z hz),m⟩
    · apply ih T bad
      intro U sub b x hx n
      by_cases e : x = y
      · subst x
        exact Classical.byContradiction fun miss => del ⟨U,sub,b,miss⟩
      · exact locked U sub b x hx (by simp [e,n])

theorem minimal_exists (rows : List X) (cover : ∀ x, T x → x ∈ rows) (bad : Block ok T) :
    ∃ B : X → Prop, (∀ x, B x → T x) ∧ Minimal ok B :=
  shrink ok T rows bad fun _ _ _ x hx n => (n (cover x hx)).elim

/-- 解释可以无限。只需有一行可用的方案是有限的，先为该行每一方案取一个反例。 -/
theorem finite_anchor (x : X) (hx : T x) (choices : List A)
    (cover : ∀ a, ok x a → a ∈ choices) (bad : ¬Common ok T) :
    ∃ B : X → Prop, (∀ z, B z → T z) ∧ Minimal ok B ∧
      ∃ rows : List X, rows.length ≤ choices.length + 1 ∧ ∀ z, B z → z ∈ rows := by
  have fails (a : A) : ∃ y, T y ∧ ¬ok y a := by
    apply Classical.byContradiction
    exact fun n => bad ⟨a,fun y hy => Classical.byContradiction fun h => n ⟨y,hy,h⟩⟩
  obtain ⟨f,h⟩ := (Core.fixed (fun a y => T y ∧ ¬ok y a)).mpr fails
  let rows := x :: choices.map f
  have side : ∀ y ∈ rows, T y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | k
    · exact hx
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp k
      exact (h a).1
  have no : Block ok (· ∈ rows) := by
    refine ⟨⟨x,List.mem_cons_self⟩,?_⟩
    rintro ⟨a,u⟩
    exact (h a).2 (u _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨a,cover a (u x List.mem_cons_self),rfl⟩)))
  obtain ⟨B,inside,m⟩ := minimal_exists ok _ rows (fun _ => id) no
  exact ⟨B,fun z hz => side z (inside z hz),m,rows,by simp [rows],inside⟩

/-- 删一行后可取的方案恰被该行挡住。因此不同的行需要不同的见证方案。
    存在这种单射同时给出任一极小组的大小上界。 -/
theorem private_choices [Nonempty A] (h : Minimal ok T) :
    ∃ f : {x // T x} → A, Function.Injective f ∧
      ∀ x, ¬ok x.val (f x) ∧ ∀ y, T y → y ≠ x.val → ok y (f x) := by
  apply Core.matching (fun (x : {x // T x}) a =>
    ¬ok x.val a ∧ ∀ y, T y → y ≠ x.val → ok y a)
  · intro x
    have live : Common ok (fun y => T y ∧ y ≠ x.val) := by
      apply Classical.byContradiction
      intro miss
      have ne : Possible (fun y => T y ∧ y ≠ x.val) := by
        apply Classical.byContradiction
        exact fun n => miss ⟨Classical.ofNonempty,fun y hy => (n ⟨y,hy⟩).elim⟩
      exact (h.2 _ (fun _ e => e.1) ⟨ne,miss⟩ _ x.property).2 rfl
    obtain ⟨a,good⟩ := live
    refine ⟨a,fun hx => h.1.2 ⟨a,?_⟩,fun y hy ne => good y ⟨hy,ne⟩⟩
    intro y hy
    by_cases e : y = x.val
    · exact e.symm ▸ hx
    · exact good y ⟨hy,e⟩
  · intro j k _ hj hk
    exact Subtype.ext (Classical.byContradiction fun n => hj.1 (hk.2 _ j.property n))

/-- 上界可以达到。去掉任意一行，就可用与被删行同号的方案。 -/
theorem sharp (D : Type u) [Nonempty D] :
    Minimal (fun x a : D => x ≠ a) (fun _ => True) := by
  refine ⟨⟨⟨Classical.ofNonempty,trivial⟩,fun ⟨a,h⟩ => h a trivial rfl⟩,?_⟩
  intro S _ b x _
  exact Classical.byContradiction fun n => b.2 ⟨x,fun y hy e => n (e ▸ hy)⟩

theorem pairs_fail :
    (∀ x y : Fin 3, ∃ a : Fin 3, x ≠ a ∧ y ≠ a) ∧
    Minimal (fun x a : Fin 3 => x ≠ a) (fun _ => True) :=
  ⟨by decide,sharp _⟩

theorem singleton (x : X) :
    Minimal ok (· = x) ↔ ¬∃ a, ok x a := by
  constructor
  · rintro m ⟨a,h⟩
    exact m.1.2 ⟨a,fun _ e => e.symm ▸ h⟩
  · refine fun n => ⟨⟨⟨x,rfl⟩,fun ⟨a,h⟩ => n ⟨a,h x rfl⟩⟩,?_⟩
    rintro S sub ⟨⟨y,hy⟩,_⟩ z rfl
    exact sub y hy ▸ hy

/-- 只在能出现的报告上选择，一个读数可以是整组互相关联的报告。 -/
def Selects (R : X → V → Prop) :=
  ∃ f : {r // Reachable T (fun x => R x r)} → A,
    ∀ r x, T x → R x r.val → ok x (f r)

theorem selection_iff (R : X → V → Prop) :
    Selects ok T R ↔ ∀ r, Reachable T (fun x => R x r) →
      Common ok (fun x => T x ∧ R x r) := by
  unfold Selects
  rw [Core.fixed (fun (r : {r // Reachable T (fun x => R x r)}) a =>
    ∀ x, T x → R x r.val → ok x a)]
  constructor
  · intro h r hr
    obtain ⟨a,g⟩ := h ⟨r,hr⟩
    exact ⟨a,fun x hx => g x hx.1 hx.2⟩
  · intro h r
    obtain ⟨a,g⟩ := h r.val r.property
    exact ⟨a,fun x t p => g x ⟨t,p⟩⟩

/-- 报告关系不要求各项独立。每一极小组都必须没有全组共享的报告。 -/
theorem obstruction_iff (R : X → V → Prop)
    (extract : ∀ U : X → Prop, (∀ x, U x → T x) → Block ok U →
      ∃ B : X → Prop, (∀ x, B x → U x) ∧ Minimal ok B) :
    Selects ok T R ↔ ∀ B : X → Prop, (∀ x, B x → T x) → Minimal ok B →
      ¬∃ r, ∀ x, B x → R x r := by
  rw [selection_iff]
  constructor
  · rintro h B sub m ⟨r,g⟩
    obtain ⟨z,hz⟩ := m.1.1
    obtain ⟨a,u⟩ := h r ⟨z,sub z hz,g z hz⟩
    exact m.1.2 ⟨a,fun x hx => u x ⟨sub x hx,g x hx⟩⟩
  · intro h r hr
    apply Classical.byContradiction
    intro miss
    obtain ⟨B,sub,m⟩ := extract (fun x => T x ∧ R x r) (fun _ hx => hx.1) ⟨hr,miss⟩
    exact h B (fun x hx => (sub x hx).1) m ⟨r,fun x hx => (sub x hx).2⟩

/-- 各行方案有限，解释域可以无限。 -/
theorem finite_choices_iff (R : X → V → Prop)
    (finite : ∀ x, T x → ∃ choices : List A, ∀ a, ok x a → a ∈ choices) :
    Selects ok T R ↔ ∀ B : X → Prop, (∀ x, B x → T x) → Minimal ok B →
      ¬∃ r, ∀ x, B x → R x r := by
  apply obstruction_iff
  rintro U sub ⟨⟨x,hx⟩,bad⟩
  obtain ⟨choices,c⟩ := finite x (sub x hx)
  obtain ⟨B,inside,m,_⟩ := finite_anchor ok U x hx choices c bad
  exact ⟨B,inside,m⟩

/-- 解释有限时对方案库不加有限性要求。 -/
theorem finite_iff (R : X → V → Prop) (rows : List X) (cover : ∀ x, T x → x ∈ rows) :
    Selects ok T R ↔ ∀ B : X → Prop, (∀ x, B x → T x) → Minimal ok B →
      ¬∃ r, ∀ x, B x → R x r := by
  exact obstruction_iff ok T R fun U sub => minimal_exists ok U rows
    (fun x hx => cover x (sub x hx))

theorem impossible (R : X → V → Prop) (x : X) (hx : T x) (reported : ∃ r, R x r)
    (none : ¬∃ a, ok x a) : ¬Selects ok T R := by
  obtain ⟨r,hr⟩ := reported
  rintro ⟨f,h⟩
  exact none ⟨_,h ⟨r,x,hx,hr⟩ x hx hr⟩

/-- 每行恰有一个目标值时，选择一项退化为已有的唯一恢复判据。 -/
theorem recovery (p : X → V) (q : X → A) :
    Selects (fun x a => a = q x) T (fun x r => p x = r) ↔ Core.Determines T p q := by
  rw [←Core.on_image]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun x hx => h ⟨_,x,hx,rfl⟩ x hx rfl⟩
  · rintro ⟨f,h⟩
    refine ⟨f,?_⟩
    rintro ⟨r,_⟩ x hx e
    change p x = r at e
    subst r
    exact h x hx

variable (read : Q → X → V)

def Reports (qs : List Q) (x : X) (r : Q → V) := ∀ q ∈ qs, read q x = r q

/-- 确定读数只要求某一操作在组内有两个不同答复。 -/
theorem split_iff (qs : List Q) (rows : List X) (cover : ∀ x, T x → x ∈ rows) :
    Selects ok T (Reports read qs) ↔ ∀ B : X → Prop, (∀ x, B x → T x) → Minimal ok B →
      ∃ q ∈ qs, ∃ x y, B x ∧ B y ∧ read q x ≠ read q y := by
  rw [finite_iff ok T _ rows cover]
  constructor
  · intro h B sub m
    obtain ⟨y,hy⟩ := m.1.1
    exact Classical.byContradiction fun n => h B sub m ⟨fun q => read q y,fun x hx q hq =>
      Classical.byContradiction fun miss => n ⟨q,hq,x,y,hx,hy,miss⟩⟩
  · rintro h B sub m ⟨r,u⟩
    obtain ⟨q,hq,x,y,hx,hy,ne⟩ := h B sub m
    exact ne ((u x hx q hq).trans (u y hy q hq).symm)

/-- 每条路径至多 n 次采集。报告有相关性时可把整份可能报告附在解释上，
    方案只依赖原解释。树只能看见已经询问过的分量。 -/
inductive Plan (Q : Type t) (V : Type w) (A : Type v) : Nat → Type (max t w v)
  | stop {n : Nat} (a : A) : Plan Q V A n
  | ask {n : Nat} (q : Q) (next : V → Plan Q V A n) : Plan Q V A (n+1)

def run (x : X) : {n : Nat} → Plan Q V A n → A
  | _, .stop a => a
  | _, .ask q next => run x (next (read q x))

def Wins (n : Nat) :=
  ∃ plan : Plan Q V A n, ∀ x, T x → ok x (run read x plan)

theorem zero_iff : Wins ok T read 0 ↔ Common ok T := by
  constructor
  · rintro ⟨plan,h⟩
    cases plan with
    | stop a => exact ⟨a,h⟩
  · exact fun ⟨a,h⟩ => ⟨.stop a,h⟩

theorem bellman (n : Nat) :
    Wins ok T read (n+1) ↔ Common ok T ∨
      ∃ q, ∀ v, Wins ok (fun x => T x ∧ read q x = v) read n := by
  constructor
  · rintro ⟨plan,h⟩
    cases plan with
    | stop a => exact .inl ⟨a,h⟩
    | ask q next =>
      refine .inr ⟨q,fun v => ⟨next v,?_⟩⟩
      rintro x ⟨hx,rfl⟩
      exact h x hx
  · rintro (⟨a,h⟩ | ⟨q,u⟩)
    · exact ⟨.stop a,h⟩
    · obtain ⟨next,h⟩ := (Core.fixed (fun v (p : Plan Q V A n) =>
        ∀ x, T x ∧ read q x = v → ok x (run read x p))).mpr u
      exact ⟨.ask q next,fun x hx => h _ x ⟨hx,rfl⟩⟩

/-- 下界证书。对每个可选的首问都能给出一个反例分支。 -/
def Resists : Nat → (X → Prop) → Prop
  | 0, U => ¬Common ok U
  | n+1, U => ¬Common ok U ∧ ∀ q, ∃ v, Resists n (fun x => U x ∧ read q x = v)

theorem lower_iff (n : Nat) : ¬Wins ok T read n ↔ Resists ok read n T := by
  induction n generalizing T with
  | zero => rw [zero_iff,Resists]
  | succ n ih =>
    simp only [bellman,Resists,not_or,not_exists,Classical.not_forall,ih]

theorem static_wins [Nonempty A] (qs : List Q) (h : Selects ok T (Reports read qs)) :
    Wins ok T read qs.length := by
  rw [selection_iff] at h
  induction qs generalizing T with
  | nil =>
    rw [List.length_nil,zero_iff]
    by_cases e : Possible T
    · obtain ⟨x,hx⟩ := e
      have vac : ∀ y, Reports read [] y (fun q => read q x) :=
        fun _ _ hq => (List.not_mem_nil hq).elim
      obtain ⟨a,g⟩ := h _ ⟨x,hx,vac x⟩
      exact ⟨a,fun y hy => g y ⟨hy,vac y⟩⟩
    · exact ⟨Classical.ofNonempty,fun x hx => (e ⟨x,hx⟩).elim⟩
  | cons q qs ih =>
    rw [List.length_cons,bellman]
    refine .inr ⟨q,fun v => ih _ ?_⟩
    rintro r ⟨x,⟨hx,e⟩,hr⟩
    let s := fun i => read i x
    obtain ⟨a,g⟩ := h s ⟨x,hx,fun _ _ => rfl⟩
    refine ⟨a,?_⟩
    rintro y ⟨⟨hy,d⟩,k⟩
    apply g y
    refine ⟨hy,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact d.trans e.symm
    · exact (k i m).trans (hr i m).symm

/-- 全部操作有限时，适应询问能节省次数，却不能挽救连整组报告也无法区分的情形。 -/
theorem full_iff [Nonempty A] (qs : List Q) (all : ∀ q, q ∈ qs) :
    (∃ n, Wins ok T read n) ↔ Selects ok T (Reports read qs) := by
  constructor
  · rintro ⟨_,p,h⟩
    rw [selection_iff]
    rintro r ⟨x,hx,hr⟩
    refine ⟨run read x p,?_⟩
    rintro y ⟨hy,ky⟩
    have agree {k : Nat} (plan : Plan Q V A k) : run read x plan = run read y plan := by
      induction plan with
      | stop _ => rfl
      | ask q next ih =>
        rw [run,run,(hr q (all q)).trans (ky q (all q)).symm]
        exact ih _
    rw [agree]
    exact h y hy
  · exact fun h => ⟨_,static_wins ok T read qs h⟩

theorem static_recovery (target : X → A) (qs : List Q) :
    Selects (fun x a => a = target x) T (Reports read qs) ↔
      ∀ x y, T x → T y → (∀ q ∈ qs, read q x = read q y) → target x = target y := by
  rw [selection_iff]
  constructor
  · intro h x y hx hy e
    let r := fun q => read q y
    obtain ⟨a,k⟩ := h r ⟨y,hy,fun _ _ => rfl⟩
    exact (k x ⟨hx,e⟩).symm.trans (k y ⟨hy,fun _ _ => rfl⟩)
  · rintro h r ⟨x,hx,hr⟩
    exact ⟨target x,fun y hy => h x y hx hy.1 fun q hq => (hr q hq).trans (hy.2 q hq).symm⟩

/-- 一份解释可以有几份相关报告。把完整报告连到解释上，沿每条路径固定一次。
    在此扩充域上只读取所问位置，与直接用联合报告关系做选择完全相同。 -/
theorem correlated_iff (allowed : X → (Q → V) → Prop) (qs : List Q) :
    Selects ok T (fun x (s : Q → V) => ∃ r, allowed x r ∧ ∀ q ∈ qs, r q = s q) ↔
      Selects (fun (z : X × (Q → V)) a => ok z.1 a)
        (fun z => T z.1 ∧ allowed z.1 z.2) (Reports (fun q z => z.2 q) qs) := by
  rw [selection_iff,selection_iff]
  constructor
  · rintro h s ⟨⟨x,r⟩,⟨tx,w⟩,e⟩
    obtain ⟨a,g⟩ := h s ⟨x,tx,r,w,e⟩
    exact ⟨a,fun z hz => g z.1 ⟨hz.1.1,z.2,hz.1.2,hz.2⟩⟩
  · rintro h s ⟨x,tx,r,w,e⟩
    obtain ⟨a,g⟩ := h s ⟨(x,r),⟨tx,w⟩,e⟩
    refine ⟨a,?_⟩
    rintro y ⟨ty,v,p,d⟩
    exact g (y,v) ⟨⟨ty,p⟩,d⟩

namespace Cinnamon
open MedicalHarness.Studies.SHMoreSteps

/-- 《伤寒论》〔12〕方后。四个设例按初服汗出病差、初服汗出未差、
    初服不汗未差、初服不汗而再服又不汗未差排列。三问依次核本服汗、剂次、病差。 -/
def observe (q : Fin 3) (x : Fin 4) : Bool :=
  if q = 0 then decide (x < 2) else if q = 1 then decide (x = 3) else decide (x = 0)

def facts (x : Fin 4) : List String :=
  (if observe 1 x then ["初服不汗"] else ["初服"]) ++
  (if observe 0 x then ["汗出"] else if observe 1 x then ["再服又不汗"] else ["不汗"]) ++
  (if observe 2 x then ["病差"] else [])

/-- 恢复的是三支当次触发结果的全表，空表只表示这三支均未触发。 -/
def outcome (x : Fin 4) : List String :=
  (notes05B.take 3).filterMap fun r =>
    if r.requires.all (facts x |>.contains ·) then some r.thenText else none

theorem anchored :
    (notes05B.take 3).map (fun r => (r.line,r.requires)) =
      [(196,["初服","汗出","病差"]),(196,["初服","不汗"]),(196,["初服不汗","再服又不汗"])] ∧
    [outcome 0,outcome 1,outcome 2,outcome 3] =
      [["停后服"],[],["更服依前法"],["后服小促其间，半日许三服尽"]] := by decide

abbrev correct (x : Fin 4) (a : List String) := a = outcome x

theorem static_exact (qs : List (Fin 3)) :
    Selects correct (fun _ => True) (Reports observe qs) ↔ ∀ i, i ∈ qs := by
  rw [static_recovery]
  have distinguish : ∀ x y, (∀ i, observe i x = observe i y) → outcome x = outcome y := by decide
  have witnesses : ∀ i, ∃ x y, outcome x ≠ outcome y ∧
      ∀ j, j ≠ i → observe j x = observe j y := by decide
  have h := Core.least (fun _ => True) (fun _ => ()) outcome observe
    (fun _ => True) (· ∈ qs) (fun x y _ _ _ e => distinguish x y (fun i => e i trivial))
    (fun i _ => by
      obtain ⟨x,y,d,s⟩ := witnesses i
      exact ⟨x,y,trivial,trivial,rfl,d,s⟩)
  simpa only [true_implies] using h

theorem static_count :
    Selects correct (fun _ => True) (Reports observe [0,1,2]) ∧
    ∀ qs, Selects correct (fun _ => True) (Reports observe qs) → 3 ≤ qs.length := by
  refine ⟨(static_exact _).mpr (by decide),?_⟩
  intro qs good
  have all := (static_exact qs).mp good
  have h₀ := all 0
  have h₁ := all 1
  have h₂ := all 2
  match qs with
  | [] => simp at h₀
  | [_] => simp at h₀ h₁; grind
  | [_,_] => simp at h₀ h₁ h₂; grind
  | _ :: _ :: _ :: _ => simp

theorem adaptive_exact :
    Wins correct (fun _ => True) observe 2 ∧ ¬Wins correct (fun _ => True) observe 1 := by
  let tree : Plan (Fin 3) Bool (List String) 2 :=
    .ask 0 fun sweat =>
      if sweat then .ask 2 fun better => .stop (outcome (if better then 0 else 1))
      else .ask 1 fun repeated => .stop (outcome (if repeated then 3 else 2))
  refine ⟨⟨tree,?_⟩,?_⟩
  · unfold tree
    decide
  · have pair : ∀ q, ∃ x y, observe q x = observe q y ∧ outcome x ≠ outcome y := by decide
    rw [lower_iff,Resists]
    refine ⟨?_,?_⟩
    · rintro ⟨a,h⟩
      obtain ⟨x,y,_,d⟩ := pair 0
      exact d ((h x trivial).symm.trans (h y trivial))
    · intro q
      obtain ⟨x,y,e,d⟩ := pair q
      refine ⟨observe q y,?_⟩
      rw [Resists]
      rintro ⟨a,h⟩
      exact d ((h x ⟨trivial,e⟩).symm.trans (h y ⟨trivial,rfl⟩))

/-- 要求取出一项正面依据时，第二行即使问完也不会出现这样的依据。 -/
theorem missing (qs : List (Fin 3)) :
    ¬Selects (fun x a => a ∈ outcome x) (fun _ => True) (Reports observe qs) := by
  apply impossible _ _ _ 1 trivial ⟨fun q => observe q 1,fun _ _ => rfl⟩
  have h : outcome 1 = [] := by decide
  simp [h]

end Cinnamon
end MedicalHarness.Application.Obstruction
