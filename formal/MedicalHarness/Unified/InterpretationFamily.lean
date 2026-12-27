import MedicalHarness.Unified.Elimination
import MedicalHarness.Unified.Core

/-!
读法差异的合成。以投影所得的旧语言为准，所有下界都计可询问的坐标，
不把“没记肯定”翻成“已记明否”。先找变动行的相对归结闭包，
再把投影的两侧模型修补到全背景。由同一个判据导出同答与区分两问。
-/
namespace MedicalHarness.Unified.InterpretationFamily
open Projection Elimination

abbrev Val := Nat → Prop

def shown (xs : List Nat) (c : Clause Nat) :=
  ∀ a b, c a b → a ∉ xs

def matchOn (xs : List Nat) (u v : Val) :=
  ∀ a, a ∉ xs → (u a ↔ v a)

/-- 变动条件只与自身或背景归结。无须把庞大的公共背景自身饱和。 -/
structure Saturated (base delta : System Nat) : Prop where
  cut : ∀ x c d b, delta c → (delta d ∨ base d) → c x b → d x (!b) →
    ¬taut (merge x c d) → delta (merge x c d)

variable {base delta : System Nat} {u v : Val}

theorem closed_project (h : Saturated base delta) (xs : List Nat) {s : System Nat}
    (sub : ∀ c, s c → delta c) : ∀ c, project s xs c → delta c := by
  induction xs generalizing s with
  | nil => exact sub
  | cons x xs ih =>
    apply ih (s := remove x s)
    rintro e ⟨clean,⟨active,_⟩|⟨c,d,p,_,a,q,_,b,rfl⟩⟩
    · exact sub e active
    · exact h.cut x c d true (sub _ p) (.inl (sub _ q)) a b clean

/-- 若一条背景句尚未满足，把它的一个键改回背景模型的值。
    任何因此受损的变动行都会和该句归结出一条早已违反的变动行。 -/
theorem repair_step (h : Saturated base delta) (ok : models delta u)
    {d : Clause Nat} (src : base d) (bad : ¬sat u d) {x : Nat} {b : Bool}
    (lit : d x b) (new : v x ↔ b = true) :
    models delta (fun a => if a = x then v a else u a) := by
  intro c hc
  by_cases good : outside x u c
  · obtain ⟨a,t,ne,l,e⟩ := good
    exact ⟨a,t,l,by simpa [ne] using e⟩
  obtain ⟨a,t,l,e⟩ := ok _ hc
  have ax : a = x := Classical.byContradiction fun n => good ⟨a,t,n,l,e⟩
  subst a
  by_cases eq : t = b
  · exact ⟨x,t,l,by simpa [eq] using new⟩
  have opp : (!t) = b := by cases t <;> cases b <;> simp_all
  have hit : sat u (merge x c d) := by
    by_cases trivialCase : taut (merge x c d)
    · exact always trivialCase
    · exact ok _ (h.cut x c d t hc (.inr src) l (opp.symm ▸ lit) trivialCase)
  obtain ⟨y,s,⟨ne,w⟩,f⟩ := hit
  exact False.elim (w.elim (fun r => good ⟨y,s,ne,r,f⟩) (fun r => bad ⟨y,s,r,f⟩))

/-- 在不改变回答的前提下补回所有背景句。每步严格减少还可能有差别的键。 -/
theorem repair (h : Saturated base delta) (bg : models base v)
    (xs : List Nat) (u : Val) (ok : models delta u) (e : matchOn xs u v) :
    ∃ w, models base w ∧ models delta w ∧ matchOn xs w v := by
  by_cases ready : models base u
  · exact ⟨u,ready,ok,e⟩
  obtain ⟨c,src,no⟩ : ∃ c, base c ∧ ¬sat u c := by
    exact Classical.byContradiction fun n => ready fun c hc =>
      Classical.byContradiction fun bad => n ⟨c,hc,bad⟩
  obtain ⟨x,b,l,t⟩ := bg _ src
  have mem : x ∈ xs := Classical.byContradiction fun n => no ⟨x,b,l,(e x n).trans t⟩
  let ys := xs.filter (· != x)
  have eq : matchOn ys (fun a => if a = x then v a else u a) v := by
    intro a ha
    by_cases ax : a = x
    · simp [ax]
    · simp only [if_neg ax]
      exact e a (fun k => ha (List.mem_filter.mpr ⟨k,by simp [ax]⟩))
  obtain ⟨w,p,q,r⟩ := repair h bg ys _ (repair_step h ok src no l t) eq
  exact ⟨w,p,q,fun a n => r a (fun k => n (List.mem_filter.mp k).1)⟩
termination_by xs.length
decreasing_by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨x,mem,by simp⟩

/-- 关键逆方向。背景原有模型能扩充，当且仅当它通过所有仍可见的变动行。
    补全的是整组答案，允许加入任意只读这些答案的条件。 -/
theorem extension_iff (h : Saturated base delta) (bg : models base v) (xs : List Nat) :
    (∃ w, models base w ∧ models delta w ∧ matchOn xs w v) ↔
      ∀ c, delta c → shown xs c → sat v c := by
  constructor
  · rintro ⟨w,_,ok,e⟩ c hc vis
    obtain ⟨a,b,l,t⟩ := ok c hc
    exact ⟨a,b,l,(e a (vis a b l)).symm.trans t⟩
  · intro pass
    have p : models (project delta xs) v := by
      intro c hc
      exact pass _ (closed_project h xs (fun _ y => y) _ hc)
        (fun _ _ l => (remaining hc l).1)
    obtain ⟨ok,e⟩ := construction _ _ _ p
    exact repair h bg xs _ ok e

/-- 隐去的纯前件可一律不给。保留行在该操作前后含义不变。 -/
def strip (s : System Nat) (off : Nat → Prop) : System Nat :=
  fun c => s c ∧ ∀ x b, c x b → ¬off x

def clear (off : Nat → Prop) (m : Val) : Val := fun a => ¬off a ∧ m a

theorem trim_iff {s : System Nat} {off : Nat → Prop}
    (pure : ∀ a, off a → neverPositive s a) (m : Val) :
    models (strip s off) m ↔ models s (clear off m) := by
  constructor
  · intro h c hc
    by_cases hit : ∃ x b, c x b ∧ off x
    · obtain ⟨x,b,l,i⟩ := hit
      cases b
      · exact ⟨x,false,l,by simp [clear,i]⟩
      · exact False.elim (pure x i c hc l)
    have kept : ∀ x b, c x b → ¬off x := fun x b l i => hit ⟨x,b,l,i⟩
    obtain ⟨x,b,l,e⟩ := h c ⟨hc,kept⟩
    exact ⟨x,b,l,by simpa [clear,kept x b l] using e⟩
  · rintro h c ⟨hc,keep⟩
    obtain ⟨x,b,l,e⟩ := h c hc
    exact ⟨x,b,l,by simpa [clear,keep x b l] using e⟩

def possible (s : System Nat) (gs : List Group) (u : Val) :=
  models s u ∧ compatible gs u

/-- 单向保守性的证书。两表无需互相包含。给定另一表的任意合法模型，
    能否保持整组答案移入本表，只看本方向可见的变动行。 -/
theorem transfer_iff {old next : System Nat} {gs : List Group}
    {off : Nat → Prop} {xs : List Nat}
    (hidden : ∀ a, off a → a ∈ xs)
    (pure : ∀ a, off a → neverPositive next a)
    (guarded : ∀ a ∈ protectedKeys gs, a ∈ xs → off a)
    (shared : ∀ m, models old m → models base m)
    (full : ∀ m, models (strip next off) m ↔ models base m ∧ models delta m)
    (closed : Saturated base delta) (ok : possible old gs v) :
    (∃ w, possible next gs w ∧ matchOn xs w v) ↔
      ∀ c, delta c → shown xs c → sat v c := by
  rw [← extension_iff closed (shared v ok.1)]
  constructor
  · rintro ⟨w,⟨h,_⟩,e⟩
    obtain ⟨b,d⟩ := (full w).mp (fun c hc => h c hc.1)
    exact ⟨w,b,d,e⟩
  · rintro ⟨w,b,d,e⟩
    refine ⟨clear off w,⟨(trim_iff pure w).mp ((full w).mpr ⟨b,d⟩),?_⟩,?_⟩
    · exact compatible_mono ok.2 fun a ha y =>
        (e a (fun n => y.1 (guarded a ha n))).mp y.2
    · intro a n
      exact (and_iff_right (fun h => n (hidden a h))).trans (e a n)

/-- 比较问题时，所有保留的位都在同一个模型中给出。 -/
def covered (xs : List Nat) (P Q : Val → Prop) :=
  ∀ m, P m → ∃ n, Q n ∧ matchOn xs n m

def respects (xs : List Nat) (p : Val → Prop) :=
  ∀ u v, matchOn xs u v → (p u ↔ p v)

def visible (xs : List Nat) (m : Val) (a : {a // a ∉ xs}) := m a

private theorem visible_eq (xs : List Nat) (u v : Val) :
    visible xs u = visible xs v ↔ matchOn xs u v := by
  simp [visible,matchOn,funext_iff,eq_iff_iff]

/-- 任意可见的整组回答都在另一模型族的像中。两种读法的隐藏位不必同值。 -/
theorem covered_iff_image (xs : List Nat) (P Q : Val → Prop) :
    covered xs P Q ↔ ∀ z, Core.image P (visible xs) z → Core.image Q (visible xs) z := by
  simp only [covered,← visible_eq]
  constructor
  · rintro h _ ⟨m,a,rfl⟩
    exact h m a
  · exact fun h m a => h _ ⟨m,a,rfl⟩

/-- 保持联合答案恰好等于保持一切可见附加证据下的可能性。
    双向套用后，同时保持非空、必然、排除、未定。 -/
theorem context_iff (xs : List Nat) (P Q : Val → Prop) :
    covered xs P Q ↔ ∀ p, respects xs p →
      (∃ m, P m ∧ p m) → ∃ n, Q n ∧ p n := by
  constructor
  · rintro h p r ⟨m,a,b⟩
    obtain ⟨n,c,e⟩ := h m a
    exact ⟨n,c,(r _ _ e).mpr b⟩
  · intro h
    apply (covered_iff_image xs P Q).mpr
    intro z
    exact h (fun n => visible xs n = z)
      (fun u v e => Iff.of_eq (congrArg (· = z) ((visible_eq xs u v).mpr e)))

theorem covered_trans {xs : List Nat} {P Q R : Val → Prop}
    (h : covered xs P Q) (k : covered xs Q R) : covered xs P R := by
  rw [covered_iff_image] at h k ⊢
  exact fun z => k z ∘ h z

/-- 在两个读法间，一项附加证据掩盖差异，不保证移去它仍能保持答案。
    取“淋家”和“受诊者”两处，假定两位在弱表上可任取。 -/
theorem patient_mask (x y : Nat) (ne : x ≠ y) :
    covered [] (fun m => m y) (fun m => m y ∧ (m x → m y)) ∧
    ¬covered [] (fun _ => True) (fun m => m x → m y) := by
  constructor
  · exact fun m h => ⟨m,⟨h,fun _ => h⟩,fun _ _ => Iff.rfl⟩
  · intro h
    obtain ⟨v,law,e⟩ := h (fun z => x = z) trivial
    exact ne ((e y List.not_mem_nil).mp (law ((e x List.not_mem_nil).mpr rfl)))

/- 一切有方向的区分组。不同组可出自不同读法对。把同一医学项的正反
    两键交给同一坐标，省略坐标就同时省略该对。 -/
variable {I : Type}

def detects (F : I → Val → Prop) (index : Nat → Nat) (e : List Nat) :=
  ∃ i j u, F i u ∧ ¬∃ v, F j v ∧ ∀ x, index x ∈ e → (v x ↔ u x)

def preserved (F : I → Val → Prop) (index : Nat → Nat) (masked : List Nat) :=
  ∀ i j u, F i u → ∃ v, F j v ∧ ∀ x, index x ∉ masked → (v x ↔ u x)

theorem must_hide {F : I → Val → Prop} {index : Nat → Nat} {e masked : List Nat}
    (d : detects F index e) (h : preserved F index masked) :
    ∃ x ∈ masked, x ∈ e := by
  obtain ⟨i,j,u,a,b⟩ := d
  obtain ⟨v,c,s⟩ := h i j u a
  exact Classical.byContradiction fun n =>
    b ⟨v,c,fun x hx => s x (fun k => n ⟨index x,k,hx⟩)⟩

theorem packing_bound {F : I → Val → Prop} {index : Nat → Nat}
    {boxes : List (List Nat)} {masked : List Nat}
    (groups : ∀ e ∈ boxes, detects F index e)
    (split : boxes.Pairwise fun e f => ∀ x ∈ e, x ∉ f)
    (same : preserved F index masked) : boxes.length ≤ masked.length := by
  have low := cost_bound (xs:=boxes) (ys:=masked) (fun e x => x ∈ e)
    (fun _ => 1) (fun _ => 1)
    (split.imp (fun h x _ => h x)) (fun e he => must_hide (groups e he) same)
    (fun _ _ _ _ _ => Nat.le_refl 1)
  simpa only [count_ones] using low

end MedicalHarness.Unified.InterpretationFamily
