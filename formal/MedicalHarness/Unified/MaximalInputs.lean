import MedicalHarness.Global.Interpretation.FamilyCertificate

/-! 固定解释、规则和共享量后，求允许自由给入的项目。
    面板本身可列入两种相反取值，要求补全的是每份合法记录。 -/
namespace MedicalHarness.Unified.MaximalInputs

open Global.Joint Global.Interpretation.FamilyCertificate

variable {legal fits C : Family} {s t pool : Keys}

/-- 反例自身须合法。覆盖只对合法记录作保证。 -/
structure Boundary (legal fits C : Family) : Prop where
  admissible : ∀ e, C e → legal e
  exactOn : ∀ e, legal e → (fits e ↔ ¬ Covered C e)

def Free (legal fits : Family) (s : Keys) :=
  ∀ r, legal r → Within r s → fits r

def Hits (C : Family) (t : Keys) :=
  ∀ e, C e → ∃ x, e x ∧ t x

theorem free_iff (h : Boundary legal fits C) (s : Keys) :
    Free legal fits s ↔ ¬ Covered C s := by
  constructor
  · rintro good ⟨e,he,sub⟩
    have ok := h.admissible e he
    exact (h.exactOn e ok).mp (good e ok sub) ⟨e,he,fun _ => id⟩
  · intro clean r ok sub
    exact (h.exactOn r ok).mpr (fun bad => clean (covered_mono sub bad))

/-- 固定人群前提 b，指定可选项 pool。code 可保持有号项，也可将同一原子
    已获准给入的两个方向编到同一列。哪种编码都不能扩大合法记录域。 -/
def Project (C : Family) (b pool : Keys) (code : Int → Int) : Family :=
  fun a => ∃ e, C e ∧ Within e (fun x => b x ∨ pool x) ∧
    a = fun y => ∃ x, e x ∧ ¬b x ∧ code x = y

theorem fixed_scope (h : Boundary legal fits C) (b pool : Keys) (code : Int → Int)
    (compatible : ∀ e, C e → Within e (fun x => b x ∨ pool x) →
      legal (fun x => b x ∨ e x)) (s : Keys) :
    (∀ r, legal r → Within b r → Within r (fun x => b x ∨ pool x ∧ s (code x)) → fits r) ↔
      ¬ Covered (Project C b pool code) s := by
  constructor
  · rintro all ⟨_,⟨e,he,allowed,rfl⟩,sub⟩
    have ok := compatible e he allowed
    apply (h.exactOn _ ok).mp (all _ ok (fun _ a => .inl a) ?_)
    · exact ⟨e,he,fun _ a => .inr a⟩
    rintro x (hx|hx)
    · exact .inl hx
    by_cases f : b x
    · exact .inl f
    · exact .inr ⟨(allowed _ hx).resolve_left f, sub _ ⟨x,hx,f,rfl⟩⟩
  · intro clean r ok _ sub
    apply (h.exactOn r ok).mpr
    rintro ⟨e,he,into⟩
    apply clean
    refine ⟨_,⟨e,he,fun x hx => (sub _ (into x hx)).imp_right And.left,rfl⟩,?_⟩
    rintro _ ⟨x,hx,n,rfl⟩
    exact ((sub _ (into x hx)).resolve_left n).2

theorem complement_iff (C : Family) (s : Keys) :
    (¬ Covered C s) ↔ Hits C (fun x => ¬s x) := by
  constructor
  · intro h e he
    apply Classical.byContradiction
    exact fun fail => h ⟨e,he,fun x hx => Classical.byContradiction
      (fun missing => fail ⟨x,hx,missing⟩)⟩
  · rintro hit ⟨e,he,sub⟩
    obtain ⟨x,hx,missing⟩ := hit _ he
    exact missing (sub _ hx)

/-- 某些项必须留在面板时，直接从反例中划去这些选项。
    这里只要求允许记录它们，不要求每份记录都出现这些项。 -/
theorem protected_iff (C : Family) (fixed s : Keys) :
    Covered C (fun x => fixed x ∨ s x) ↔
      Covered (Project C fixed (fun _ => True) id) s := by
  constructor
  · rintro ⟨e,he,sub⟩
    refine ⟨_,⟨e,he,fun _ _ => .inr trivial,rfl⟩,?_⟩
    rintro _ ⟨x,hx,n,rfl⟩
    exact (sub _ hx).resolve_left n
  · rintro ⟨_,⟨e,he,_,rfl⟩,sub⟩
    refine ⟨e,he,?_⟩
    intro x hx
    by_cases given : fixed x
    · exact .inl given
    · exact .inr (sub x ⟨x,hx,given,rfl⟩)

def add (s : Keys) (x : Int) : Keys := fun y => s y ∨ y = x

/-- 极大按包含判断。 -/
def Maximal (C : Family) (pool s : Keys) :=
  Within s pool ∧ ¬Covered C s ∧
    ∀ t, Within s t → Within t pool → ¬Covered C t → Within t s

theorem maximal_iff (C : Family) (pool s : Keys) :
    Maximal C pool s ↔ Within s pool ∧ ¬Covered C s ∧
      ∀ x, pool x → ¬s x → Covered C (add s x) := by
  constructor
  · rintro ⟨sub,ok,max⟩
    refine ⟨sub,ok,?_⟩
    intro x hx n
    apply Classical.byContradiction
    intro clean
    have a : Within (add s x) pool := by
      rintro y (hy|rfl)
      · exact sub _ hy
      · exact hx
    exact n (max _ (fun _ p => .inl p) a clean x (.inr rfl))
  · rintro ⟨sub,ok,fail⟩
    refine ⟨sub,ok,?_⟩
    intro t larger valid clean x hx
    apply Classical.byContradiction
    intro n
    apply clean
    apply covered_mono _ (fail x (valid x hx) n)
    rintro y (hy|rfl)
    · exact larger _ hy
    · exact hx

/-- 逐项复加的失败，恰好要求有一组反例只差这一项。
    该反例的其他项须同时留在面板中。 -/
theorem private_iff (ok : ¬Covered C s) (x : Int) :
    Covered C (add s x) ↔ ∃ e, C e ∧ e x ∧ ∀ y, e y → y ≠ x → s y := by
  constructor
  · rintro ⟨e,he,sub⟩
    have other : ∀ y, e y → y ≠ x → s y := fun y p n => (sub y p).resolve_right n
    refine ⟨e,he,?_,other⟩
    apply Classical.byContradiction
    intro missing
    exact ok ⟨e,he,fun y hy => other y hy (by rintro rfl; exact missing hy)⟩
  · rintro ⟨e,he,_,other⟩
    refine ⟨e,he,?_⟩
    intro y hy
    by_cases eq : y = x
    · exact .inr eq
    · exact .inl (other y hy eq)

/-- 共用决策图上，同时计算已命中和只差一个项目的反例。
    沿高支经过变量 k 后，后续路径不得再出现 k。 -/
theorem sensitivity (k x : Int) (lo hi : Family) (s : Keys)
    (fresh : ∀ e, hi e → ¬e k) :
    Covered (fork k lo hi) (add s x) ↔
    Covered lo (add s x) ∨ s k ∧ Covered hi (add s x) ∨ k = x ∧ Covered hi s := by
  rw [fork_iff]
  constructor
  · rintro (l|⟨hk|eq,r⟩)
    · exact .inl l
    · exact .inr (.inl ⟨hk,r⟩)
    · subst x
      obtain ⟨e,he,sub⟩ := r
      refine .inr (.inr ⟨rfl,e,he,?_⟩)
      intro y hy
      exact (sub _ hy).resolve_right (by rintro rfl; exact fresh _ he hy)
  · rintro (l|⟨hk,r⟩|⟨eq,r⟩)
    · exact .inl l
    · exact .inr ⟨.inl hk,r⟩
    · exact .inr ⟨.inr eq,covered_mono (fun _ h => .inl h) r⟩

theorem extend (C : Family) (ls : List Int) (s : Keys) (ok : ¬Covered C s) :
    ∃ t, Within s t ∧ Within t (fun x => s x ∨ x ∈ ls) ∧ ¬Covered C t ∧
      ∀ x ∈ ls, ¬t x → Covered C (add t x) := by
  induction ls generalizing s with
  | nil => exact ⟨s,fun _ => id,fun _ h => .inl h,ok,by simp⟩
  | cons x xs ih =>
    by_cases bad : Covered C (add s x)
    · obtain ⟨t,sub,valid,clean,fail⟩ := ih s ok
      refine ⟨t,sub,fun _ h => (valid _ h).imp_right (List.mem_cons_of_mem x),clean,?_⟩
      intro y h n
      rcases List.mem_cons.mp h with rfl|m
      · exact covered_mono (fun _ a => a.imp_left (sub _)) bad
      · exact fail _ m n
    · obtain ⟨t,sub,valid,clean,fail⟩ := ih _ bad
      refine ⟨t,fun _ h => sub _ (.inl h),?_,clean,?_⟩
      · intro y h
        rcases valid y h with (hy|rfl)|m
        · exact .inl hy
        · exact .inr List.mem_cons_self
        · exact .inr (List.mem_cons_of_mem _ m)
      · intro y h n
        rcases List.mem_cons.mp h with rfl|m
        · exact False.elim (n (sub _ (.inr rfl)))
        · exact fail _ m n

/-- 对指定必须保留项 s 和必须排除项 t 查询全部极大面板。
    只需找一份相容起点，让 t 中每一项复加时都已受阻。 -/
theorem extension_iff (C : Family) (ls : List Int) (s t : Keys)
    (subset : Within t (fun x => x ∈ ls)) :
    (∃ m, Maximal C (fun x => x ∈ ls) m ∧ Within s m ∧ ∀ x, t x → ¬m x) ↔
    ∃ u, Within s u ∧ Within u (fun x => x ∈ ls) ∧ ¬Covered C u ∧
      ∀ x, t x → Covered C (add u x) := by
  constructor
  · rintro ⟨m,max,sub,n⟩
    obtain ⟨valid,ok,fail⟩ := (maximal_iff _ _ _).mp max
    exact ⟨m,sub,valid,ok,fun x h => fail x (subset x h) (n x h)⟩
  · rintro ⟨u,sub,valid,ok,fail⟩
    obtain ⟨m,larger,bound,clean,stuck⟩ := extend C ls u ok
    refine ⟨m,(maximal_iff _ _ _).mpr ⟨fun _ h => (bound _ h).elim (valid _) id,clean,stuck⟩,
      fun _ h => larger _ (sub _ h),?_⟩
    intro x hx hm
    apply clean
    apply covered_mono _ (fail x hx)
    rintro y (hy|rfl)
    · exact larger _ hy
    · exact hm

/-- 单项可给就能在某个极大面板中保留。 -/
theorem some_keeps (C : Family) (ls : List Int) (x : Int) (hx : x ∈ ls) :
    (∃ m, Maximal C (fun y => y ∈ ls) m ∧ m x) ↔ ¬Covered C (· = x) := by
  constructor
  · rintro ⟨m,h,t⟩ bad
    exact h.2.1 (covered_mono (by rintro _ rfl; exact t) bad)
  · intro ok
    have ext := extension_iff C ls (· = x) (fun _ => False) (by intro a; simp)
    obtain ⟨m,max,sub,_⟩ := ext.mpr ⟨_,fun _ => id,by rintro _ rfl; exact hx,ok,
      by intro a; simp⟩
    exact ⟨m,max,sub _ rfl⟩

/-- 在极小反例中出现过的项必能从某个极大面板撤下。
    取该反例的其余各项作起点，其极大扩张仍须避开所撤的项。 -/
theorem some_omits (C : Family) (ls : List Int) (x : Int) (hx : x ∈ ls)
    (valid : ∀ e, C e → Within e (fun y => y ∈ ls))
    (minimal : ∀ e, C e → ∀ y, e y → ¬Covered C (fun z => e z ∧ z ≠ y)) :
    (∃ m, Maximal C (fun y => y ∈ ls) m ∧ ¬m x) ↔ ∃ e, C e ∧ e x := by
  constructor
  · rintro ⟨m,max,n⟩
    have blocked := ((maximal_iff _ _ _).mp max).2.2 x hx n
    obtain ⟨e,he,ex,_⟩ := (private_iff max.2.1 _).mp blocked
    exact ⟨e,he,ex⟩
  · rintro ⟨e,he,ex⟩
    let rest := fun z => e z ∧ z ≠ x
    have ext := extension_iff C ls rest (· = x) (by rintro _ rfl; exact hx)
    have blocked : Covered C (add rest x) :=
      (private_iff (minimal _ he x ex) x).mpr ⟨e,he,ex,fun _ p n => ⟨p,n⟩⟩
    obtain ⟨m,max,_,absent⟩ := ext.mpr ⟨rest,fun _ => id,
      fun _ h => valid _ he _ h.1,minimal _ he x ex,by rintro _ rfl; exact blocked⟩
    exact ⟨m,max,absent _ rfl⟩

/-- 所有单项均可给，而合给有反例时，任何面板都不可能包含全部可行面板。 -/
theorem no_greatest (pool : Keys) (C : Family) (blocked : Covered C pool)
    (single : ∀ x, pool x → ¬Covered C (· = x)) :
    ¬∃ p, ¬Covered C p ∧ ∀ t, Within t pool → ¬Covered C t → Within t p := by
  rintro ⟨p,ok,top⟩
  apply ok
  apply covered_mono _ blocked
  intro x hx
  exact top _ (by rintro _ rfl; exact hx) (single x hx) _ rfl

/-- 较小域的每个极大面板都能扩到整个有限域，限制回原域恰好得到原面板。
    这使局部计数给出全域极大面板数的下界。 -/
theorem trace_extension (ls : List Int) (sub : Within pool (fun x => x ∈ ls))
    (localMax : Maximal C pool s) :
    ∃ m, Maximal C (fun x => x ∈ ls) m ∧ ∀ x, (pool x ∧ m x) ↔ s x := by
  obtain ⟨m,grow,bound,ok,last⟩ := extend C ls s localMax.2.1
  have valid : Within m (fun x => x ∈ ls) :=
    fun x h => (bound x h).elim (fun a => sub _ (localMax.1 _ a)) id
  have back := localMax.2.2 (fun x => pool x ∧ m x)
    (fun x hx => ⟨localMax.1 _ hx,grow x hx⟩) (fun _ h => h.1)
    (fun bad => ok (covered_mono (fun _ h => h.2) bad))
  exact ⟨m,(maximal_iff _ _ _).mpr ⟨valid,ok,last⟩,
    fun x => ⟨back x,fun hx => ⟨localMax.1 x hx,grow x hx⟩⟩⟩

/-- 一排互不交叠的反例各取一项。 -/
inductive Selection : List Keys → List Int → Prop
  | nil : Selection [] []
  | cons {e es x xs} : e x → Selection es xs → Selection (e::es) (x::xs)

theorem selection_length {rows : List Keys} {xs : List Int} (h : Selection rows xs) :
    xs.length = rows.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem extract (rows : List Keys) (xs : List Int)
    (apart : rows.Pairwise (fun e f => ∀ x, e x → ¬f x))
    (hit : ∀ e ∈ rows, ∃ x ∈ xs, e x) :
    ∃ picked rest, Selection rows picked ∧ xs.Perm (picked ++ rest) := by
  induction rows generalizing xs with
  | nil => exact ⟨[],xs,.nil,.refl _⟩
  | cons e es ih =>
    obtain ⟨x,hx,ex⟩ := hit e List.mem_cons_self
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp apart
    have perm := List.perm_cons_erase hx
    have more : ∀ f ∈ es, ∃ y ∈ xs.erase x, f y := by
      intro f hf
      obtain ⟨y,hy,fy⟩ := hit f (List.mem_cons_of_mem _ hf)
      refine ⟨y,?_,fy⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp hy) with rfl|m
      · exact False.elim (sep f hf _ ex fy)
      · exact m
    obtain ⟨chosen,rest,selected,order⟩ := ih _ tail more
    exact ⟨x::chosen,rest,.cons ex selected,perm.trans (.cons x order)⟩

/-- 不交叠反例数是撤项数的下界。达到下界时，全部撤项恰为每组各一项。 -/
theorem packing_bound {rows : List Keys} {xs : List Int}
    (apart : rows.Pairwise (fun e f => ∀ x, e x → ¬f x))
    (source : ∀ e ∈ rows, C e) (hit : Hits C (fun x => x ∈ xs)) :
    rows.length ≤ xs.length ∧
    (xs.length = rows.length → ∃ chosen, Selection rows chosen ∧ xs.Perm chosen) := by
  obtain ⟨chosen,rest,selected,perm⟩ := extract rows xs apart (by
    intro e he
    obtain ⟨x,hx,p⟩ := hit _ (source _ he)
    exact ⟨x,p,hx⟩)
  have len := perm.length_eq
  rw [List.length_append,selection_length selected] at len
  refine ⟨by omega,?_⟩
  intro eq
  have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨chosen,selected,by simpa [empty] using perm⟩

/-- 若某一反例只有第 i 组能碰到，达到下界的选择必须在该组取命中项。 -/
theorem prune {I : Type} (options : I → Keys) (choice : I → Int)
    (legalChoice : ∀ i, options i (choice i)) (full : Hits C (fun x => ∃ i, choice i = x))
    (e : Keys) (he : C e) (i : I)
    (only : ∀ j x, options j x → e x → j = i) : e (choice i) := by
  obtain ⟨_,hx,j,rfl⟩ := full e he
  exact only _ _ (legalChoice j) hx ▸ hx

/-- 先把彼此有关的组并在一个块里。各块之间独立选择，
    无论怎样组合都不漏反例，当且仅当每个反例至少有一个整块保证命中。 -/
theorem product_iff {I : Type} (options : I → Family) (C : Family) :
    (∀ choose : I → Keys, (∀ i, options i (choose i)) →
      Hits C (fun x => ∃ i, choose i x)) ↔
    ∀ e, C e → ∃ i, ∀ q, options i q → ∃ x, e x ∧ q x := by
  constructor
  · intro all e he
    apply Classical.byContradiction
    intro fail
    have miss : ∀ i, ∃ q, options i q ∧ ¬∃ x, e x ∧ q x := by
      intro i
      apply Classical.byContradiction
      intro no
      exact fail ⟨i,fun q hq => Classical.byContradiction fun h => no ⟨q,hq,h⟩⟩
    let choose := fun i => Classical.choose (miss i)
    obtain ⟨x,hx,i,hi⟩ := all choose (fun i => (Classical.choose_spec (miss i)).1) e he
    exact (Classical.choose_spec (miss i)).2 ⟨x,hx,hi⟩
  · intro guarantee choose available e he
    obtain ⟨i,whole⟩ := guarantee e he
    obtain ⟨x,hx,inBlock⟩ := whole _ (available i)
    exact ⟨x,hx,i,inBlock⟩

/-- 这两组在各自的候选中选一项，须至少撤太阳与下后之一。 -/
theorem linked_slots :
    ((([34927,36716,36720,36723] : List Int).flatMap fun a =>
      ([35215,57851,57852,57853,57854,57855] : List Int).map fun b => (a,b)).filter
        (fun p => p.1 == 34927 || p.2 == 35215)).length = 9 := by decide

/-- 实表中的分组及互不交叠性由程序回查。此处核对压缩表展开的整数运算。 -/
theorem signed_total :
    20455 - 83 = 20372 ∧
    2^28 * 3^10 * 4^6 * 5 * 6 * 7 * 9 = (122708367385150095360 : Nat) := by decide

end MedicalHarness.Unified.MaximalInputs
