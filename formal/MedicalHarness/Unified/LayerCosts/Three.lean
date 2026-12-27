import MedicalHarness.Unified.LayerCosts.Strong

/-! 三路入口的分费。左两路共用三个私有终点，右路共用后两个终点。
    左侧另给一项外部可得结论，右侧另给一项不同的外部可得结论。
    先按律的入口和后件计数，再从合格扩充的最小闭包推出计数所需的条件。 -/
namespace MedicalHarness.Unified.LayerCosts.Three
open Global Global.Joint Irredundance Irredundance.Factor SupportPath
open scoped Classical

inductive Lane where
  | x | y | z
  deriving DecidableEq

inductive Tag where
  | p | q | r | left | right | aux
  deriving DecidableEq

open Lane

def goals : Lane → List Tag
  | .x | .y => [.p,.q,.r,.left]
  | .z => [.q,.r,.right]

def marks : List Tag := [.p,.q,.r,.left,.right]

variable {C : Type}

/-- owner 按所读的入口将律分开。余下的律归于 none。
    左右标记区分对外传值的步骤是否也在右路使用。 -/
structure Ledger (C : Type) where
  owner : C → Option Lane
  used : Lane → C → Prop
  tag : C → Tag

namespace Ledger

variable (s : Ledger C) (pool : List C)

noncomputable def bin (i : Option Lane) := pool.filter (fun c => decide (s.owner c = i))
noncomputable def localOnly (t : Tag) : Bool :=
  decide (¬∃ c ∈ s.bin pool none, s.tag c = t)

def sends (c : C) := s.tag c = .left ∨ s.tag c = .right

structure Valid : Prop where
  input : ∀ i, ∃ c ∈ pool, s.owner c = some i
  side : ∀ i c, s.used i c → ∀ j, s.owner c = some j → i = j
  alone : ∀ i, (s.bin pool (some i)).length = 1 → ∀ c ∈ s.bin pool (some i), s.tag c = .aux
  needs : ∀ i, ∀ t ∈ goals i, ∃ c ∈ pool, s.used i c ∧ s.tag c = t
  other : ∃ c ∈ pool, s.used z c ∧ s.tag c = .right ∧ ¬s.used x c
  common : ∀ c, s.used x c → s.used z c → s.tag c ∈ [.q,.r] →
    (∀ u ∈ pool, ∀ v ∈ pool, s.used x u → s.sends u → s.used x v → s.sends v → u = v) →
    ∃ a ∈ pool, s.used x a ∧ s.tag a = .aux ∧
      (s.owner a = some x → (s.bin pool (some x)).length ≠ 1)

variable {s pool}

private theorem bins {c : C} {i : Option Lane} :
    c ∈ s.bin pool i ↔ c ∈ pool ∧ s.owner c = i := by
  simp [bin]

private theorem placed (h : s.Valid pool) {i : Lane} {c : C}
    (m : c ∈ pool) (u : s.used i c) :
    c ∈ s.bin pool none ∨ c ∈ s.bin pool (some i) := by
  cases e : s.owner c with
  | none => exact .inl (bins.mpr ⟨m,e⟩)
  | some j => exact .inr (bins.mpr ⟨m,(h.side i c u j e).symm ▸ e⟩)

private theorem demanded {t : Tag} :
    s.localOnly pool t = true ↔ ¬∃ c ∈ s.bin pool none, s.tag c = t := by
  simp [localOnly]

private theorem tally (s : Ledger C) (pool : List C) :
    (s.bin pool (some x)).length + (s.bin pool (some y)).length +
    (s.bin pool (some z)).length + (s.bin pool none).length = pool.length := by
  induction pool with
  | nil => rfl
  | cons c cs ih =>
    simp only [bin] at *
    cases h : s.owner c with
    | none => simp [h]; omega
    | some i => cases i <;> simp [h] <;> omega

/-- 所需标记各至少一条。取等时每条都在清单上，且同标记不再有第二条。 -/
private theorem exact_count (s : Ledger C) {ts : List Tag} {cs : List C}
    (unique : ts.Nodup) (cover : ∀ t ∈ ts, ∃ c ∈ cs, s.tag c = t) :
    ts.length ≤ cs.length ∧ (cs.length ≤ ts.length →
      (∀ c ∈ cs, s.tag c ∈ ts) ∧ (∀ c ∈ cs, ∀ b ∈ cs, s.tag c = s.tag b → c = b)) := by
  have pay {ls : List C} (h : ∀ t ∈ ts, ∃ c ∈ ls, s.tag c = t) : ts.length ≤ ls.length :=
    count unique (fun t c => s.tag c = t) h (fun _ _ _ _ _ a b => a.symm.trans b)
  refine ⟨pay cover,fun le => ?_⟩
  have keep (c : C) (mem : c ∈ cs) :
      ¬(∀ t ∈ ts, ∃ b ∈ cs.erase c, s.tag b = t) := by
    intro h
    have n := pay h
    rw [List.length_erase_of_mem mem] at n
    have := List.length_pos_of_mem mem
    omega
  constructor
  · intro c mem
    apply Classical.byContradiction
    intro out
    apply keep c mem
    intro t mt
    obtain ⟨a,ma,e⟩ := cover t mt
    have ne : a ≠ c := fun g => out (g ▸ (e.symm ▸ mt : s.tag a ∈ ts))
    exact ⟨a,(List.mem_erase_of_ne ne).mpr ma,e⟩
  · intro c mem b mb same
    apply Classical.byContradiction
    intro diff
    apply keep c mem
    intro t mt
    obtain ⟨a,ma,e⟩ := cover t mt
    by_cases eq : a = c
    · subst a
      exact ⟨b,(List.mem_erase_of_ne (Ne.symm diff)).mpr mb,same.symm.trans e⟩
    exact ⟨a,(List.mem_erase_of_ne eq).mpr ma,e⟩

private theorem charge (h : s.Valid pool) (i : Lane) :
    let ts := (goals i).filter (s.localOnly pool)
    let cs := s.bin pool (some i)
    ts.length ≤ cs.length ∧
      (cs.length ≤ ts.length → (∀ c ∈ cs, s.tag c ∈ ts) ∧
        (∀ c ∈ cs, ∀ b ∈ cs, s.tag c = s.tag b → c = b)) := by
  apply exact_count s (List.Pairwise.filter _ (show (goals i).Nodup by cases i <;> decide))
  intro t mt
  obtain ⟨g,w⟩ := List.mem_filter.mp mt
  obtain ⟨c,m,u,f⟩ := h.needs i t g
  rcases placed h m u with a|a
  · exact (demanded.mp w ⟨c,a,f⟩).elim
  exact ⟨c,a,f⟩

private theorem remaining (s : Ledger C) (pool : List C) :
    let ts := marks.filter (fun t => !s.localOnly pool t)
    let cs := s.bin pool none
    ts.length ≤ cs.length ∧
      (cs.length ≤ ts.length → (∀ c ∈ cs, s.tag c ∈ ts) ∧
        (∀ c ∈ cs, ∀ b ∈ cs, s.tag c = s.tag b → c = b)) := by
  apply exact_count s (List.Pairwise.filter _ (show marks.Nodup by decide))
  intro t mt
  have h := (List.mem_filter.mp mt).2
  exact Classical.byContradiction fun n => by simp [localOnly,n] at h

private theorem alone_empty (h : s.Valid pool) (i : Lane)
    (one : (s.bin pool (some i)).length = 1) :
    ((goals i).filter (s.localOnly pool)).length = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t mt
  obtain ⟨g,w⟩ := List.mem_filter.mp mt
  obtain ⟨c,m,u,f⟩ := h.needs i t g
  rcases placed h m u with a|a
  · exact demanded.mp w ⟨c,a,f⟩
  have bad := h.alone i one c a
  rw [← f,bad] at g
  cases i <;> simp [goals] at g

private theorem atLeast (h : s.Valid pool) (i : Lane) :
    0 < (s.bin pool (some i)).length := by
  obtain ⟨c,m,start⟩ := h.input i
  exact List.length_pos_of_mem (bins.mpr ⟨m,start⟩)

/-- 八条以内时，记 a,b 为三个终点中第一项、后两项只用直读的个数，
    f,g 为左右传值只用直读的标志。六种取等情形都满足下面三项限制。 -/
private theorem bounds (a b f g i j k n : Nat) (_ha : a ≤ 1) (hb : b ≤ 2)
    (_hf : f ≤ 1) (hg : g ≤ 1) (bi : 0 < i) (bj : 0 < j) (bk : 0 < k)
    (xi : a+b+f ≤ i) (_yj : a+b+f ≤ j) (_zk : b+g ≤ k) (rest : n+a+b+f+g ≥ 5)
    (_si : i = 1 → a+b+f = 0) (sj : j = 1 → a+b+f = 0)
    (sk : k = 1 → b+g = 0) (small : i+j+k+n ≤ 8) :
    n+a+b+f+g = 5 ∧ (i = 1 ∨ i ≤ a+b+f) ∧ (k = 1 ∨ k = 2 ∧ g = 1) := by
  omega

private theorem prices (h : s.Valid pool) (small : pool.length ≤ 8) :
    (s.bin pool none).length ≤ (marks.filter (fun t => !s.localOnly pool t)).length ∧
    ((s.bin pool (some x)).length = 1 ∨
      (s.bin pool (some x)).length ≤ ((goals x).filter (s.localOnly pool)).length) ∧
    ((s.bin pool (some z)).length = 1 ∨
      (s.bin pool (some z)).length = 2 ∧ s.localOnly pool .right = true) := by
  let bit (t : Tag) := if s.localOnly pool t then 1 else 0
  have lim (t : Tag) : bit t ≤ 1 := by unfold bit; split <;> decide
  have a : ((goals x).filter (s.localOnly pool)).length =
      bit .p + (bit .q + bit .r) + bit .left := by
    rw [← List.countP_eq_length_filter]
    simp only [goals,List.countP_cons,List.countP_nil,bit]
    omega
  have b : ((goals z).filter (s.localOnly pool)).length =
      bit .q + bit .r + bit .right := by
    rw [← List.countP_eq_length_filter]
    simp only [goals,List.countP_cons,List.countP_nil,bit]
    omega
  have rest : (marks.filter (fun t => !s.localOnly pool t)).length +
      bit .p + (bit .q + bit .r) + bit .left + bit .right = 5 := by
    have p := (List.filter_append_perm (s.localOnly pool) marks).length_eq
    rw [List.length_append,← List.countP_eq_length_filter] at p
    change _ + _ = 5 at p
    simp only [marks,List.countP_cons,List.countP_nil] at p
    unfold bit marks
    omega
  have yprice : ((goals y).filter (s.localOnly pool)).length = _ := a
  have both := Nat.add_le_add (lim .q) (lim .r)
  have pay := (remaining s pool).1
  have out := bounds _ _ _ _ _ _ _ (s.bin pool none).length (lim .p) both (lim .left) (lim .right)
    (atLeast h x) (atLeast h y) (atLeast h z)
    (a ▸ (charge h x).1) (yprice ▸ (charge h y).1) (b ▸ (charge h z).1)
    (by omega)
    (fun eq => a ▸ alone_empty h x eq) (fun eq => yprice ▸ alone_empty h y eq)
    (fun eq => b ▸ alone_empty h z eq) (by rw [tally]; exact small)
  rw [a]
  refine ⟨by omega,out.2.1,?_⟩
  rcases out.2.2 with one|⟨two,r⟩
  · exact .inl one
  · exact .inr ⟨two,by simpa [bit] using r⟩

/-- 若总数不足九，右路至少有一个共同终点从不读入口的律取得。 -/
private theorem shared_end (h : s.Valid pool) (small : pool.length ≤ 8) :
    ∃ t ∈ s.bin pool none, s.used z t ∧ s.tag t ∈ [.q,.r] := by
  apply Classical.byContradiction
  intro miss
  have pick (t : Tag) (mem : t ∈ [Tag.q,.r]) : ∃ c ∈ s.bin pool (some z), s.tag c = t := by
    obtain ⟨c,m,u,g⟩ := h.needs z t (by simp [goals] at mem ⊢; grind)
    rcases placed h m u with rest|r
    · exact (miss ⟨c,rest,u,g ▸ mem⟩).elim
    exact ⟨c,r,g⟩
  rcases (prices h small).2.2 with one|⟨two,g⟩
  · obtain ⟨c,m,t⟩ := pick .q (by decide)
    have := h.alone z one c m
    simp [t] at this
  have three : 3 ≤ (s.bin pool (some z)).length := by
    apply (exact_count s (ts := goals z) (by decide) ?_).1
    intro t mt
    by_cases pair : t ∈ [Tag.q,.r]
    · exact pick t pair
    have eq : t = .right := by simp [goals] at mt pair; grind
    obtain ⟨c,m,u,out⟩ := h.needs z t mt
    rcases placed h m u with rest|r
    · exact (demanded.mp g ⟨c,rest,out.trans eq⟩).elim
    exact ⟨c,r,out⟩
  omega

/-- 每条用到的律只计一次。三条直读数和五个按后件分组的账目在八条以内
    都须取等，从而左路仅有一条对外传值，共用的终点却还需要额外的私有隐项。 -/
theorem nine (h : s.Valid pool) : 9 ≤ pool.length := by
  apply Classical.byContradiction
  intro few
  have small : pool.length ≤ 8 := by omega
  obtain ⟨rest,first,last⟩ := prices h small
  obtain ⟨covered,distinct⟩ := (remaining s pool).2 rest
  have forced {c : C} (m : c ∈ pool) (u : s.used x c) (ordinary : s.tag c ≠ .aux) :
      (s.localOnly pool (s.tag c) = true ↔ c ∈ s.bin pool (some x)) ∧
      (c ∈ s.bin pool (some x) → s.tag c ∈ goals x) := by
    rcases placed h m u with non|own
    · exact ⟨⟨fun w => (demanded.mp w ⟨c,non,rfl⟩).elim,
                fun w => by have := (bins.mp non).2; have := (bins.mp w).2; grind⟩,
              fun w => by have := (bins.mp non).2; have := (bins.mp w).2; grind⟩
    rcases first with one|full
    · exact (ordinary (h.alone x one c own)).elim
    have mark := List.mem_filter.mp (((charge h x).2 full).1 c own)
    exact ⟨⟨fun _ => own,fun _ => mark.2⟩,fun _ => mark.1⟩
  have restOf {c : C} (m : c ∈ pool) (u : s.used x c) (ordinary : s.tag c ≠ .aux)
      (n : ¬s.localOnly pool (s.tag c) = true) : c ∈ s.bin pool none :=
    (placed h m u).resolve_right (fun w => n ((forced m u ordinary).1.mpr w))
  have outgoing {c : C} (m : c ∈ pool) (u : s.used x c) (o : s.sends c) :
      s.tag c = .left := by
    rcases o with left|right
    · exact left
    have notAux : s.tag c ≠ .aux := by simp [right]
    have no : ¬s.localOnly pool (s.tag c) = true := by
      intro same
      have mark := (forced m u notAux).2 ((forced m u notAux).1.mp same)
      simp [goals,right] at mark
    have rc := restOf m u notAux no
    obtain ⟨a,ma,uz,tag,skip⟩ := h.other
    rcases placed h ma uz with ra|ra
    · exact (skip ((distinct c rc a ra (right.trans tag.symm)) ▸ u)).elim
    rcases last with one|⟨_,all⟩
    · have := h.alone z one a ra
      simp [tag] at this
    exact (no (by rw [right]; exact all)).elim
  have unique : ∀ a ∈ pool, ∀ b ∈ pool, s.used x a → s.sends a →
      s.used x b → s.sends b → a = b := by
    intro a ma b mb ua oa ub ob
    have la := outgoing ma ua oa
    have lb := outgoing mb ub ob
    have na : s.tag a ≠ .aux := by simp [la]
    have nb : s.tag b ≠ .aux := by simp [lb]
    by_cases raw : s.localOnly pool .left = true
    · have ax := (forced ma ua na).1.mp (by rwa [la])
      have bx := (forced mb ub nb).1.mp (by rwa [lb])
      rcases first with one|full
      · exact (na (h.alone x one a ax)).elim
      exact ((charge h x).2 full).2 _ ax _ bx (la.trans lb.symm)
    exact distinct _ (restOf ma ua na (by rwa [la])) _ (restOf mb ub nb (by rwa [lb]))
      (la.trans lb.symm)
  obtain ⟨t,m,ut,terminal⟩ := shared_end h small
  have goal : s.tag t ∈ goals x := by simp [goals] at terminal ⊢; grind
  obtain ⟨c,mc,uc,eq⟩ := h.needs x _ goal
  have rc := restOf mc uc (by simp [eq]; simp at terminal; grind)
    (fun on => demanded.mp on ⟨t,m,eq.symm⟩)
  have ux : s.used x t := distinct _ rc _ m eq ▸ uc
  obtain ⟨a,ma,ua,tag,long⟩ := h.common t ux ut terminal unique
  rcases placed h ma ua with ra|ra
  · have := (List.mem_filter.mp (covered a ra)).1
    simp [marks,tag] at this
  rcases first with one|full
  · exact long (bins.mp ra).2 one
  have := (List.mem_filter.mp (((charge h x).2 full).1 a ra)).1
  simp [goals,tag] at this

end Ledger

/-- 先给可见表所列的行及其外部对照。 -/
structure Panel (A : Type) where
  base : List A
  start : Lane → A
  row : Lane → Val A
  p : A
  q : A
  r : A
  left : A
  right : A
  outside : Val A → Prop

namespace Panel

variable {A B : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
  {rs : List (Clause A B)} {f : Panel A} {i : Lane} {c : Clause A B}

def terminal (f : Panel A) (a : A) := a ∈ [f.p,f.q,f.r]
def output (f : Panel A) (i : Lane) := if i = z then f.right else f.left
def goal (f : Panel A) : Tag → A
  | .q => f.q
  | .r => f.r
  | _ => f.p

/-- 只向原表要求具体见证、强制关系和外部补入。没有把候选的隐项限制在指定含义。 -/
structure Valid (f : Panel A) (old : Val A → Prop) : Prop where
  diff : f.p ≠ f.q ∧ f.p ≠ f.r ∧ f.q ≠ f.r
  apart : ∀ i j, f.row i (f.start j) → i = j
  openRow : ∀ i u, old u → contains u f.base → u (f.start i) → sub (f.row i) u
  basics : ∀ i, old (f.row i) ∧ contains (f.row i) f.base ∧ f.row i (f.start i)
  need : ∀ i, f.row i f.q ∧ f.row i f.r ∧ (i ≠ z → f.row i f.p) ∧ f.row i (f.output i)
  separated : ∀ i j, f.output i ≠ f.output j → ¬f.row i (f.output j)
  two : f.left ≠ f.right
  shape : ∀ i a, f.row i a → a ∈ f.base ∨ a = f.start i ∨ f.terminal a ∨ a = f.output i
  external : ∀ u, f.outside u → old u ∧ contains u f.base ∧
    (∀ i, ¬u (f.start i)) ∧ (∀ a, f.terminal a → ¬u a)
  accessible : ∀ i, ∃ u, f.outside u ∧ u (f.output i)
  single : ∀ a, f.terminal a → ∃ u, old u ∧ contains u f.base ∧ u a ∧ ∀ i, ¬u (f.output i)
  fill : ∀ u, f.outside u → ∀ a, f.terminal a →
    ∃ v, old v ∧ sub u v ∧ ¬v a ∧ ∀ b, f.terminal b → b ≠ a → v b

def trace (f : Panel A) (rs : List (Clause A B)) (i : Lane) :=
  Denial.closure rs (f.start i :: f.base)

def available (f : Panel A) (rs : List (Clause A B)) (a : A ⊕ B) :=
  ∃ u, f.outside u ∧ ext rs u a

/-- 只计在本行触发、在每个外部模型的最小扩充上都不触发的律。 -/
def paid (f : Panel A) (rs : List (Clause A B)) (i : Lane) (c : Clause A B) :=
  c ∈ rs ∧ contains (f.trace rs i) c.needs ∧
    ∀ u, f.outside u → ¬contains (ext rs u) c.needs

def reports (f : Panel A) (rs : List (Clause A B)) (c : Clause A B) :=
  ∃ a, c.gives = some a ∧ f.available rs a

def direct (f : Panel A) (rs : List (Clause A B)) (c : Clause A B) (i : Lane) :=
  f.paid rs i c ∧ Sum.inl (f.start i) ∈ c.needs

noncomputable def owner (f : Panel A) (rs : List (Clause A B)) (c : Clause A B) : Option Lane :=
  if h : ∃ i, f.direct rs c i then some (Classical.choose h) else none

def gives (c : Clause A B) (a : A) := c.gives = some (.inl a) ∧ Sum.inl a ∉ c.needs

noncomputable def tag (f : Panel A) (rs : List (Clause A B)) (c : Clause A B) : Tag :=
  if f.reports rs c then (if f.paid rs z c then .right else .left)
  else if gives c f.p then .p else if gives c f.q then .q else if gives c f.r then .r else .aux

noncomputable def ledger (f : Panel A) (rs : List (Clause A B)) : Ledger (Clause A B) :=
  ⟨f.owner rs,f.paid rs,f.tag rs⟩

private theorem report_iff : (f.ledger rs).sends c ↔ f.reports rs c := by
  unfold Ledger.sends ledger
  simp only [tag]
  grind

private theorem share_goal (g : f.tag rs c ∈ [.q,.r]) :
    ∃ a, f.terminal a ∧ gives c a := by
  unfold tag at g
  by_cases h : gives c f.q
  · exact ⟨f.q,by simp [terminal],h⟩
  · exact ⟨f.r,by simp [terminal],by simp at g; grind⟩

variable (v : f.Valid old)
include v

private theorem origin (i : Lane) : ¬f.available rs (.inl (f.start i)) :=
  fun ⟨u,out,on⟩ => (v.external u out).2.2.1 i on

private theorem final {t : A} (ht : f.terminal t) : ¬f.available rs (.inl t) :=
  fun ⟨u,out,on⟩ => (v.external u out).2.2.2 t ht on

private theorem pair (i : Lane) {a : A} (t : f.terminal a) (ha : f.row i a) :
    Strong.Row old f.base (f.start i) a (f.output i) (f.row i) := by
  obtain ⟨u,ok,d,yes,no⟩ := v.single a t
  obtain ⟨m,out,on⟩ := v.accessible i
  obtain ⟨good,bg,_,off⟩ := v.external m out
  obtain ⟨view,base,start⟩ := v.basics i
  exact ⟨view,base,start,fun w k l h =>
    ⟨v.openRow i w k l h a ha,v.openRow i w k l h _ (v.need i).2.2.2⟩,
    ⟨u,ok,d,yes,no i⟩,⟨m,good,bg,on,off _ t⟩⟩

variable (down : ∀ s t, visible t → sub s t → visible s)
  (e : Exact rs old visible hidden)
include down e

private theorem reach (i : Lane) :
    f.trace rs i (.inl f.q) ∧ f.trace rs i (.inl (f.output i)) ∧
      sub (f.trace rs i) (ext rs (f.row i)) :=
  Strong.closed e (pair v i (by simp [terminal]) (v.need i).1) down

private theorem side (u : f.paid rs i c) (j : Lane) (a : f.owner rs c = some j) : i = j := by
  unfold owner at a
  split at a
  · rename_i g
    obtain ⟨_,reads⟩ := Classical.choose_spec g
    rw [← Option.some.inj a]
    exact v.apart i _ ((reach v down e i).2.2 _ (u.2.1 _ reads))
  contradiction

private theorem owns : f.direct rs c i ↔ f.owner rs c = some i := by
  unfold owner
  split
  · rename_i g
    have test := Classical.choose_spec g
    refine ⟨fun d => congrArg some ?_,fun same => Option.some.inj same ▸ test⟩
    exact v.apart _ i ((reach v down e _).2.2 _ (test.1.2.1 _ d.2))
  · rename_i none
    exact ⟨fun d => (none ⟨i,d⟩).elim,by simp⟩

omit down e in
private theorem enter (m : c ∈ rs) (fire : contains (f.trace rs i) c.needs)
    (read : Sum.inl (f.start i) ∈ c.needs) : f.direct rs c i :=
  ⟨⟨m,fire,fun u out active => origin v i ⟨u,out,active _ read⟩⟩,read⟩

omit down e in
/-- 把对外传值的每个后件交给另一模型，原推导中所有外部可得项都能重放。 -/
theorem transport {u : Val A} {w : Val B} (base : contains u f.base) (model : Models rs u w)
    (transfer : ∀ c, f.paid rs i c → ∀ a, c.gives = some a →
      f.available rs a → Sum.elim u w a) :
    ∀ a, f.trace rs i a → f.available rs a → Sum.elim u w a := by
  intro a proof outside
  apply Strong.replay (fun s => ¬f.available rs s) (origin v i) base model _ proof
    (fun n => n outside)
  rintro t mt fire ⟨b,mem,priv⟩ y out notPriv
  exact transfer t ⟨mt,fire,fun l h body => priv ⟨l,h,body _ mem⟩⟩ y out
    (Classical.byContradiction notPriv)

/-- 一边能推出而另一边缺失的公共项，迫使前者有一条后者未使用的对外传值律。 -/
theorem difference (i j : Lane) (diff : f.output j ≠ f.output i) :
    ∃ r, f.paid rs i r ∧ f.reports rs r ∧ ¬f.paid rs j r := by
  apply Classical.byContradiction
  intro no
  have trans : ∀ c, f.paid rs i c → ∀ a, c.gives = some a → f.available rs a →
      ext rs (f.row j) a := by
    intro t paid a out known
    have reuse : f.paid rs j t := Classical.byContradiction fun miss =>
      no ⟨t,paid,⟨a,out,known⟩,miss⟩
    obtain ⟨b,g,on⟩ := e.model (v.basics j).1 t reuse.1
      (fun y h => (reach v down e j).2.2 y (reuse.2.1 y h))
    exact Option.some.inj (g.symm.trans out) ▸ on
  obtain ⟨u,hu,hit⟩ := v.accessible i
  exact v.separated j i diff (transport v (v.basics j).2.1 (e.model (v.basics j).1) trans
    (.inl (f.output i)) (reach v down e i).2.1 ⟨u,hu,hit⟩)


omit down e v in
/-- 由有限证明树取首次产生步。自环只能追到更短的推导。 -/
private theorem producer {a : A ⊕ B} (on : f.trace rs i a)
    (absent : ¬Sum.elim (· ∈ f.start i :: f.base) (fun _ => False) a) :
    ∃ t ∈ rs, contains (f.trace rs i) t.needs ∧ t.gives = some a ∧ a ∉ t.needs := by
  induction on with
  | input _ seed => exact (absent seed).elim
  | step t b m eq fire ih =>
    by_cases already : b ∈ t.needs
    · exact ih _ already absent
    exact ⟨t,m,fire,eq,already⟩

omit down e in
private theorem charge_private {a : A ⊕ B} (privateHead : ¬f.available rs a)
    (m : c ∈ rs) (body : contains (f.trace rs i) c.needs) (out : c.gives = some a)
    (e : Exact rs old visible hidden) : f.paid rs i c := by
  refine ⟨m,body,?_⟩
  intro u outside active
  obtain ⟨b,g,on⟩ := e.model (v.external u outside).1 c m active
  exact privateHead ⟨u,outside,Option.some.inj (g.symm.trans out) ▸ on⟩

private theorem terminal_step {a : A} (t : f.terminal a) (inRow : f.row i a) :
    ∃ c, f.paid rs i c ∧ gives c a := by
  have target := (Strong.closed e (pair v i t inRow) down).1
  have init : a ∉ f.start i :: f.base := by
    intro h
    rcases List.mem_cons.mp h with rfl|h
    · obtain ⟨u,m,b,on,off⟩ := v.single _ t
      exact off i ((v.openRow i u m b on) _ (v.need i).2.2.2)
    · obtain ⟨u,out,_⟩ := v.accessible i
      exact (v.external u out).2.2.2 _ t ((v.external u out).2.1 a h)
  obtain ⟨c,m,body,g,no⟩ := producer (f := f) (i := i) (rs := rs) target init
  exact ⟨c,charge_private v (final v t) m body g e,g,no⟩

omit down e in
private theorem identify {t : Tag} (mark : t = .p ∨ t = .q ∨ t = .r)
    (g : gives c (f.goal t)) : f.tag rs c = t := by
  have target : f.terminal (f.goal t) := by
    rcases mark with rfl|rfl|rfl <;> simp [goal,terminal]
  have notPub : ¬f.reports rs c := by
    rintro ⟨a,out,use⟩
    exact final v target (Option.some.inj (out.symm.trans g.1) ▸ use)
  obtain ⟨pq,pr,qr⟩ := v.diff
  rcases mark with rfl|rfl|rfl <;> simp [gives,goal] at g <;>
    simp [tag,gives,g.1,g.2,notPub,Ne.symm pq,Ne.symm pr,Ne.symm qr]

variable {pool : List (Clause A B)}
  (collect : ∀ i c, f.paid rs i c → c ∈ pool)
include collect

private theorem sole {a : A ⊕ B} (pay : f.paid rs i c) (head : c.gives = some a)
    (ownerEq : f.owner rs c = some i)
    (one : ((f.ledger rs).bin pool (some i)).length = 1) :
    Strong.forces rs old hidden f.base f.q (f.output i) a := by
  have mem : c ∈ (f.ledger rs).bin pool (some i) :=
    Ledger.bins.mpr ⟨collect i c pay,ownerEq⟩
  apply Strong.one_entry down e (pair v i (by simp [terminal]) (v.need i).1) head
  intro t paid read
  have hit := enter v paid.1 paid.2.1 read
  have other : t ∈ (f.ledger rs).bin pool (some i) :=
    Ledger.bins.mpr ⟨collect i t hit.1,(owns v down e).mp hit⟩
  obtain ⟨r,h⟩ := List.length_eq_one_iff.mp one
  rw [h] at mem other
  exact (List.mem_singleton.mp other).trans (List.mem_singleton.mp mem).symm

private theorem auxiliary (i : Lane)
    (one : ((f.ledger rs).bin pool (some i)).length = 1)
    (c : Clause A B) (m : c ∈ (f.ledger rs).bin pool (some i)) :
    f.tag rs c = .aux := by
  have own : f.owner rs c = some i := (Ledger.bins.mp m).2
  have pay := ((owns v down e).mpr own).1
  obtain ⟨a,out,_⟩ := e.model (v.basics i).1 c pay.1
    (fun b read => (reach v down e i).2.2 _ (pay.2.1 b read))
  have yes := sole v down e collect pay out own one
  have no : ¬f.reports rs c := by
    rintro ⟨b,g,u,w,on⟩
    obtain ⟨ok,bg,_,off⟩ := v.external u w
    obtain ⟨_,k,leg,model⟩ := (e.iff u).mp ok
    exact off f.q (by simp [terminal]) (yes u _ ok bg
      (e.down _ k leg (h_sound model)) (e.model ok) (Option.some.inj (g.symm.trans out) ▸ on)).1
  have notTerm (t) (hit : f.terminal t) : ¬gives c t := by
    intro h
    obtain ⟨u,ok,bg,ut,miss⟩ := v.single t hit
    obtain ⟨_,k,leg,model⟩ := (e.iff u).mp ok
    have u' : Sum.elim u k (.inl t) := ut
    exact miss i (yes u k ok bg leg model (Option.some.inj (h.1.symm.trans out) ▸ u')).2
  simp only [tag,if_neg no,if_neg (notTerm f.p (by simp [terminal])),
    if_neg (notTerm f.q (by simp [terminal])),if_neg (notTerm f.r (by simp [terminal]))]


/-- 左路只靠一个外部可得后件时，在某个外部模型上就能读到该路全部外部可得项。 -/
private theorem one_public
    (one : ∀ a ∈ pool, ∀ b ∈ pool, f.paid rs x a → f.reports rs a →
       f.paid rs x b → f.reports rs b → a = b) :
    ∃ u, f.outside u ∧ ∀ a, f.trace rs x a → f.available rs a → ext rs u a := by
  obtain ⟨c,hit,⟨a,g,u,out,on⟩,_⟩ := difference v down e x z
    (by simpa [output] using Ne.symm v.two)
  obtain ⟨ok,base,_⟩ := v.external u out
  refine ⟨u,out,transport v base (e.model ok) ?_⟩
  intro r use b head known
  have same := one c (collect _ _ hit) r (collect _ _ use) hit
    ⟨a,g,u,out,on⟩ use ⟨b,head,known⟩
  rw [← same] at head
  exact Option.some.inj (g.symm.trans head) ▸ on

/-- 左右共用同一终点律时，补入另外两个终点仍能漏掉目标。
    这迫使左边另用一个私有隐项，且它不能只靠唯一入口产生。 -/
private theorem common (c : Clause A B) (cx : f.paid rs x c) (cz : f.paid rs z c)
    (shared : f.tag rs c ∈ [.q,.r])
    (one : ∀ a ∈ pool, ∀ b ∈ pool, (f.ledger rs).used x a → (f.ledger rs).sends a →
       (f.ledger rs).used x b → (f.ledger rs).sends b → a = b) :
    ∃ r ∈ pool, f.paid rs x r ∧ f.tag rs r = .aux ∧
       (f.owner rs r = some x → ((f.ledger rs).bin pool (some x)).length ≠ 1) := by
  obtain ⟨t,target,out,notSelf⟩ := share_goal shared
  obtain ⟨u,external,copy⟩ := one_public v down e collect
    (fun a ha b hb pa ra pb rb => one a ha b hb pa (report_iff.mpr ra) pb (report_iff.mpr rb))
  obtain ⟨w,ok,le,absent,others⟩ := v.fill u external t target
  have gap : ∃ a ∈ c.needs, ¬ext rs w a := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,h,p⟩ := e.model ok c cx.1 (fun b m =>
      Classical.byContradiction fun fail => no ⟨b,m,fail⟩)
    rw [Option.some.inj (h.symm.trans out)] at p
    exact absent p
  obtain ⟨b,mem,lost⟩ := gap
  have on := cx.2.1 b mem
  have right := (reach v down e z).2.2 b (cz.2.1 b mem)
  have priv : ¬f.available rs b := fun k => lost (ext_mono rs le _ (copy _ on k))
  cases b with
  | inl a =>
    have hit : f.row x a := (reach v down e x).2.2 _ on
    exfalso
    rcases v.shape x a hit with bg|same|term|other
    · exact lost (le a ((v.external u external).2.1 _ bg))
    · subst a
      exact Lane.noConfusion (v.apart z x right)
    · exact lost (others a term (fun eq => notSelf (eq ▸ mem)))
    · subst a
      exact v.separated z x (by simpa [output] using Ne.symm v.two) right
  | inr a =>
    obtain ⟨r,m,body,head,_⟩ := producer on (fun h => h)
    have use := charge_private v priv m body head e
    have no : ¬f.reports rs r := by
      rintro ⟨b,eq,known⟩
      exact priv (Option.some.inj (eq.symm.trans head) ▸ known)
    refine ⟨r,collect x r use,use,by simp [tag,no,gives,head],?_⟩
    intro start unique
    have force := sole v down e collect use head start unique
    obtain ⟨valid,bg,_⟩ := v.basics z
    obtain ⟨_,w',leg,model⟩ := (e.iff _).mp valid
    have bad := force _ _ valid bg (e.down _ w' leg (h_sound model)) (e.model valid) right
    exact v.separated z x (by simpa [output] using Ne.symm v.two) bad.2

private theorem needs (i : Lane) (t : Tag) (goalMem : t ∈ goals i) :
    ∃ c ∈ pool, f.paid rs i c ∧ f.tag rs c = t := by
  by_cases term : t = .p ∨ t = .q ∨ t = .r
  · have required : f.row i (f.goal t) := by
      rcases term with rfl|rfl|rfl
      · apply (v.need i).2.2.1
        intro eq
        simp [eq,goals] at goalMem
      · exact (v.need i).1
      · exact (v.need i).2.1
    have key : f.terminal (f.goal t) := by
      rcases term with rfl|rfl|rfl <;> simp [terminal,goal]
    obtain ⟨c,paid,g⟩ := terminal_step v down e key required
    exact ⟨c,collect i c paid,paid,identify v term g⟩
  by_cases iz : i = z
  · subst i
    have tt : t = .right := by simp [goals] at goalMem; grind
    obtain ⟨r,use,pub,_⟩ := difference v down e z x (by simpa [output] using v.two)
    exact ⟨r,collect z r use,use,by simp [tag,pub,use,tt]⟩
  have tt : t = .left := by cases i <;> simp [goals] at goalMem <;> grind
  obtain ⟨r,use,pub,no⟩ := difference v down e i z (by simpa [output,iz] using Ne.symm v.two)
  exact ⟨r,collect i r use,use,by simp [tag,pub,no,tt]⟩

/-- 任何包含全部三路实际收费律的清单至少有九条。 -/
theorem nine : 9 ≤ pool.length := by
  apply Ledger.nine (s := f.ledger rs)
  refine ⟨?_,fun _ _ h j => side v down e h j,auxiliary v down e collect,
    needs v down e collect,?_,common v down e collect⟩
  · intro i
    obtain ⟨r,m,a,_⟩ := Strong.alternatives down e
      (pair v i (by simp [terminal]) (v.need i).1)
    have pay := enter v m.1 m.2.1 a
    exact ⟨r,collect i r pay.1,(owns v down e).mp pay⟩
  · obtain ⟨r,use,pub,no⟩ := difference v down e z x (by simpa [output] using v.two)
    exact ⟨r,collect z r use,use,by simp [ledger,tag,pub,use],no⟩

/-- 给证加足后才出现的其他终点，若逐个撤去便不再是模型，则每项另须一条。
    在三路表上取三个这样的终点，合计至少十二条。 -/
theorem lower (more : List A) (nd : more.Nodup) (top : Val A) (ok : old top)
    (holes : ∀ a ∈ more, top a ∧ ¬old (erase top a) ∧ ∀ i, ¬f.row i a)
    (charge : ∀ c ∈ rs, contains (ext rs top) c.needs →
       (∃ a ∈ more, c.gives = some (.inl a)) → c ∈ pool) :
    9 + more.length ≤ pool.length := by
  let other := fun c : Clause A B => decide (∃ a ∈ more, c.gives = some (.inl a))
  have first : 9 ≤ (pool.filter (fun c => !other c)).length := by
    apply nine v down e
    intro i r pay
    apply List.mem_filter.mpr
    refine ⟨collect i r pay,?_⟩
    have absent : ¬∃ a ∈ more, r.gives = some (.inl a) := by
      rintro ⟨a,m,g⟩
      obtain ⟨y,t,h⟩ := e.model (v.basics i).1 r pay.1
        (fun z hz => (reach v down e i).2.2 _ (pay.2.1 z hz))
      rw [Option.some.inj (t.symm.trans g)] at h
      exact (holes a m).2.2 i h
    simp [other,absent]
  have last : more.length ≤ (pool.filter other).length := by
    apply count nd (fun a (c : Clause A B) => c.gives = some (.inl a)) _
      (fun _ _ _ _ _ u w => Sum.inl.inj (Option.some.inj (u.symm.trans w)))
    intro a m
    obtain ⟨cell,bad,_⟩ := holes a m
    have repair : put (erase top a) a = top := by
      funext b
      apply propext
      simp only [put,erase]
      grind
    have sub : sub (erase top a) top := fun _ t => t.1
    obtain ⟨r,hr,g,vis,hid⟩ := e.fire bad (down _ _ ((e.iff top).mp ok).1 sub)
      (x := a) (by rwa [repair])
    have use : contains (ext rs top) r.needs := fun z hz =>
      ext_mono rs sub z (body.mpr ⟨vis,hid⟩ _ hz)
    have charged : ∃ b ∈ more, r.gives = some (.inl b) := ⟨a,m,g⟩
    exact ⟨r,List.mem_filter.mpr ⟨charge r hr use charged,decide_eq_true charged⟩,g⟩
  have partition := (List.filter_append_perm other pool).length_eq
  rw [List.length_append] at partition
  omega

omit collect down e v in
theorem not_shared (pay : f.paid rs i c) {u w : Val A}
    (bigger : sub u w) (other : f.outside w) : ¬Section.Outputs.On rs u c :=
  fun use => pay.2.2 w other fun a h => ext_mono rs bigger a (body.mpr use a h)

end Panel
end MedicalHarness.Unified.LayerCosts.Three
