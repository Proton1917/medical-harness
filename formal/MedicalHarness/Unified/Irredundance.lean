import MedicalHarness.Global.Solver.Options
import MedicalHarness.Unified.Core

/-! 有据联合完整表的大小下界。原子可以携带肯否号，缺项与明否分开。
    计数的单位是一个有向单后件或一个拒绝条件。外加背景另计。 -/
namespace MedicalHarness.Unified.Irredundance
open Global Global.Joint

variable {A I X Y : Type}

abbrev Val (A : Type) := A → Prop
abbrev sub (a b : Val A) := Within a b
def meet (a b : Val A) : Val A := fun x => a x ∧ b x

theorem signed_meet {u v : Val Int} (a : Replay.consistent u) :
    Replay.consistent (meet u v) :=
  fun x h k => a x h.1 k.1

theorem obey_meet {u v : Val A} {r : Law A} (a : obey u r) (b : obey v r) :
    obey (meet u v) r := by
  intro all
  obtain ⟨x,h,hx⟩ := a fun i hi => (all i hi).1
  obtain ⟨y,g,hy⟩ := b fun i hi => (all i hi).2
  have : x = y := Option.some.inj (h.symm.trans g)
  exact ⟨x,h,hx,this.symm ▸ hy⟩

theorem miss {v : Val A} {r : Law A} (n : ¬obey v r) :
    contains v r.needs ∧ ∀ x, r.gives = some x → ¬v x := by
  exact ⟨Classical.byContradiction fun h => n fun k => False.elim (h k),
    fun x hx p => n fun _ => ⟨x,hx,p⟩⟩

/-- 把额外固定的真析取与表中的全阻挡拒绝律分开计数。 -/
theorem choice_denial {v : Val Int} {o : Solver.Options.Choice}
    (active : o.trigger ∈ o.denial.needs)
    (blocks : ∀ p ∈ o.members, p.2 ∈ o.denial.needs)
    (real : Solver.Options.realizes v o) : obey v o.denial := by
  intro on
  obtain ⟨p,h,_,free⟩ := real (on _ active)
  exact False.elim (free (on _ (blocks _ h)))

/-- 给每项指派至少一个可用位置。不同项不能争用同一位置。 -/
theorem count {xs : List X} {ys : List Y} (unique : xs.Nodup) (use : X → Y → Prop)
    (has : ∀ i ∈ xs, ∃ k ∈ ys, use i k)
    (once : ∀ i ∈ xs, ∀ j ∈ xs, ∀ k, use i k → use j k → i = j) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨apart,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨k,hk,on⟩ := has a (by simp)
    have rest : ∀ i ∈ xs, ∃ t ∈ ys.erase k, use i t := by
      intro i hi
      obtain ⟨t,ht,p⟩ := has i (by simp [hi])
      have different : t ≠ k := by
        intro e
        subst t
        exact apart ((once i (by simp [hi]) a (by simp) k p on) ▸ hi)
      exact ⟨t,(List.mem_erase_of_ne different).mpr ht,p⟩
    have z := ih nd rest fun i hi j hj => once i (by simp [hi]) j (by simp [hj])
    rw [List.length_erase_of_mem hk] at z
    have := List.length_pos_of_mem hk
    simp only [List.length_cons]
    omega

/-- 每条基律配一份只违反本律的赋值。prop 是独立于基律的背景。 -/
structure Test (A I : Type) where
  prop : Val A → Prop
  rule : I → Law A
  point : I → Val A

namespace Test

variable {s : Test A I}

def model (s : Test A I) (v : Val A) := s.prop v ∧ ∀ i, obey v (s.rule i)

def live (s : Test A I) (i : I) :=
  ∃ v, s.model v ∧ contains v (s.rule i).needs

def cap (s : Test A I) (i : I) : Val A :=
  fun x => s.point i x ∨ (s.rule i).gives = some x

/-- 可满足时只挖去本条后件，补回这一项便是含全部前件的最小模型。
    不可满足时只另查这些反例之间的交集。 -/
structure Certified (s : Test A I) : Prop where
  closed : ∀ u v, s.prop u → s.prop v → s.prop (meet u v)
  legal : ∀ i, s.prop (s.point i)
  fail : ∀ i, ¬obey (s.point i) (s.rule i)
  other : ∀ i j, i ≠ j → obey (s.point i) (s.rule j)
  repair : ∀ i, s.live i → s.model (s.cap i)
  least : ∀ i v, s.model v → contains v (s.rule i).needs → sub (s.cap i) v
  apart : ∀ i j, i ≠ j → ¬s.live i → ¬s.live j → ¬contains (s.point i) (s.rule j).needs

def sound (s : Test A I) (r : Law A) := ∀ v, s.model v → obey v r

theorem least_of_trace {r : Law A → Prop} {b : List A} {c : Val A}
    (proof : ∀ x, c x → Derived r (fun y => y ∈ b) x)
    (compiled : ∀ v, s.model v → ∀ l, r l → obey v l)
    {v : Val A} (m : s.model v) (h : contains v b) : sub c v :=
  fun x hx => Joint.least (given := fun y => y ∈ b) (m := v) ⟨h,compiled v m⟩ (proof x hx)

/-- 一旦赋值能由单项补回，任何排除它的有效律只能要求那一项。 -/
theorem forced_head (c : s.Certified) {i : I} {r : Law A} (on : s.live i)
    (ok : s.sound r) (n : ¬obey (s.point i) r) : r.gives = (s.rule i).gives := by
  obtain ⟨x,h,u⟩ := ok _ (c.repair i on)
    fun y hy => Or.inl ((miss n).1 y hy)
  exact h.trans (u.resolve_left ((miss n).2 _ h)).symm

/-- 若某一有效律排除试验点，则能使其前件成立的任一完整模型都包含该点的上界。
    关键在于取交。交若仍是完整模型，就必须给出试验点恰好缺少的判断。 -/
theorem enabled (c : s.Certified) {i : I} {r : Law A} (ok : s.sound r)
    (n : ¬obey (s.point i) r) {v : Val A} (m : s.model v) (ready : contains v r.needs) :
    s.live i ∧ sub (s.cap i) v := by
  have active : contains v (s.rule i).needs := by
    apply Classical.byContradiction
    intro no
    have fits : s.model (meet v (s.point i)) := by
      refine ⟨c.closed _ _ m.1 (c.legal i),?_⟩
      intro j
      by_cases e : i = j
      · subst j
        exact fun h => False.elim (no fun x hx => (h x hx).1)
      exact obey_meet (m.2 j) (c.other i j e)
    obtain ⟨x,h,u⟩ := ok _ fits fun y hy => ⟨ready y hy,(miss n).1 y hy⟩
    exact (miss n).2 x h u.2
  exact ⟨⟨v,m,active⟩,c.least i v m active⟩

private theorem both_dead (c : s.Certified) {i j : I} (ne : i ≠ j)
    (p : ¬s.live i) (q : ¬s.live j) : s.model (meet (s.point i) (s.point j)) := by
  refine ⟨c.closed _ _ (c.legal i) (c.legal j),?_⟩
  intro k
  by_cases a : i = k
  · subst k
    exact fun h => False.elim (c.apart j i ne.symm q p fun x hx => (h x hx).2)
  by_cases b : j = k
  · subst k
    exact fun h => False.elim (c.apart i j ne p q fun x hx => (h x hx).1)
  exact obey_meet (c.other i k a) (c.other j k b)

/-- 同一前件经不同后件排除两点，则两点都能补回，而且补回后相同。 -/
theorem one_input (c : s.Certified) {i j : I} (ne : i ≠ j) {r t : Law A}
    (eq : r.needs = t.needs)
    (ok : s.sound r) (n : ¬obey (s.point i) r)
    (valid : s.sound t) (other : ¬obey (s.point j) t) :
    s.live i ∧ s.live j ∧ s.cap i = s.cap j := by
  have left (on : s.live i) := enabled c valid other (c.repair i on)
    (fun x hx => Or.inl ((miss n).1 x (eq.symm ▸ hx)))
  have right (on : s.live j) := enabled c ok n (c.repair j on)
    (fun x hx => Or.inl ((miss other).1 x (eq ▸ hx)))
  have p : s.live i := by
    apply Classical.byContradiction
    intro ni
    have nj : ¬s.live j := fun z => ni (right z).1
    obtain ⟨x,h,u⟩ := ok _ (both_dead c ne ni nj)
      fun y hy => ⟨(miss n).1 y hy,(miss other).1 y (eq ▸ hy)⟩
    exact (miss n).2 x h u.1
  have q := (left p).1
  exact ⟨p,q,funext fun x => propext ⟨(right q).2 x,(left p).2 x⟩⟩

theorem separate (c : s.Certified) {i j : I} {r : Law A} (ok : s.sound r)
    (n : ¬obey (s.point i) r) (o : ¬obey (s.point j) r) : i = j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,q,e⟩ := one_input c ne rfl ok n ok o
  have same : s.point i = s.point j := by
    funext x
    apply propext
    have hi := forced_head c p ok n
    have hj := forced_head c q ok o
    constructor
    · intro xon
      have h : s.cap i x := Or.inl xon
      rw [e] at h
      exact h.resolve_right fun y => (miss n).2 x (hj.trans y) xon
    · intro xon
      have h : s.cap j x := Or.inl xon
      rw [← e] at h
      exact h.resolve_right fun y => (miss o).2 x (hi.trans y) xon
  exact c.fail j (same ▸ c.other i j ne)

/-- 保住全部赋值的重写表必须排除每个单撤反例，无论一项是单律还是一整块。 -/
private theorem rejected_part (c : s.Certified) (ps : List X) (holds : X → Val A → Prop)
    (exactly : ∀ v, s.model v ↔ s.prop v ∧ ∀ p ∈ ps, holds p v) (i : I) :
    ∃ p ∈ ps, ¬holds p (s.point i) := by
  apply Classical.byContradiction
  intro none
  exact c.fail i (((exactly _).mpr ⟨c.legal i,fun p hp =>
    Classical.byContradiction fun n => none ⟨p,hp,n⟩⟩).2 i)

/-- 容许新写任意前件和后件，甚至拒绝律。这里没有固定原律形状。 -/
theorem flat_bound (c : s.Certified) (tests : List I) (nd : tests.Nodup) (rs : List (Law A))
    (exactly : ∀ v, s.model v ↔ s.prop v ∧ ∀ r ∈ rs, obey v r) :
    tests.length ≤ rs.length := by
  apply count nd (fun i r => r ∈ rs ∧ ¬obey (s.point i) r)
  · intro i _
    obtain ⟨r,hr,n⟩ := rejected_part c rs (fun r v => obey v r) exactly i
    exact ⟨r,hr,hr,n⟩
  · exact fun _ _ _ _ r a b => separate c (fun v h => ((exactly v).mp h).2 r a.1) a.2 b.2

end Test

/-- 一层共用关系。每个入口是完整前件，每个出口只需该关系。 -/
inductive Part (A : Type)
  | direct (r : Law A)
  | shared (inputs : List (List A)) (outputs : List (Option A))

def Part.holds (p : Part A) (v : Val A) :=
  match p with
  | .direct r => obey v r
  | .shared bs hs => ∀ b ∈ bs, ∀ h ∈ hs, obey v ⟨b,h⟩

def Part.cost (p : Part A) : Nat :=
  match p with
  | .direct _ => 1
  | .shared bs hs => bs.length + hs.length

/-- 消掉共用标记，保持每一个原赋值。反向只需取“至少一个完整前件成立”。 -/
theorem expand_shared (bs : List (List A)) (hs : List (Option A)) (v : Val A) :
    (Part.shared bs hs).holds v ↔
    ∃ mark : Prop, (∀ b ∈ bs, contains v b → mark) ∧
      ∀ h ∈ hs, mark → ∃ x, h = some x ∧ v x := by
  constructor
  · intro ok
    exact ⟨∃ b ∈ bs, contains v b,fun b hb p => ⟨b,hb,p⟩,
      fun h hh ⟨b,hb,p⟩ => ok b hb h hh p⟩
  · rintro ⟨_,start,read⟩ b hb h hh p
    exact read h hh (start b hb p)

namespace Test

variable {s : Test A I}

/-- 行是可补反例补回后的完整赋值，列是它缺的后件。
    即使原文里没有这格，只要该行容许这一整组出口，下界都容许它参与。 -/
def eligible (s : Test A I) (hs : List (Option A)) (i : I) :=
  s.live i ∧ (s.rule i).gives ∈ hs ∧
    ∀ h ∈ hs, ∃ x, h = some x ∧ s.cap i x

/-- 将带入下界的每格分给自己的行或列，不同格不能占同一位置。 -/
def dual (s : Test A I) (paid : List I) :=
  ∀ hs : List (Option A), ∃ tag : I → Prop, ∀ i ∈ paid, ∀ j ∈ paid,
    s.eligible hs i → s.eligible hs j →
    ((¬tag i ∧ ¬tag j ∧ s.cap i = s.cap j) ∨
      (tag i ∧ tag j ∧ (s.rule i).gives = (s.rule j).gives)) → i = j

theorem dual_sub {paid xs : List I} (d : s.dual paid) (sublist : ∀ i ∈ xs, i ∈ paid) :
    s.dual xs := by
  intro hs
  obtain ⟨tag,h⟩ := d hs
  exact ⟨tag,fun i hi j hj => h i (sublist i hi) j (sublist j hj)⟩

private theorem hit {v : Val A} {bs : List (List A)} {hs : List (Option A)}
    (n : ¬(Part.shared bs hs).holds v) : ∃ b ∈ bs, ∃ h ∈ hs, ¬obey v ⟨b,h⟩ := by
  simpa only [Part.holds,Classical.not_forall,exists_prop] using n

theorem shared_bound (c : s.Certified) {xs : List I} (nd : xs.Nodup) (d : s.dual xs)
    (bs : List (List A)) (hs : List (Option A))
    (sound : ∀ v, s.model v → (Part.shared bs hs).holds v)
    (rejected : ∀ i ∈ xs, ¬(Part.shared bs hs).holds (s.point i)) :
    xs.length ≤ bs.length + hs.length := by
  obtain ⟨tag,admissible⟩ := d hs
  let allowed := fun i => s.live i ∧ tag i
  let ticket := fun (i : I) (k : Sum (List A) (Option A)) =>
    ∃ b ∈ bs, ∃ h ∈ hs, ¬obey (s.point i) ⟨b,h⟩ ∧
      ((¬allowed i ∧ k = Sum.inl b) ∨ (allowed i ∧ k = Sum.inr h))
  let slots : List (Sum (List A) (Option A)) := bs.map Sum.inl ++ hs.map Sum.inr
  have part {b h} (hb : b ∈ bs) (hh : h ∈ hs) : s.sound ⟨b,h⟩ :=
    fun v hv => sound v hv b hb h hh
  have entry {i b h} (hb : b ∈ bs) (hh : h ∈ hs) (live : s.live i)
      (n : ¬obey (s.point i) ⟨b,h⟩) : s.eligible hs i := by
    have same : h = (s.rule i).gives := forced_head c live (part hb hh) n
    exact ⟨live,same ▸ hh,fun z hz => sound _ (c.repair i live) b hb z hz
      fun x hx => Or.inl ((miss n).1 x hx)⟩
  suffices xs.length ≤ slots.length by simpa [slots]
  apply count nd ticket
  · intro i hi
    obtain ⟨b,hb,h,hh,n⟩ := hit (rejected i hi)
    by_cases use : allowed i
    · exact ⟨Sum.inr h,by simp [slots,hh],b,hb,h,hh,n,.inr ⟨use,rfl⟩⟩
    exact ⟨Sum.inl b,by simp [slots,hb],b,hb,h,hh,n,.inl ⟨use,rfl⟩⟩
  · rintro i hi j hj k ⟨b,hb,h,hh,n,f⟩ ⟨b',hb',h',hh',n',g⟩
    by_cases ne : i = j
    · exact ne
    rcases f with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;> rcases g with ⟨w,e⟩ | ⟨w,e⟩ <;> cases e
    · obtain ⟨p,q,same⟩ := one_input c ne (r := ⟨b,h⟩) (t := ⟨b,h'⟩) rfl
        (part hb hh) n (part hb' hh') n'
      exact admissible i hi j hj (entry hb hh p n) (entry hb' hh' q n')
        (.inl ⟨fun a => u ⟨p,a⟩,fun a => w ⟨q,a⟩,same⟩)
    · have x := forced_head c u.1 (part hb hh) n
      have y := forced_head c w.1 (part hb' hh') n'
      exact admissible i hi j hj (entry hb hh u.1 n) (entry hb' hh' w.1 n')
        (.inr ⟨u.2,w.2,x.symm.trans y⟩)

/-- 只对第一次覆盖的格计数。每块的界允许不同的分配办法。 -/
theorem cover_bound {paid : List I} (nd : paid.Nodup)
    (ps : List X) (hit : X → I → Prop) (cost : X → Nat)
    (budget : ∀ p ∈ ps, ∀ xs : List I, xs.Nodup → (∀ i ∈ xs, i ∈ paid) →
      (∀ i ∈ xs, hit p i) → xs.length ≤ cost p)
    (hitAll : ∀ i ∈ paid, ∃ p ∈ ps, hit p i) :
    paid.length ≤ (ps.map cost).sum := by
  classical
  induction ps generalizing paid with
  | nil =>
    cases paid with
    | nil => exact Nat.zero_le _
    | cons i _ =>
      obtain ⟨_,h,_⟩ := hitAll i (by simp)
      cases h
  | cons p ps ih =>
    let pred := fun i => decide (hit p i)
    have head : (paid.filter pred).length ≤ cost p :=
      budget p (by simp) _ (nd.sublist List.filter_sublist)
        (fun _ h => (List.mem_filter.mp h).1)
        (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have tail : (paid.filter (fun i => !pred i)).length ≤ (ps.map cost).sum := by
      apply ih (nd.sublist List.filter_sublist)
        (fun q h xs uniq sublist => budget q (by simp [h]) xs uniq
          (fun i hi => (List.mem_filter.mp (sublist i hi)).1))
      intro i hi
      obtain ⟨mem,no⟩ := List.mem_filter.mp hi
      obtain ⟨q,hq,n⟩ := hitAll i mem
      rcases List.mem_cons.mp hq with e | hd
      · subst q
        simp [pred,n] at no
      exact ⟨q,hd,n⟩
    rw [← (List.filter_append_perm pred paid).length_eq,List.length_append,
      List.map_cons,List.sum_cons]
    exact Nat.add_le_add head tail

/-- 任意重写可混合直写、单层共用和拒绝。不同共用组允许相互重叠。 -/
theorem layered_bound (c : s.Certified) {paid : List I} (nd : paid.Nodup) (d : s.dual paid)
    (ps : List (Part A)) (exactly : ∀ v, s.model v ↔ s.prop v ∧ ∀ p ∈ ps, p.holds v) :
    paid.length ≤ (ps.map Part.cost).sum := by
  classical
  have sound : ∀ p ∈ ps, ∀ v, s.model v → p.holds v :=
    fun p hp v hv => ((exactly v).mp hv).2 p hp
  refine cover_bound nd ps (fun p i => ¬p.holds (s.point i)) Part.cost ?_
    (fun i _ => rejected_part c ps Part.holds exactly i)
  intro p hp xs distinct subset rej
  have valid := sound p hp
  cases p with
  | direct r =>
    change _ ≤ [r].length
    exact count distinct (fun i (_ : Law A) => ¬obey (s.point i) r)
      (fun i hi => ⟨r,by simp,rej i hi⟩)
      (fun _ _ _ _ _ a b => separate c valid a b)
  | shared bs hs =>
    exact shared_bound c distinct (dual_sub d subset) bs hs valid rej

end Test

/-- 可在出口保留本支额外条件。先展平再读出与存在相容标记等价。
    特别地，共用同一入口不把不同出口的局部条件互相转用。 -/
theorem conditioned (bs : List (List A)) (rs : List (Law A)) (v : Val A) :
    (∀ b ∈ bs, ∀ r ∈ rs, obey v ⟨b ++ r.needs,r.gives⟩) ↔
    ∃ mark : Prop, (∀ b ∈ bs, contains v b → mark) ∧
      ∀ r ∈ rs, mark → obey v r := by
  constructor
  · intro ok
    refine ⟨∃ b ∈ bs, contains v b,fun b hb p => ⟨b,hb,p⟩,?_⟩
    rintro r hr ⟨b,hb,p⟩ q
    exact ok b hb r hr fun x hx =>
      (List.mem_append.mp hx).elim (p x) (q x)
  · rintro ⟨_,start,read⟩ b hb r hr p
    exact read r hr (start b hb (fun x hx => p x (List.mem_append.mpr (.inl hx))))
      fun x hx => p x (List.mem_append.mpr (.inr hx))

/-- 每个原支可直接保留，或由一对入口、出口恢复。逐块将计入的格分给
    本行或本列后，任意交叠覆盖仍有同一个下界。单写的格只有一个位置。 -/
theorem conditioned_bound {paid : List I} (nd : paid.Nodup)
    (blocks : List X) (has : X → I → Prop) (positions : X → List Y)
    (assign : ∀ b ∈ blocks, ∃ use : I → Y → Prop,
      (∀ i ∈ paid, has b i → ∃ k ∈ positions b, use i k) ∧
      ∀ i ∈ paid, ∀ j ∈ paid, ∀ k, use i k → use j k → i = j)
    (cover : ∀ i ∈ paid, ∃ b ∈ blocks, has b i) :
    paid.length ≤ (blocks.map (fun b => (positions b).length)).sum := by
  refine Test.cover_bound nd blocks has _ ?_ cover
  intro b hb xs uniq subset hitAll
  obtain ⟨use,seat,once⟩ := assign b hb
  exact count uniq use (fun i hi => seat i (subset i hi) (hitAll i hi))
    (fun i hi j hj => once i (subset i hi) j (subset j hj))

def erase (v : Val A) (x : A) : Val A := fun a => v a ∧ a ≠ x

/-- 即使中间变量可多层交互，删去原可见判断后若从真变假，必须有一条
    以该判断为唯一后件的律。背景要求在删除单一可见肯定项后仍然成立。 -/
theorem hidden_bound {B : Type} (original : Val A → Prop)
    (sensitive : List A) (nd : sensitive.Nodup)
    (witness : ∀ x ∈ sensitive, ∃ v, original v ∧ ¬original (erase v x))
    (ambient : Val A → Val B → Prop)
    (down : ∀ v w x, ambient v w → ambient (erase v x) w)
    (rs : List (Law (Sum A B)))
    (exactly : ∀ v, original v ↔
      ∃ w, ambient v w ∧ ∀ r ∈ rs, obey (Sum.elim v w) r) :
    sensitive.length ≤ rs.length := by
  apply count nd (fun x r => r.gives = some (Sum.inl x))
  · intro x hx
    obtain ⟨v,ok,bad⟩ := witness x hx
    obtain ⟨w,aw,all⟩ := (exactly v).mp ok
    apply Classical.byContradiction
    intro no
    apply bad
    refine (exactly _).mpr ⟨w,down _ _ _ aw,?_⟩
    intro r hr ready
    have prev : contains (Sum.elim v w) r.needs := by
      intro z hz
      cases z with
      | inl y => exact (ready _ hz).1
      | inr y => exact ready _ hz
    obtain ⟨z,e,on⟩ := all r hr prev
    refine ⟨z,e,?_⟩
    cases z with
    | inl y => exact ⟨on,fun eq => no ⟨r,hr,eq ▸ e⟩⟩
    | inr y => exact on
  · exact fun _ _ _ _ _ h k => Sum.inl.inj (Option.some.inj (h.symm.trans k))

/-- 补入一批判断后能覆盖某反证，恰好要求原输入已覆盖其余项。 -/
theorem remaining_iff (e s added : Val A) :
    Within e (fun x => s x ∨ added x) ↔ Within (fun x => e x ∧ ¬added x) s := by
  refine ⟨fun h x hx => (h x hx.1).resolve_right hx.2,?_⟩
  intro h x hx
  exact (Classical.em (added x)).elim Or.inr fun n => .inl (h x ⟨hx,n⟩)

/-- 从模型读出的结果按关系 R 覆盖 D，当且仅当所有沿 R 保持的结论都能转给 D。
    R 取相等时检查观察投影，取包含时检查反证或正向后果。 -/
theorem boundary_iff (M : X → Prop) (read : X → Y) (D : Y → Prop)
    (R : Y → Y → Prop) (refl : ∀ y, R y y)
    (trans : ∀ a b c, R a b → R b c → R a c) :
    (∀ y, D y → ∃ x, M x ∧ R (read x) y) ↔
    ∀ P : Y → Prop, (∀ a b, R a b → P a → P b) →
      (∀ x, M x → P (read x)) → ∀ y, D y → P y := by
  constructor
  · intro cover P up old y hy
    obtain ⟨x,hx,le⟩ := cover y hy
    exact up _ _ le (old x hx)
  · intro all
    refine all (fun y => ∃ x, M x ∧ R (read x) y) ?_ (fun x hx => ⟨x,hx,refl _⟩)
    rintro a b le ⟨x,hx,h⟩
    exact ⟨x,hx,trans _ _ _ h le⟩

namespace Queries

def increasing (P : Val A → Prop) := ∀ u v, sub u v → P u → P v

/-- 明否也可作独立原子。向上保持的问题包括任意肯否原子的正向合取与析取。
    任一省表模型都含一个原模型，恰好等于保住全部此类必然后果。 -/
theorem positive_iff {old new : Val A → Prop} (loose : ∀ v, old v → new v) :
    (∀ P, increasing P → ((∀ u, old u → P u) ↔ (∀ u, new u → P u))) ↔
    ∀ v, new v → ∃ u, old u ∧ sub u v := by
  have cover := boundary_iff old id new sub (fun _ _ => id)
    (fun _ _ _ ab bc i hi => bc i (ab i hi))
  exact ⟨fun all => cover.mpr fun P up => (all P up).mp,
    fun h P up => ⟨cover.mp h P up,fun next u hu => next u (loose u hu)⟩⟩

end Queries

/-- 只保留可补性时，只需阻断已覆盖全域的原边界。比对时禁止重取输入域。 -/
theorem projection_iff {D P Q K : Val A → Prop}
    (legal : ∀ s, K s → D s)
    (complete : ∀ s, D s → (¬P s ↔ ∃ k, K k ∧ sub k s))
    (weaker : ∀ s, P s → Q s)
    (down : ∀ k s, sub k s → Q s → Q k) :
    (∀ s, D s → (P s ↔ Q s)) ↔ ∀ k, K k → ¬Q k := by
  have inside : ∀ k, K k → D k ∧ ¬P k := fun k hk =>
    ⟨legal k hk,(complete k (legal k hk)).mpr ⟨k,hk,fun _ => id⟩⟩
  rw [(Queries.positive_iff inside).mpr (fun s h => (complete s h.1).mp h.2)
    (fun s => ¬Q s) (fun k s le => mt (down k s le))]
  exact ⟨fun h s hs => mt (h s hs.1).mpr hs.2,
    fun h s hs => ⟨weaker s,fun q => Classical.byContradiction fun n => h s ⟨hs,n⟩ q⟩⟩

/-- 必取项齐后，逐个重放每种足够方案，再对每种方案各撤一项交叉检验。
    每次只要能使代表输入重新相容，便不能另有未列的方案。 -/
theorem alternatives_iff {blocked : Val I → Prop} {must on : Val I} (offer : X → Val I)
    (mono : ∀ u v, sub u v → blocked u → blocked v)
    (ready : sub must on)
    (enough : ∀ x, blocked (fun i => must i ∨ offer x i))
    (cut : ∀ f : X → I, (∀ x, offer x (f x)) → ¬blocked (fun i => ∀ x, i ≠ f x)) :
    blocked on ↔ ∃ x, sub (offer x) on := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro missing
    have gap : ∀ x, ∃ i, offer x i ∧ ¬on i := by
      simpa only [sub,Within,not_exists,Classical.not_forall,exists_prop] using missing
    obtain ⟨f,pick⟩ := (Core.fixed (fun x i => offer x i ∧ ¬on i)).mpr gap
    exact cut f (fun x => (pick x).1)
      (mono _ _ (fun i hi x e => (pick x).2 (e ▸ hi)) bad)
  · rintro ⟨x,subx⟩
    exact mono _ _ (fun i hi => hi.elim (ready i) (subx i)) (enough x)

/-- 仅保住规定输入已有的共同见证，原律表的任意子集都够。 -/
theorem prescribed {ok : X → Prop} {law : I → X → Prop}
    (inhabited : ∃ x, ok x ∧ ∀ i, law i x) :
    ∃ x, ok x ∧ ∀ keep : Val I, ∀ i, keep i → law i x := by
  obtain ⟨x,h,all⟩ := inhabited
  exact ⟨x,h,fun _ i _ => all i⟩

namespace Queries
open Solver.Options (Choice realizes)

/-- 每份规定输入的最小有向闭包能用两份补全的交来检验。
    交本身可以尚未选择析取成员。 -/
theorem forced_atom {old : Val A → Prop} {c u v : Val A}
    (least : ∀ w, old w → sub c w)
    (left : old u) (right : old v) (agree : sub (meet u v) c) (x : A) :
    (∀ w, old w → w x) ↔ c x :=
  ⟨fun h => agree x ⟨h u left,h v right⟩,fun h w hw => least w hw x h⟩

/-- 未列为外给的项只能由某个实际生效的末步产生。可逐项展开其来源，
    即使多个来源互相依赖，也不能据环凭空生成。 -/
theorem last_step {R : Law A → Prop} {g : Val A} {x : A} (absent : ¬g x)
    (has : Derived R g x) :
    ∃ r, R r ∧ r.gives = some x ∧ contains (Derived R g) r.needs := by
  cases has with
  | input a h => exact False.elim (absent h)
  | step r a hr eq all => exact ⟨r,hr,eq,all⟩

/-- 对已保住可补性的省表，先从一个旧模型检查其闭包不会违反任何原拒绝律。
    余下只需逐条复核有后件的原律。 -/
theorem restore {R S : Law A → Prop} {g : Val A}
    (fewer : ∀ r, S r → R r) (old : ∃ v, fits R g v)
    (positive : ∀ r, R r → r.gives ≠ none → obey (Derived S g) r) :
    fits R g (Derived S g) := by
  obtain ⟨v,m⟩ := old
  have part : fits S g v := ⟨m.1,fun r rs => m.2 r (fewer r rs)⟩
  refine ⟨Derived.input,fun r hr => ?_⟩
  by_cases empty : r.gives = none
  · intro all
    obtain ⟨x,e,_⟩ := m.2 r hr fun a ha => Joint.least part (all a ha)
    simp [empty] at e
  exact positive r hr empty

variable {R : Law Int → Prop} {O : Choice → Prop} {g c v : Val Int}

/-- 只取省表模型中实际可用的成员，且只对最小闭包已触发的选择补值。 -/
def trim (O : Choice → Prop) (c v : Val Int) (x : Int) :=
  c x ∨ ∃ o, O o ∧ c o.trigger ∧ ∃ p ∈ o.members, p.1 = x ∧ v x ∧ ¬v p.2

theorem trim_choices
    (guard : ∀ r, R r → ∀ o, O o → ∀ p ∈ o.members, p.1 ∈ r.needs → p.2 ∈ r.needs)
    (stable : ∀ o, O o → ∀ z, O z → ∀ p ∈ z.members, p.1 ≠ o.trigger)
    (base : fits R g c) (part : sub c v) (chosen : ∀ o, O o → realizes v o) :
    fits R g (trim O c v) ∧ (∀ o, O o → realizes (trim O c v) o) ∧ sub (trim O c v) v := by
  have small : sub (trim O c v) v := by
    rintro x (h | ⟨_,_,_,_,_,_,yes,_⟩)
    · exact part _ h
    exact yes
  refine ⟨⟨fun x h => Or.inl (base.1 x h),?_⟩,?_,small⟩
  · intro r hr on
    have prior : contains c r.needs := by
      intro x hx
      rcases on x hx with h | ⟨o,ho,_,p,hp,e,_,ban⟩
      · exact h
      exact False.elim (ban (small _ (on _ (guard _ hr _ ho _ hp (e.symm ▸ hx)))))
    obtain ⟨x,e,h⟩ := base.2 r hr prior
    exact ⟨x,e,.inl h⟩
  · intro o ho trigger
    have old : c o.trigger := by
      rcases trigger with h | ⟨z,hz,_,p,hp,e,_⟩
      · exact h
      exact False.elim (stable _ ho _ hz _ hp e)
    obtain ⟨p,hp,h,free⟩ := chosen _ ho (part _ old)
    exact ⟨p,hp,.inr ⟨o,ho,old,p,hp,rfl,h,free⟩,fun no => free (small _ no)⟩

end Queries

namespace Cases

/-- 两书在本记录中都说见肝之病，保留两条有向对应后仍须有一条预断律。 -/
theorem liver_pair (nj jg : Prop) :
    (∀ upper seen₁ seen₂ forecast : Prop, (seen₁ ↔ seen₂) →
      ((nj → upper → seen₁ → forecast) ∧ (jg → upper → seen₂ → forecast) ↔
       (upper → seen₁ → forecast) ∧ (upper → seen₂ → forecast))) ↔ nj ∨ jg := by
  constructor
  · intro all
    have h := (all True True True (nj ∨ jg) Iff.rfl).mp
      ⟨fun n _ _ => Or.inl n,fun j _ _ => Or.inr j⟩
    exact h.1 trivial trivial
  · intro keep u a b f align
    constructor
    · rintro ⟨n,j⟩
      rcases keep with k | k
      · exact ⟨n k,fun up seen => n k up (align.mpr seen)⟩
      exact ⟨fun up seen => j k up (align.mp seen),j k⟩
    exact fun h => ⟨fun _ => h.1,fun _ => h.2⟩

/-- 淋家、疮家和衄家可以共用一层入口。禁汗和受诊者仍然是两项。 -/
theorem three_classes (v : Val Int) :
    (Part.shared [[36412],[36414],[36417]] [some 2503,some 33957]).holds v ↔
    ((v 36412 ∨ v 36414 ∨ v 36417) → v 2503 ∧ v 33957) := by
  simp [Part.holds,obey,contains]
  grind

/-- 用同一共用关系推出两项结论，不能反过来互换三个入口。 -/
theorem no_synonym :
    ∃ v : Val Int, Replay.consistent v ∧
      (Part.shared [[36412],[36414],[36417]] [some 2503,some 33957]).holds v ∧
      v 36412 ∧ ¬v 36414 ∧ ¬v 36417 := by
  refine ⟨fun x => x = 36412 ∨ x = 2503 ∨ x = 33957,?_,(three_classes _).mpr ?_,by decide⟩
  · intro a h k
    omega
  · intro _
    decide

/-- 只在同人同次同义下法的附加读法中，把宜“下之”转成宜“下”。 -/
theorem purge_alignment (v : Val Int) (patient : v 2503) (pain : v 43506)
    (weak : v 37765) (jin : obey v ⟨[2503,43506],some 40696⟩)
    (shang : obey v ⟨[37765],some 16562⟩) (align : v 40696 → v 37037)
    (ban : obey v ⟨[16562,37037],none⟩) : False := by
  simp [obey,contains,patient,pain,weak] at jin shang ban
  grind

end Cases
end MedicalHarness.Unified.Irredundance

/-! 保留每个可见有号赋值时的多层律数。可见与隐项都允许未给。
    将固定的同项肯否互斥与可以任意自选的背景分开。 -/
namespace MedicalHarness.Unified.Irredundance.Factor
open Global Global.Joint
variable {A B : Type}

def put (v : Val A) (x : A) : Val A := fun a => v a ∨ a = x

/-- 点本身不满足原表。补一个后件或撤去指定前件之一时，应各自能恢复。
    只撤不补的点允许适用于拒绝律。 -/
structure Probe (A : Type) where
  point : Val A
  insert : Option A
  remove : Val A

def Probe.near (p : Probe A) (u : Val A) :=
  (∃ a, p.insert = some a ∧ u = put p.point a) ∨
    ∃ x, p.remove x ∧ u = erase p.point x

def Probe.good (p : Probe A) (old visible : Val A → Prop) :=
  visible p.point ∧ ¬old p.point ∧ (∃ u, p.near u) ∧ ∀ u, p.near u → old u

/-- 同一隐律若能同时排除两点，须各读到对方持有的一个撤项。
    同一显律则须读到两边所有撤项，且后件须与补项相符。 -/
def Probe.hits (p q : Probe A) := ∃ x, p.remove x ∧ q.point x
def Probe.agrees (p q : Probe A) (a : A) :=
  ¬p.point a ∧ (∀ h, p.insert = some h → h = a) ∧ sub p.remove q.point
def Probe.overlap (p q : Probe A) :=
  (p.hits q ∧ q.hits p) ∨ ∃ a, p.agrees q a ∧ q.agrees p a

def Probe.uses (p : Probe A) (r : Law (A ⊕ B)) :=
  (∀ x, Sum.inl x ∈ r.needs → p.point x) ∧
  match r.gives with
  | some (.inl a) => ¬p.point a ∧ (∀ h, p.insert = some h → h = a) ∧
      ∀ x, p.remove x → Sum.inl x ∈ r.needs
  | _ => ∃ x, p.remove x ∧ Sum.inl x ∈ r.needs

private theorem shared {p q : Probe A} {r : Law (A ⊕ B)}
    (a : p.uses r) (b : q.uses r) : p.overlap q := by
  obtain ⟨pa,ca⟩ := a
  obtain ⟨pb,cb⟩ := b
  cases e : r.gives with
  | none =>
    rw [e] at ca cb
    obtain ⟨x,hx,ex⟩ := ca
    obtain ⟨y,hy,ey⟩ := cb
    exact .inl ⟨⟨x,hx,pb x ex⟩,y,hy,pa y ey⟩
  | some z =>
    cases z with
    | inl z =>
      rw [e] at ca cb
      obtain ⟨a,c,f⟩ := ca
      obtain ⟨b,d,g⟩ := cb
      exact .inr ⟨z,⟨a,c,fun x h => pb x (f x h)⟩,b,d,fun y h => pa y (g y h)⟩
    | inr z =>
      rw [e] at ca cb
      obtain ⟨x,hx,ex⟩ := ca
      obtain ⟨y,hy,ey⟩ := cb
      exact .inl ⟨⟨x,hx,pb x ex⟩,y,hy,pa y ey⟩

/-- 各邻点先独立扩充。只取隐值的交，配上原反例。若违反显律，撤任一项的
    邻点均须躲开该律。若违反隐律，至少有一个邻点躲开。推导层数不限。 -/
theorem exclude {old visible : Val A → Prop} {hidden : Val B → Prop}
    {rs : List (Law (A ⊕ B))} (down : ∀ u v, hidden v → sub u v → hidden u)
    (exactly : ∀ v, old v ↔ visible v ∧
      ∃ w, hidden w ∧ ∀ r ∈ rs, obey (Sum.elim v w) r)
    {p : Probe A} (ok : p.good old visible) : ∃ r ∈ rs, p.uses r := by
  obtain ⟨leg,bad,⟨u,hu⟩,near⟩ := ok
  let N := {v // p.near v}
  let all (i : N) := ((exactly i.val).mp (near _ i.property)).2
  let w (i : N) := Classical.choose (all i)
  have fit (i : N) : hidden (w i) ∧ ∀ r ∈ rs, obey (Sum.elim i.val (w i)) r :=
    Classical.choose_spec (all i)
  let z : Val B := fun b => ∀ i, w i b
  have hz : hidden z := down z _ (fit ⟨u,hu⟩).1 (fun _ k => k _)
  have lost : ¬∀ r ∈ rs, obey (Sum.elim p.point z) r :=
    fun h => bad ((exactly _).mpr ⟨leg,z,hz,h⟩)
  obtain ⟨r,hr,n⟩ : ∃ r ∈ rs, ¬obey (Sum.elim p.point z) r := by
    simpa only [Classical.not_forall,exists_prop] using lost
  obtain ⟨on,off⟩ := miss n
  have read (x : A) (e : Sum.inl x ∈ r.needs) : p.point x := on _ e
  have force (i : N) (cover : ∀ x, Sum.inl x ∈ r.needs → i.val x) :
      ∃ a, r.gives = some a ∧ Sum.elim i.val (w i) a := by
    apply (fit i).2 r hr
    rintro (x|b) hx
    · exact cover x hx
    · exact (show z b from on (.inr b) hx) i
  have entry (outside : ∀ a, r.gives ≠ some (.inl a)) :
      ∃ x, p.remove x ∧ Sum.inl x ∈ r.needs := by
    apply Classical.byContradiction
    intro none
    have push (i : N) : ∃ a, r.gives = some a ∧ Sum.elim i.val (w i) a := by
      apply force i
      intro x ex
      rcases i.property with ⟨a,_,e⟩|⟨a,ha,e⟩
      · rw [e]
        exact .inl (read _ ex)
      · rw [e]
        exact ⟨read _ ex,fun eq => none ⟨a,ha,eq ▸ ex⟩⟩
    obtain ⟨a,e,_⟩ := push ⟨u,hu⟩
    cases a with
    | inl a => exact outside a e
    | inr a =>
      apply off _ e
      change ∀ i, w i a
      intro i
      obtain ⟨b,d,hb⟩ := push i
      rw [Option.some.inj (d.symm.trans e)] at hb
      exact hb
  refine ⟨r,hr,read,?_⟩
  cases e : r.gives with
  | none => exact entry (by simp [e])
  | some a =>
    cases a with
    | inr b => exact entry (by simp [e])
    | inl a =>
      have absent : ¬p.point a := off _ e
      refine ⟨absent,?_,?_⟩
      · intro h mark
        let i : N := ⟨put p.point h,.inl ⟨h,mark,rfl⟩⟩
        obtain ⟨b,d,hb⟩ := force i (fun x hx => .inl (read x hx))
        rw [Option.some.inj (d.symm.trans e)] at hb
        have yes : put p.point h a := hb
        exact (yes.resolve_left absent).symm
      · intro x del
        apply Classical.byContradiction
        intro no
        let i : N := ⟨erase p.point x,.inr ⟨x,del,rfl⟩⟩
        obtain ⟨b,d,hb⟩ := force i (fun y hy => ⟨read y hy,fun eq => no (eq ▸ hy)⟩)
        rw [Option.some.inj (d.symm.trans e)] at hb
        have yes : erase p.point x a := hb
        exact absent yes.1

theorem lower {old visible : Val A → Prop} {hidden : Val B → Prop}
    {rs : List (Law (A ⊕ B))} (down : ∀ u v, hidden v → sub u v → hidden u)
    (exactly : ∀ v, old v ↔ visible v ∧
      ∃ w, hidden w ∧ ∀ r ∈ rs, obey (Sum.elim v w) r)
    (tests : List (Probe A)) (nd : tests.Nodup)
    (good : ∀ p ∈ tests, p.good old visible)
    (apart : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q) :
    tests.length ≤ rs.length := by
  apply count nd Probe.uses
  · exact fun p hp => exclude down exactly (good p hp)
  · exact fun _ hp _ hq _ a b => apart _ hp _ hq (shared a b)

/-! 反向消去标记。新增位置只读正号，不受旧背景约束。
    A 里可以已有其他标记，入口、出口的共用条件可以重复。 -/

def view (v : Val (A ⊕ Unit)) (x : A) := v (.inl x)

def keep (r : Law A) : Law (A ⊕ Unit) :=
  ⟨r.needs.map Sum.inl,r.gives.map Sum.inl⟩

def entry (b : List A) : Law (A ⊕ Unit) :=
  ⟨b.map Sum.inl,some (.inr ())⟩

def exit (r : Law A) : Law (A ⊕ Unit) :=
  ⟨.inr () :: (keep r).needs,(keep r).gives⟩

def fold (rest : List (Law A)) (bs : List (List A)) (rs : List (Law A)) :=
  rest.map keep ++ bs.map entry ++ rs.map exit

private theorem unfolded (w : Val (A ⊕ Unit)) (rest : List (Law A))
    (bs : List (List A)) (rs : List (Law A)) :
    (∀ r ∈ fold rest bs rs, obey w r) ↔
    (∀ r ∈ rest, obey (view w) r) ∧ (∀ b ∈ bs, contains (view w) b → w (.inr ())) ∧
    ∀ r ∈ rs, w (.inr ()) → obey (view w) r := by
  have k (r : Law A) : obey w (keep r) ↔ obey (view w) r := by
    obtain ⟨b,_|a⟩ := r <;> simp [keep,obey,contains,view]
  have e (b : List A) : obey w (entry b) ↔ (contains (view w) b → w (.inr ())) := by
    simp [entry,obey,contains,view]
  have x (r : Law A) : obey w (exit r) ↔ (w (.inr ()) → obey (view w) r) := by
    rw [← k]
    simp [exit,obey,contains]
  simp only [fold,List.forall_mem_append,List.forall_mem_map,k,e,x,and_assoc]

/-- 逆展时只比较后件和前件成员。重复读同一前件，或同一条律出现多次，
    都不改变模型。条数另按实际交付的表计算。 -/
theorem normalized (v : Val A) (left right : List (Law A))
    (same : ∀ h (P : A → Prop),
      (∃ r ∈ left, r.gives = h ∧ ∀ x, x ∈ r.needs ↔ P x) ↔
      (∃ r ∈ right, r.gives = h ∧ ∀ x, x ∈ r.needs ↔ P x)) :
    (∀ r ∈ left, obey v r) ↔ ∀ r ∈ right, obey v r := by
  constructor
  · intro ok r hr on
    obtain ⟨s,hs,e,a⟩ := (same r.gives (· ∈ r.needs)).mpr ⟨r,hr,rfl,fun _ => .rfl⟩
    rw [← e]
    exact ok s hs (fun x m => on x ((a x).mp m))
  · intro ok r hr on
    obtain ⟨s,hs,e,a⟩ := (same r.gives (· ∈ r.needs)).mp ⟨r,hr,rfl,fun _ => .rfl⟩
    rw [← e]
    exact ok s hs (fun x m => on x ((a x).mp m))

/-- 原表中若一组律展开为每一入口配每一出口，保留剩余律并引入一个新标记，
    则前后表精确投影。输入上一轮已证的投影即可逐层复合。 -/
theorem layer {X : Type} {T : X → Prop} {p : Val A → X} (bg : Val A → Prop)
    (rest : List (Law A)) (bs : List (List A)) (rs : List (Law A))
    (prior : ExactProjection T (fun v => bg v ∧ (∀ r ∈ rest, obey v r) ∧
      ∀ b ∈ bs, ∀ r ∈ rs, obey v ⟨b ++ r.needs,r.gives⟩) p) :
    (fold rest bs rs).length = rest.length + bs.length + rs.length ∧
    ExactProjection T (fun w => bg (view w) ∧ ∀ r ∈ fold rest bs rs, obey w r)
      (p ∘ view) := by
  refine ⟨by simp [fold,Nat.add_assoc],Core.compose prior (Core.projection _ _ _ ?_ ?_)⟩
  · rintro w ⟨legal,ok⟩
    obtain ⟨preserved,x,y⟩ := (unfolded _ _ _ _).mp ok
    exact ⟨legal,preserved,(conditioned bs rs _).mpr ⟨w (.inr ()),x,y⟩⟩
  · rintro v ⟨legal,preserved,ok⟩
    obtain ⟨m,x,y⟩ := (conditioned bs rs v).mp ok
    exact ⟨Sum.elim v (fun _ => m),⟨legal,(unfolded _ _ _ _).mpr ⟨preserved,x,y⟩⟩,rfl⟩

/-! 只要求删可见项仍符合背景时，可以把旧模型整个藏进背景。
    这一不合研究要求的对照检验说明为什么须固定背景。 -/

def table (bg : Val A → Prop) (rules : List (Law A)) (v : Val A) :=
  bg v ∧ ∀ r ∈ rules, obey v r

def copy (a : A) : Law (A ⊕ A) := ⟨[.inr a],some (.inl a)⟩

/-- 从有实例的前件读到的所有后件都在名单中。另证每个后件有单删反例。
    若背景可自选且只要求可见项删减封闭，恰好只用名单长度这么多律。 -/
theorem free_minimum (bg : Val A → Prop) (rules : List (Law A))
    (down : ∀ v w, bg w → sub v w → bg v)
    (heads : List A) (nd : heads.Nodup)
    (witness : ∀ x ∈ heads, ∃ v, table bg rules v ∧ ¬table bg rules (erase v x))
    (coverage : ∀ w, table bg rules w → ∀ r ∈ rules, contains w r.needs →
      ∀ a, r.gives = some a → a ∈ heads) :
    (∀ (B : Type) (ambient : Val A → Val B → Prop)
      (_ : ∀ v w x, ambient v w → ambient (erase v x) w) (rs : List (Law (A ⊕ B))),
      (∀ v, table bg rules v ↔ ∃ w, ambient v w ∧ ∀ r ∈ rs, obey (Sum.elim v w) r) →
      heads.length ≤ rs.length) ∧
    ∃ (ambient : Val A → Val A → Prop) (rs : List (Law (A ⊕ A))),
      (∀ v w x, ambient v w → ambient (erase v x) w) ∧ rs.length = heads.length ∧
      ∀ v, table bg rules v ↔ ∃ w, ambient v w ∧ ∀ r ∈ rs, obey (Sum.elim v w) r := by
  refine ⟨fun _ a d rs => hidden_bound _ heads nd witness a d rs,?main⟩
  case main =>
    refine ⟨fun v w => table bg rules w ∧ sub v w,heads.map copy,
      fun _ _ _ h => ⟨h.1,fun _ k => h.2 _ k.1⟩,List.length_map _,?_⟩
    intro v
    constructor
    · intro ok
      refine ⟨v,⟨ok,fun _ => id⟩,?_⟩
      rintro _ hr pass
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨.inl a,rfl,pass (.inr a) List.mem_cons_self⟩
    · rintro ⟨w,⟨ok,incl⟩,pass⟩
      refine ⟨down v w ok.1 incl,?_⟩
      intro r hr start
      have on : contains w r.needs := fun a e => incl a (start a e)
      obtain ⟨a,e,wa⟩ := ok.2 r hr on
      have hit := coverage w ok r hr on a e
      obtain ⟨y,hy,val⟩ := pass (copy a) (List.mem_map_of_mem hit) (by
        intro x h
        obtain rfl : x = Sum.inr a := List.mem_singleton.mp h
        exact wa)
      have eq : y = .inl a := (Option.some.inj hy).symm
      rw [eq] at val
      exact ⟨a,e,val⟩

/-- 两项在固定背景下能同给时，另禁二者同立要计一条律。
    若旧模型可以免费放进背景，这一条也会从计数中消失。 -/
theorem denial_gap (bg : Val A → Prop) (down : ∀ v w, bg w → sub v w → bg v)
    (a b : A) (u : Val A) (valid : bg u) (ha : u a) (hb : u b) :
    let old := table bg [⟨[a,b],none⟩]
    (∃ amb : Val A → Val A → Prop,
      (∀ v w x, amb v w → amb (erase v x) w) ∧ (∀ v, old v ↔ ∃ w, amb v w)) ∧
    ∀ (B : Type) (hidden : Val B → Prop) (rs : List (Law (A ⊕ B))),
      (∀ v, old v ↔ bg v ∧ ∃ w, hidden w ∧ ∀ r ∈ rs, obey (Sum.elim v w) r) →
      1 ≤ rs.length := by
  intro old
  constructor
  · obtain ⟨amb,rs,d,len,exactly⟩ := (free_minimum bg [⟨[a,b],none⟩] down [] (by simp)
      (by simp) (by simp)).2
    have empty : rs = [] := List.length_eq_zero_iff.mp len
    exact ⟨amb,d,fun v => by simpa [empty] using exactly v⟩
  · intro B hidden rs exactly
    cases rs with
    | cons => simp
    | nil =>
      have start : old (fun _ => False) :=
        ⟨down _ u valid (fun _ h => h.elim),by simp [obey,contains]⟩
      obtain ⟨w,ok,_⟩ := ((exactly _).mp start).2
      have bad : old u := (exactly _).mpr ⟨valid,w,ok,by simp⟩
      obtain ⟨_,e,_⟩ := bad.2 _ List.mem_cons_self (by simp [contains,ha,hb])
      contradiction

end MedicalHarness.Unified.Irredundance.Factor

namespace MedicalHarness.Unified.Irredundance.Factor
open Global Global.Joint
variable {A B : Type}

abbrev Clause (A B : Type) := Law (A ⊕ B)
def vis (r : Clause A B) (v : Val A) := ∀ x, Sum.inl x ∈ r.needs → v x
def hid (r : Clause A B) (w : Val B) := ∀ y, Sum.inr y ∈ r.needs → w y

/-- 固定可见集合后，仅靠隐后件律从空集推得的项。 -/
inductive H (rs : List (Clause A B)) (v : Val A) : Val B
  | step (r : Clause A B) (b : B) : r ∈ rs → r.gives = some (.inr b) →
      vis r v → (∀ y, Sum.inr y ∈ r.needs → H rs v y) → H rs v b

variable {rs : List (Clause A B)} {v u : Val A} {w : Val B} {r : Clause A B} {b : B}

def ClosedAt (rs : List (Clause A B)) (v : Val A) (w : Val B) :=
  ∀ r ∈ rs, ∀ b, r.gives = some (.inr b) → vis r v → hid r w → w b

theorem h_closed : ClosedAt rs v (H rs v) :=
  fun r m b e p q => .step r b m e p q

theorem h_least (c : ClosedAt rs v w) : sub (H rs v) w := by
  intro y e
  induction e with
  | step r a m g p _ ih => exact c r m a g p ih

theorem h_mono (rs : List (Clause A B)) (le : sub v u) : sub (H rs v) (H rs u) :=
  h_least (fun r m b e p q => h_closed r m b e (fun x k => le x (p x k)) q)

def Models (rs : List (Clause A B)) (v : Val A) (w : Val B) :=
  ∀ r ∈ rs, obey (Sum.elim v w) r

structure Exact (rs : List (Clause A B)) (old visible : Val A → Prop) (hidden : Val B → Prop) : Prop where
  down : ∀ w z, hidden z → sub w z → hidden w
  iff : ∀ v, old v ↔ visible v ∧ ∃ w, hidden w ∧ Models rs v w

variable {old visible : Val A → Prop} {hidden : Val B → Prop}

theorem body : contains (Sum.elim v w) r.needs ↔ vis r v ∧ hid r w := by
  constructor
  · intro h
    exact ⟨fun x => h (.inl x),fun y => h (.inr y)⟩
  · rintro ⟨a,b⟩ (x|y) m
    · exact a x m
    · exact b y m

theorem h_sound (ok : Models rs v w) : sub (H rs v) w := by
  apply h_least
  intro r m y e p q
  obtain ⟨z,eq,g⟩ := ok r m (body.mpr ⟨p,q⟩)
  rw [Option.some.inj (eq.symm.trans e)] at g
  exact g

theorem Exact.model (e : Exact rs old visible hidden) (h : old v) : Models rs v (H rs v) := by
  obtain ⟨_,w,_,ok⟩ := (e.iff v).mp h
  intro r m g
  obtain ⟨p,q⟩ := body.mp g
  obtain ⟨x,eq,a⟩ := ok r m (body.mpr ⟨p,fun y k => h_sound ok y (q y k)⟩)
  cases x with
  | inl x => exact ⟨_,eq,a⟩
  | inr y => exact ⟨_,eq,h_closed r m y eq p q⟩

theorem Exact.fire (e : Exact rs old visible hidden) {x : A}
    (bad : ¬old v) (leg : visible v) (yes : old (put v x)) :
    ∃ r ∈ rs, r.gives = some (.inl x) ∧ vis r v ∧ hid r (H rs v) := by
  have mon : sub (H rs v) (H rs (put v x)) := h_mono rs (fun _ a => .inl a)
  obtain ⟨_,w,legal,ok⟩ := (e.iff _).mp yes
  have valid := e.down _ w legal (fun y k => h_sound ok y (mon y k))
  have no : ¬Models rs v (H rs v) := fun a => bad ((e.iff v).mpr ⟨leg,_,valid,a⟩)
  obtain ⟨r,m,n⟩ : ∃ r ∈ rs, ¬obey (Sum.elim v (H rs v)) r := by
    simpa only [Models,Classical.not_forall,exists_prop] using no
  obtain ⟨f,g⟩ := miss n
  obtain ⟨p,q⟩ := body.mp f
  obtain ⟨a,d,h⟩ := ok r m (body.mpr ⟨fun y k => .inl (p y k),
    fun y k => h_sound ok y (mon y (q y k))⟩)
  cases a with
  | inl a =>
    have k : a = x := (show put v x a from h).resolve_left (g _ d)
    exact ⟨r,m,k ▸ d,p,q⟩
  | inr b => exact (g _ d (h_closed r m b d p q)).elim

/-- 所占之律在补回点的最小隐扩充中触发。这一要求可核对后来补入的其他入口。 -/
def Probe.pays (p : Probe A) (rs : List (Clause A B)) (r : Clause A B) :=
  p.uses r ∧ ∀ a, p.insert = some a → hid r (H rs (put p.point a))

theorem Probe.pays.supply {p : Probe A} (paid : p.pays rs r) (m : r ∈ rs)
    (g : r.gives = some (.inr b)) {a : A} (h : p.insert = some a)
    (incl : sub (put p.point a) v) : H rs v b :=
  h_mono rs incl b (h_closed r m b g (fun x k => .inl (paid.1.1 x k)) (paid.2 a h))

variable {tests : List (Probe A)}
def occupied (tests : List (Probe A)) (pick : Probe A → Clause A B) (r : Clause A B) :=
  ∃ p ∈ tests, pick p = r

/-- 先把隐项限于补回模型已推出的部分。所有邻点的最小闭包都在其中，
    因而删去读到界外隐项的律不影响本点的分配。 -/
theorem Exact.pay (e : Exact rs old visible hidden) {p : Probe A} (good : p.good old visible) :
    ∃ r ∈ rs, p.pays rs r := by
  classical
  cases h : p.insert with
  | none =>
    obtain ⟨r,m,a⟩ := exclude e.down e.iff good
    exact ⟨r,m,a,by simp [h]⟩
  | some a =>
    let top := put p.point a
    let high := H rs top
    let trimmed := rs.filter (fun r => decide (hid r high))
    have mem (r) : r ∈ trimmed ↔ r ∈ rs ∧ hid r high := by simp [trimmed]
    have vis' : p.good (fun v => old v ∧ sub v top) (fun v => visible v ∧ sub v top) := by
      refine ⟨⟨good.1,fun _ z => .inl z⟩,fun k => good.2.1 k.1,good.2.2.1,?_⟩
      intro u n
      refine ⟨good.2.2.2 u n,?_⟩
      rcases n with ⟨x,j,rfl⟩|⟨x,_,rfl⟩
      · obtain rfl := Option.some.inj (j.symm.trans h)
        exact fun _ z => z
      · exact fun _ z => .inl z.1
    let valid := fun w => hidden w ∧ sub w high
    have d : ∀ u v, valid v → sub u v → valid u :=
      fun u v hv incl => ⟨e.down _ _ hv.1 incl,fun y k => hv.2 y (incl y k)⟩
    have eq : ∀ v, (old v ∧ sub v top) ↔ (visible v ∧ sub v top) ∧
        ∃ w, valid w ∧ ∀ r ∈ trimmed, obey (Sum.elim v w) r := by
      intro z
      constructor
      · rintro ⟨ok,le⟩
        obtain ⟨leg,w,hw,all⟩ := (e.iff z).mp ok
        exact ⟨⟨leg,le⟩,_,⟨e.down _ _ hw (h_sound all),h_mono _ le⟩,
          fun r m => e.model ok r ((mem r).mp m).1⟩
      · rintro ⟨⟨leg,le⟩,w,hw,all⟩
        refine ⟨(e.iff _).mpr ⟨leg,w,hw.1,?_⟩,le⟩
        intro r m on
        exact all r ((mem r).mpr ⟨m,fun y k => hw.2 y ((body.mp on).2 y k)⟩) on
    obtain ⟨r,m,f⟩ := exclude d eq vis'
    obtain ⟨g,q⟩ := (mem r).mp m
    exact ⟨r,g,f,fun _ j => Option.some.inj (h.symm.trans j) ▸ q⟩

theorem Exact.assign (e : Exact rs old visible hidden)
    (good : ∀ p ∈ tests, p.good old visible) :
    ∃ pick : Probe A → Clause A B, ∀ p ∈ tests, pick p ∈ rs ∧ p.pays rs (pick p) := by
  classical
  have each (p : Probe A) : ∃ r : Clause A B, p ∈ tests → r ∈ rs ∧ p.pays rs r := by
    by_cases k : p ∈ tests
    · obtain ⟨r,m,n⟩ := e.pay (good p k)
      exact ⟨r,fun _ => ⟨m,n⟩⟩
    · exact ⟨⟨[],none⟩,fun a => (k a).elim⟩
  exact (Core.fixed (Y := fun _ => Clause A B)
    (fun p r => p ∈ tests → r ∈ rs ∧ p.pays rs r)).mpr each


end MedicalHarness.Unified.Irredundance.Factor

namespace MedicalHarness.Unified.Irredundance.Factor
variable {I B : Type}

/-- 另占一条显律的列用本列编号计数，其余列只能选本列有据的隐后件。 -/
def columnSlot (paid : I → Prop) (R : I → Val B) (i : I) : Val (I ⊕ B)
  | .inl j => paid i ∧ j = i
  | .inr y => ¬paid i ∧ R i y

private theorem outside_column (paid : I → Prop) (R : I → Val B)
    (live : ∀ i, ¬paid i → ∃ b, R i b) {i j : I} (ne : i ≠ j)
    (apart : ¬paid i → ¬paid j → ¬sub (R i) (R j)) :
    ∃ b, columnSlot paid R i b ∧ ¬columnSlot paid R j b := by
  by_cases hi : paid i
  · exact ⟨.inl i,⟨hi,rfl⟩,fun h => ne h.2⟩
  by_cases hj : paid j
  · obtain ⟨b,hb⟩ := live i hi
    exact ⟨.inr b,⟨hi,hb⟩,fun h => h.1 hj⟩
  apply Classical.byContradiction
  intro none
  exact apart hi hj fun b hb => Classical.byContradiction fun n =>
    none ⟨.inr b,⟨hi,hb⟩,fun h => n h.2⟩

/-- 两列都需隐后件时，只须第一列有一项不在第二列。 -/
theorem two_columns (paid : Fin 2 → Prop) (R : Fin 2 → Val B)
    (live : ∀ i, ¬paid i → ∃ b, R i b) (a : ¬paid 0 → ¬paid 1 → ¬sub (R 0) (R 1)) :
    ∃ x y, columnSlot paid R 0 x ∧ columnSlot paid R 1 y ∧ x ≠ y := by
  obtain ⟨x,hx,n⟩ := outside_column paid R live (by decide : (0 : Fin 2) ≠ 1) a
  have there : ∃ y, columnSlot paid R 1 y := by
    by_cases h : paid 1
    · exact ⟨.inl 1,h,rfl⟩
    obtain ⟨y,k⟩ := live 1 h
    exact ⟨.inr y,h,k⟩
  obtain ⟨y,hy⟩ := there
  exact ⟨x,y,hx,hy,fun e => n (e.symm ▸ hy)⟩

/-- 沿一圈逐对比较。任一列已有额外显律时，涉及该列的两处不可包含条件都可撤。 -/
theorem three_columns (paid : Fin 3 → Prop) (R : Fin 3 → Val B)
    (live : ∀ i, ¬paid i → ∃ b, R i b)
    (a : ¬paid 0 → ¬paid 2 → ¬sub (R 0) (R 2))
    (b : ¬paid 1 → ¬paid 0 → ¬sub (R 1) (R 0))
    (c : ¬paid 2 → ¬paid 1 → ¬sub (R 2) (R 1)) :
    ∃ x y z, columnSlot paid R 0 x ∧ columnSlot paid R 1 y ∧ columnSlot paid R 2 z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx,nx⟩ := outside_column paid R live (by decide : (0 : Fin 3) ≠ 2) a
  obtain ⟨y,hy,ny⟩ := outside_column paid R live (by decide : (1 : Fin 3) ≠ 0) b
  obtain ⟨z,hz,nz⟩ := outside_column paid R live (by decide : (2 : Fin 3) ≠ 1) c
  exact ⟨x,y,z,hx,hy,hz,fun e => ny (e ▸ hx),fun e => nx (e.symm ▸ hz),fun e => nz (e ▸ hy)⟩

end MedicalHarness.Unified.Irredundance.Factor

namespace MedicalHarness.Unified.Irredundance.Factor
open Global Global.Joint

/-! 两列可各有多个入口。反模型补齐共同入口之外的来源，检验一条额外律能否
    同时解释两组。列、试验点与反模型都只使用可见项。 -/
namespace Mixed
variable {A B : Type}

structure Side (A : Type) where
  col : Val A → Prop
  center : Val A
  ref : Val A
  head : A

structure Block (A : Type) where
  left : Side A
  right : Side A

def Block.has (g : Block A) (s : Side A) := s = g.left ∨ s = g.right

variable {rs : List (Clause A B)} {paid : Clause A B → Prop}
    {old visible : Val A → Prop} {hidden : Val B → Prop} {s t : Side A}
    {g f : Block A} {key r : Clause A B}

/-- 一列各点均可补回。已占用的显出口在此列至多一个。其余已占用入口
    所对应的补回模型可同时给入参照赋值，故能把各自的隐后件交给它。 -/
structure Valid (rs : List (Clause A B)) (paid : Clause A B → Prop)
    (old visible : Val A → Prop) (key : Clause A B) (s : Side A) : Prop where
  start : s.col s.center
  probe : ∀ v, s.col v → ¬old v ∧ visible v ∧ old (put v s.head)
  missing : old s.ref ∧ ¬s.ref s.head
  common : ∀ x, (∀ v, s.col v → v x) → s.ref x
  single : ∀ r ∈ rs, ∀ q ∈ rs, paid r → paid q →
    r.gives = some (.inl s.head) → q.gives = some (.inl s.head) →
    vis r s.center → ∀ v, s.col v → vis q v → r = q
  other : ∀ r ∈ rs, paid r → r ≠ key → vis r s.center →
    ∀ b, r.gives = some (.inr b) →
      ∃ p : Probe A, p.pays rs r ∧ ∃ a, p.insert = some a ∧ sub (put p.point a) s.ref

private theorem Valid.restore (ok : Valid rs paid old visible key s)
    (m : r ∈ rs) (used : paid r) (diff : r ≠ key) (p : vis r s.center)
    {b} (e : r.gives = some (.inr b)) : H rs s.ref b := by
  obtain ⟨_,pay,_,insert,le⟩ := ok.other r m used diff p b e
  exact pay.supply m e insert le

/-- 这些前提只查原律、补回模型和试验点。在任一给定分配下，可由它们
    推出单一出口与其余入口的供证，不必假设改写表已知。 -/
structure Data (tests : List (Probe A)) (old visible : Val A → Prop)
    (pivot : Probe A) (s : Side A) : Prop where
  start : s.col s.center
  probe : ∀ v, s.col v → ¬old v ∧ visible v ∧ old (put v s.head)
  missing : old s.ref ∧ ¬s.ref s.head
  common : ∀ x, (∀ v, s.col v → v x) → s.ref x
  marked : ∀ p ∈ tests, ∀ x, p.remove x → ∀ v, s.col v → v x →
    ∃ a, p.insert = some a ∧ a ≠ s.head
  supply : ∀ p ∈ tests, p ≠ pivot → ∀ x, p.remove x → s.center x →
    ∀ a, p.insert = some a → sub (put p.point a) s.ref

variable {tests : List (Probe A)} {pick : Probe A → Clause A B}

theorem Data.valid {pivot : Probe A} (d : Data tests old visible pivot s)
    (assign : ∀ p ∈ tests, p.pays rs (pick p))
    (unique : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q) :
    Valid rs (occupied tests pick) old visible (pick pivot) s := by
  have plain (p) (m : p ∈ tests) (e : (pick p).gives = some (.inl s.head))
      (v) (hv : s.col v) (read : vis (pick p) v) (q : Probe A) : p.agrees q s.head := by
    have shape := (assign p m).1.2
    rw [e] at shape
    obtain ⟨n,eq,all⟩ := shape
    refine ⟨n,eq,?_⟩
    intro x hx
    obtain ⟨a,ins,ne⟩ := d.marked p m x hx v hv (read _ (all x hx))
    exact (ne (eq a ins)).elim
  refine ⟨d.start,d.probe,d.missing,d.common,?_,?_⟩
  · rintro _ _ _ _ ⟨p,pm,rfl⟩ ⟨q,qm,rfl⟩ hp hq a v hv b
    exact congrArg pick (unique p pm q qm
      (.inr ⟨s.head,plain p pm hp _ d.start a q,plain q qm hq v hv b p⟩))
  · rintro _ _ ⟨p,m,rfl⟩ diff read b out
    have shape := (assign p m).1.2
    rw [out] at shape
    obtain ⟨x,hx,inBody⟩ := shape
    have center := read x inBody
    obtain ⟨a,ins,_⟩ := d.marked p m x hx _ d.start center
    exact ⟨p,assign p m,a,ins,d.supply p m (fun e => diff (congrArg pick e)) x hx center a ins⟩

def Fires (rs : List (Clause A B)) (s : Side A) (r : Clause A B) :=
  vis r s.center ∧ hid r (H rs s.center)

def Forces (rs : List (Clause A B)) (old : Val A → Prop) (s : Side A) (r : Clause A B) :=
  ∀ v, old v → sub s.ref v → hid r (H rs v) → v s.head

/-- 也适用于多个不同试验点只对应一条已计出口的列。 -/
theorem outlet (ex : Exact rs old visible hidden) (ok : Valid rs paid old visible key s)
    (fixed : ∀ r ∈ rs, r.gives = some (.inl s.head) → paid r) :
    ∃ r, (∀ v, s.col v → hid r (H rs v)) ∧ Forces rs old s r := by
  have fire (v) (hv : s.col v) := ex.fire (ok.probe v hv).1 (ok.probe v hv).2.1 (ok.probe v hv).2.2
  obtain ⟨r,m,out,front,_⟩ := fire _ ok.start
  have every (v) (hv : s.col v) : vis r v ∧ hid r (H rs v) := by
    obtain ⟨q,n,y,a,b⟩ := fire _ hv
    rw [ok.single r m q n (fixed r m out) (fixed q n y) out y front v hv a]
    exact ⟨a,b⟩
  refine ⟨r, fun v h => (every v h).2, ?_⟩
  intro v ov le ready
  have held : vis r v := fun x e => le x (ok.common x fun u hu => (every u hu).1 x e)
  obtain ⟨y,q,on⟩ := ex.model ov r m (body.mpr ⟨held,ready⟩)
  rw [Option.some.inj (q.symm.trans out)] at on
  exact on

/-- 第二种额外律在本列中心可用，而可见前件未全落入参照赋值。 -/
def Outside (rs : List (Clause A B)) (s : Side A) (r : Clause A B) :=
  Fires rs s r ∧ (∃ b, r.gives = some (.inr b)) ∧ ¬vis r s.ref

/-- 第三种律在左中心触发，后件不在左参照的隐闭包里。每个覆盖左参照
    而仍可缺左后件的模型，均不能给齐这条律的隐前件。 -/
def Fresh (rs : List (Clause A B)) (old : Val A → Prop) (s : Side A) (r : Clause A B) :=
  Fires rs s r ∧ (∃ b, r.gives = some (.inr b) ∧ ¬H rs s.ref b) ∧ Forces rs old s r

def Charge (rs : List (Clause A B)) (old : Val A → Prop) (g : Block A) (r : Clause A B) :=
  (∃ s, g.has s ∧ r.gives = some (.inl s.head)) ∨
  (∃ s, g.has s ∧ Outside rs s r) ∨ Fresh rs old g.left r

/-- 其他显、隐路径均已覆盖时，给入共同入口的隐后件就能重放中心全部推导。 -/
private theorem supply (ok : Valid rs paid old visible key s)
    (inside : ∀ r ∈ rs, ¬paid r → ¬Outside rs s r)
    {v : Val A} (le : sub s.ref v)
    (ready : ∀ b, key.gives = some (.inr b) → H rs v b) :
    sub (H rs s.center) (H rs v) := by
  intro b e
  induction e with
  | step r y m g p q ih =>
    by_cases same : r = key
    · exact ready y (same ▸ g)
    by_cases used : paid r
    · exact h_mono rs le y (ok.restore m used same p g)
    have f : vis r s.ref := Classical.byContradiction fun a =>
      inside r m used ⟨⟨p,q⟩,⟨y,g⟩,a⟩
    exact h_closed r m y g (fun x hx => le _ (f x hx)) ih

/-- 每组都要额外一律。右参照给齐了左列一个对照点的可见项，却仍可缺右后件。 -/
theorem additional (ex : Exact rs old visible hidden)
    (left : Valid rs paid old visible key g.left)
    (right : Valid rs paid old visible key g.right)
    (control : ∃ v, g.left.col v ∧ sub v g.right.ref) :
    ∃ r ∈ rs, ¬paid r ∧ Charge rs old g r := by
  apply Classical.byContradiction
  intro no
  have fixed (s) (hs : g.has s) (r) (m : r ∈ rs) (y : r.gives = some (.inl s.head)) :
      paid r := Classical.byContradiction fun n => no ⟨r,m,n,.inl ⟨s,hs,y⟩⟩
  have inside (s) (hs : g.has s) (r) (m : r ∈ rs) (n : ¬paid r) :
      ¬Outside rs s r := fun h => no ⟨r,m,n,.inr (.inl ⟨s,hs,h⟩)⟩
  have l : g.has g.left := .inl rfl
  have k : g.has g.right := .inr rfl
  obtain ⟨a,allA,forceA⟩ := outlet ex left (fixed _ l)
  obtain ⟨b,allB,forceB⟩ := outlet ex right (fixed _ k)
  have pass {s : Side A} (hs : g.has s) (ok : Valid rs paid old visible key s)
      {r : Clause A B} (on : hid r (H rs s.center)) (force : Forces rs old s r)
      {z : B} (e : key.gives = some (.inr z)) {v} (ov : old v) (le : sub s.ref v)
      (hz : H rs v z) : v s.head := by
    apply force v ov le
    have haveKey : ∀ y, key.gives = some (.inr y) → H rs v y := by
      intro y eq
      have eq' : y = z := Sum.inr.inj (Option.some.inj (eq.symm.trans e))
      exact eq'.symm ▸ hz
    exact fun y hy => supply ok (inside _ hs) le haveKey _ (on _ hy)
  -- 在首次越出左参照的隐闭包时，除共同入口后件外不能再有新项。
  have bound (z : B) (on : H rs g.left.center z) :
      H rs g.left.ref z ∨ key.gives = some (.inr z) := by
    induction on with
    | step r y m e p q ih =>
      by_cases same : r = key
      · exact .inr (same ▸ e)
      left
      by_cases used : paid r
      · exact left.restore m used same p e
      have f : vis r g.left.ref := Classical.byContradiction fun u =>
        inside _ l r m used ⟨⟨p,q⟩,⟨y,e⟩,u⟩
      apply Classical.byContradiction
      intro absent
      apply no
      refine ⟨r,m,used,.inr (.inr ⟨⟨p,q⟩,⟨y,e,absent⟩,?_⟩)⟩
      intro v ov le ready
      obtain ⟨z,hz,ez⟩ : ∃ z, Sum.inr z ∈ r.needs ∧ key.gives = some (.inr z) := by
        apply Classical.byContradiction
        intro none
        exact absent (h_closed r m y e f fun z hz =>
          (ih z hz).resolve_right fun eq => none ⟨z,hz,eq⟩)
      exact pass l left (allA _ left.start) forceA ez ov le (ready z hz)
  obtain ⟨v,hv,le⟩ := control
  apply left.missing.2 (forceA _ left.missing.1 (fun _ h => h) ?_)
  intro z hz
  apply (bound z (allA _ left.start z hz)).resolve_right
  intro e
  have on := h_mono rs le z (allA v hv z hz)
  exact right.missing.2 (pass k right (allB _ right.start) forceB e right.missing.1 (fun _ h => h) on)

/-- 前几组的可见后件和启动模型并集。已计隐律必须在该并集上启动。 -/
def Prior (rs : List (Clause A B)) (prev labels : Val A) (r : Clause A B) :=
  (∃ x, r.gives = some (.inl x) ∧ labels x) ∨
    ∃ b, r.gives = some (.inr b) ∧ vis r prev ∧ H rs prev b

structure Later (prev labels : Val A) (g : Block A) : Prop where
  heads : ∀ s, g.has s → ¬labels s.head
  separate : ∀ s, g.has s → ∀ x, s.center x → ¬prev x
  included : sub prev g.left.ref

/-- 允许给齐另一列的中心与本列的参照赋值，同时仍缺本列后件。 -/
def Witness (old : Val A → Prop) (s t : Side A) :=
  ∃ v, old v ∧ sub s.ref v ∧ sub t.center v ∧ ¬v s.head

/-- 逐对核验的可见条件。不要求各中心的交为空。 -/
structure Apart (old : Val A → Prop) (g f : Block A) : Prop where
  heads : ∀ s, g.has s → ∀ t, f.has t → s.head ≠ t.head
  pair : ∀ s, g.has s → ∀ t, f.has t →
    sub (meet s.center t.center) s.ref ∨ sub (meet s.center t.center) t.ref
  left : ∀ t, f.has t → sub (meet g.left.center t.center) t.ref ∨ Witness old g.left t
  right : ∀ s, g.has s → sub (meet f.left.center s.center) s.ref ∨ Witness old f.left s
  both : Witness old g.left f.left ∨ Witness old f.left g.left

private theorem visible_charge (c : Charge rs old g r) {x} (e : r.gives = some (.inl x)) :
    ∃ s, g.has s ∧ s.head = x := by
  rcases c with ⟨s,h,d⟩ | ⟨_,_,_,⟨_,d⟩,_⟩ | ⟨_,⟨_,d,_⟩,_⟩
  · exact ⟨s,h,Sum.inl.inj (Option.some.inj (d.symm.trans e))⟩
  · simp [e] at d
  · simp [e] at d

theorem after {prev labels} (later : Later prev labels g) (c : Charge rs old g r) :
    ¬Prior rs prev labels r := by
  rintro (⟨x,e,h⟩ | ⟨b,e,v,h⟩)
  · obtain ⟨s,hs,rfl⟩ := visible_charge c e
    exact later.heads s hs h
  rcases c with ⟨_,_,d⟩ | ⟨s,hs,⟨p,_⟩,_,no⟩ | ⟨_,⟨y,d,n⟩,_⟩
  · simp [e] at d
  · exact no fun x hx => (later.separate s hs x (p x hx) (v x hx)).elim
  · have eq : y = b := Sum.inr.inj (Option.some.inj (d.symm.trans e))
    exact n (h_mono rs later.included y (eq.symm ▸ h))

private theorem blocks (a : Fresh rs old s r) (b : Fires rs t r) :
    ¬Witness old s t := by
  rintro ⟨v,h,le,on,no⟩
  exact no (a.2.2 v h le fun y hy => h_mono rs on y (b.2 y hy))

private theorem cross (a : Fresh rs old s r) (b : Outside rs t r)
    (sep : sub (meet s.center t.center) t.ref ∨ Witness old s t) : False := by
  rcases sep with le|gap
  · exact b.2.2 fun x hx => le x ⟨a.1.1 x hx,b.1.1 x hx⟩
  · exact blocks a b.1 gap

theorem separate (sep : Apart old g f) (a : Charge rs old g r) (b : Charge rs old f r) :
    False := by
  rcases a with ⟨s,hs,e⟩ | a
  · obtain ⟨t,ht,eq⟩ := visible_charge b e
    exact sep.heads s hs t ht eq.symm
  rcases b with ⟨t,ht,e⟩ | b
  · obtain ⟨s,hs,eq⟩ := visible_charge (.inr a : Charge rs old g r) e
    exact sep.heads s hs t ht eq
  rcases a with ⟨s,hs,a⟩ | a <;> rcases b with ⟨t,ht,b⟩ | b
  · have common : vis r (meet s.center t.center) := fun x hx => ⟨a.1.1 x hx,b.1.1 x hx⟩
    rcases sep.pair s hs t ht with le|le
    · exact a.2.2 fun x hx => le x (common x hx)
    · exact b.2.2 fun x hx => le x (common x hx)
  · exact cross b a (sep.right s hs)
  · exact cross a b (sep.left t ht)
  · exact sep.both.elim (blocks a b.1) (blocks b a.1)

/-- 剩余律表只须覆盖未占用、且不可能归入先前各组的位置。 -/
theorem lower (ex : Exact rs old visible hidden) (prev labels : Val A)
    (assign : ∀ p ∈ tests, p.pays rs (pick p))
    (unique : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q)
    (blocks : List (Block A)) (nd : blocks.Nodup)
    (data : ∀ g ∈ blocks, Later prev labels g ∧
      (∃ v, g.left.col v ∧ sub v g.right.ref) ∧
      ∃ pivot, Data tests old visible pivot g.left ∧ Data tests old visible pivot g.right)
    (apart : ∀ g ∈ blocks, ∀ f ∈ blocks, g ≠ f → Apart old g f)
    (remaining : List (Clause A B))
    (keep : ∀ r ∈ rs, ¬occupied tests pick r → ¬Prior rs prev labels r → r ∈ remaining) :
    blocks.length ≤ remaining.length := by
  apply count nd (Charge rs old)
  · intro g m
    obtain ⟨later,control,_,x,y⟩ := data g m
    obtain ⟨r,hr,free,use⟩ := additional ex (x.valid assign unique) (y.valid assign unique) control
    exact ⟨r,keep r hr free (after later use),use⟩
  · exact fun g hg f hf r a b => Classical.byContradiction fun ne =>
      separate (apart g hg f hf ne) a b

end Mixed
end MedicalHarness.Unified.Irredundance.Factor

namespace MedicalHarness.Unified.Irredundance.Factor

open Global Global.Joint
variable {A B : Type}

/-! 七格只须四次补列试验。行甲乙丙，列 X、Y、Z。甲要求三列，乙要求 X、Y，
丙要求 X、Z。固定项省写，取乙 YZ、丙 Z 两点各缺 X，甲 XZ、乙 XZ 两点各缺 Y。
无行且只给 YZ 时仍可缺 X，丙行给 XZ 时仍可缺 Y。 -/
structure Seven (A : Type) where
  pool : Val A
  x : A
  y : A
  bx : Val A
  cx : Val A
  ay : Val A
  byRow : Val A

namespace Seven

def TestAt (old visible : Val A → Prop) (pool v : Val A) (x : A) :=
  sub v pool ∧ visible v ∧ ¬old v ∧ old (put v x)

/-- 只涉及原表，不对候选隐律的安排作任何假定。 -/
structure Valid (g : Seven A) (old visible : Val A → Prop) (prev : Val A) : Prop where
  xMem : g.pool g.x
  yMem : g.pool g.y
  bx : TestAt old visible g.pool g.bx g.x
  cx : TestAt old visible g.pool g.cx g.x
  ay : TestAt old visible g.pool g.ay g.y
  byRow : TestAt old visible g.pool g.byRow g.y
  noX : ∃ v, old v ∧ ¬v g.x ∧ sub prev v ∧ sub (meet g.bx g.cx) v
  noY : ∃ v, old v ∧ ¬v g.y ∧ sub g.cx v ∧ sub (meet g.ay g.byRow) v

def canGive (p : Probe A) (a : A) (v : Val A) :=
  (∀ h, p.insert = some h → h = a) ∧ sub p.remove v

def canEnter (p : Probe A) (v : Val A) := ∃ a, p.remove a ∧ v a

/-- 对照已选试验点的补项、撤项和七格的可见取值。X 两点只能借同一出口。
Y 的乙行还能借乙的撤项点，但后者若已给隐项就不能再给 Y。 -/
structure Slots (g : Seven A) (tests : List (Probe A))
    (outX outY rowB : Probe A) : Prop where
  bx : ∀ p ∈ tests, canGive p g.x g.bx → p = outX
  cx : ∀ p ∈ tests, canGive p g.x g.cx → p = outX
  ay : ∀ p ∈ tests, canGive p g.y g.ay → p = outY
  byRow : ∀ p ∈ tests, canGive p g.y g.byRow → p = outY ∨ p = rowB
  enterB : ∀ p ∈ tests, canEnter p g.bx ∨ canEnter p g.byRow → p = rowB

/-- 额外律按后件计。读过可见项的隐律只须局限于本区，纯隐律还须给出前区未得的隐项。 -/
def Extra (g : Seven A) (rs : List (Clause A B)) (prev : Val A) (r : Clause A B) :=
  vis r g.pool ∧
    ((r.gives = some (.inl g.x) ∨ r.gives = some (.inl g.y)) ∨
     ∃ z, r.gives = some (.inr z) ∧ H rs g.pool z ∧
       ((∃ a, Sum.inl a ∈ r.needs) ∨ ¬H rs prev z))

variable {old visible : Val A → Prop} {hidden : Val B → Prop}
    {rs : List (Clause A B)} {prev : Val A} {g : Seven A}
    {tests : List (Probe A)} {outX outY rowB : Probe A}
    {pick : Probe A → Clause A B}

/-- 如果一条出口律在一份旧模型的可见端已经齐备而后件未取，
至少有一个隐前件不能从这份模型的子集推出。 -/
private theorem need (e : Exact rs old visible hidden)
    {r : Clause A B} {a : A} {v : Val A}
    (hr : r ∈ rs) (head : r.gives = some (.inl a))
    (good : old v) (absent : ¬v a) (front : vis r v) :
    ∃ z, Sum.inr z ∈ r.needs ∧ ¬H rs v z := by
  have bad : ¬hid r (H rs v) := by
    intro h
    obtain ⟨w,hw,on⟩ := e.model good r hr (body.mpr ⟨front,h⟩)
    rw [Option.some.inj (hw.symm.trans head)] at on
    exact absent on
  simpa only [hid,Classical.not_forall,exists_prop] using bad

private theorem owner (use : ∀ p ∈ tests, p.uses (pick p))
    (taken : ∀ r ∈ rs, g.Extra rs prev r → ∃ p ∈ tests, pick p = r)
    {r : Clause A B} {z : B} {w : Val A} (part : sub w g.pool)
    (hr : r ∈ rs) (hz : r.gives = some (.inr z))
    (front : vis r w) (back : hid r (H rs w))
    (extra : (∃ a, Sum.inl a ∈ r.needs) ∨ ¬H rs prev z) :
    ∃ p ∈ tests, canEnter p w ∧ pick p = r := by
  have run : H rs w z := .step r z hr hz front back
  obtain ⟨p,hp,eq⟩ := taken r hr ⟨fun x m => part x (front x m),
    .inr ⟨z,hz,h_mono rs part z run,extra⟩⟩
  have touched := (use p hp).2
  rw [eq,hz] at touched
  obtain ⟨x,hx,m⟩ := touched
  exact ⟨p,hp,⟨x,hx,front x m⟩,eq⟩

private theorem outlet (e : Exact rs old visible hidden)
    (use : ∀ p ∈ tests, p.uses (pick p))
    (taken : ∀ r ∈ rs, g.Extra rs prev r → ∃ p ∈ tests, pick p = r)
    {a : A} {w : Val A} (col : a = g.x ∨ a = g.y)
    (ok : TestAt old visible g.pool w a) :
    ∃ p ∈ tests, canGive p a w ∧ pick p ∈ rs ∧
      (pick p).gives = some (.inl a) ∧ vis (pick p) w ∧ hid (pick p) (H rs w) := by
  obtain ⟨r,hr,h,visR,hidR⟩ := e.fire ok.2.2.1 ok.2.1 ok.2.2.2
  have rel : g.Extra rs prev r := by
    refine ⟨fun x m => ok.1 x (visR x m),.inl ?_⟩
    rcases col with rfl|rfl
    · exact .inl h
    · exact .inr h
  obtain ⟨p,hp,eq⟩ := taken r hr rel
  have touched := (use p hp).2
  rw [eq,h] at touched
  obtain ⟨_,ins,rem⟩ := touched
  refine ⟨p,hp,⟨ins,fun x hx => visR x (rem x hx)⟩,?_⟩
  rw [eq]
  exact ⟨hr,h,visR,hidR⟩

/-- 取 X 出口在前区未得到的隐前件 z。若无额外律，乙行唯一可用的入口
必须给 z，丙行也能得到 z。此时乙行在 Y 出口所需的隐项均可在丙行取得，
与丙行可以缺 Y 的原模型相抵。 -/
theorem extra (e : Exact rs old visible hidden) (d : g.Valid old visible prev)
    (s : g.Slots tests outX outY rowB)
    (use : ∀ p ∈ tests, p.uses (pick p)) :
    ∃ r ∈ rs, (∀ p ∈ tests, pick p ≠ r) ∧ g.Extra rs prev r := by
  apply Classical.byContradiction
  intro none
  have taken : ∀ r ∈ rs, g.Extra rs prev r → ∃ p ∈ tests, pick p = r := by
    intro r hr cost
    exact Classical.byContradiction fun h => none ⟨r,hr,fun p m e => h ⟨p,m,e⟩,cost⟩
  obtain ⟨p,mp,bx,rx,hx,frontB,backB⟩ := outlet e use taken (.inl rfl) d.bx
  obtain ⟨q,mq,cx,_,_,frontC,backC⟩ := outlet e use taken (.inl rfl) d.cx
  rw [s.bx p mp bx] at rx hx frontB backB
  rw [s.cx q mq cx] at frontC backC
  obtain ⟨u,goodU,absX,prevU,faceU⟩ := d.noX
  obtain ⟨z,mz,lost⟩ := need e rx hx goodU absX
    (fun a ha => faceU a ⟨frontB a ha,frontC a ha⟩)
  have fresh : ¬H rs prev z := fun on => lost (h_mono rs prevU z on)
  have holdB : (pick rowB).gives = some (.inr z) := by
    cases backB z mz with
    | step r _ m h f k =>
      obtain ⟨t,mt,entry,eq⟩ := owner use taken d.bx.1 m h f k (.inr fresh)
      rw [← s.enterB t mt (.inl entry),eq,h]
  obtain ⟨v,goodV,absY,cxV,faceV⟩ := d.noY
  have zV : H rs v z := h_mono rs cxV z (backC z mz)
  have share : sub (H rs g.byRow) (H rs v) := by
    intro b on
    induction on with
    | step r b m h f k ih =>
      by_cases read : ∃ a, Sum.inl a ∈ r.needs
      · obtain ⟨t,mt,entry,eq⟩ := owner use taken d.byRow.1 m h f k (.inl read)
        rw [s.enterB t mt (.inr entry)] at eq
        rw [← eq] at h
        have tag : b = z := Sum.inr.inj (Option.some.inj (h.symm.trans holdB))
        exact tag.symm ▸ zV
      · exact h_closed r m b h (fun a ha => (read ⟨a,ha⟩).elim) ih
  obtain ⟨l,ml,ay,ry,hy,frontA,_⟩ := outlet e use taken (.inr rfl) d.ay
  obtain ⟨b,mb,byClaim,_,byHead,byFront,byBack⟩ := outlet e use taken (.inr rfl) d.byRow
  rw [s.ay l ml ay] at ry hy frontA
  rcases s.byRow b mb byClaim with eq|eq
  · rw [eq] at byFront byBack
    obtain ⟨j,mj,hj⟩ := need e ry hy goodV absY
      (fun a ha => faceV a ⟨frontA a ha,byFront a ha⟩)
    exact hj (share j (byBack j mj))
  · rw [eq,holdB] at byHead
    cases byHead

/-- 两区的可见前件不交。纯隐律若在前区已计，其后件也已在前区，后区不能再计。 -/
theorem apart {f : Seven A} {r : Clause A B}
    (d : g.Valid old visible prev) (j : f.Valid old visible g.pool)
    (dis : ∀ a, g.pool a → ¬f.pool a)
    (left : g.Extra rs prev r) (right : f.Extra rs g.pool r) : False := by
  have pure : ¬∃ a, Sum.inl a ∈ r.needs :=
    fun ⟨a,h⟩ => dis a (left.1 a h) (right.1 a h)
  cases head : r.gives with
  | none =>
    have test := left.2
    simp [head] at test
  | some x =>
    cases x with
    | inl x =>
      have side {w : Seven A} {u : Val A} (ok : w.Valid old visible u)
          (a : w.Extra rs u r) : w.pool x := by
        have tag := a.2
        simp [head] at tag
        rcases tag with q|q
        · exact q.symm ▸ ok.xMem
        · exact q.symm ▸ ok.yMem
      exact dis x (side d left) (side j right)
    | inr z =>
      have a := left.2
      have b := right.2
      simp [head,pure] at a b
      exact b.2 a.1

end Seven
end MedicalHarness.Unified.Irredundance.Factor

namespace MedicalHarness.Unified.Irredundance.Factor
open Global Global.Joint Mixed
variable {A B I : Type}

/-! 核完一批就保留该批涉及的可见条件与后件。此后只计超出前批的隐项，
    已计过的律不会再次贡献。 -/
structure Stage (A : Type) where
  pool : Val A
  labels : Val A

def Stage.covers (s : Stage A) (rs : List (Clause A B)) := Prior rs s.pool s.labels

variable {rs : List (Clause A B)} {tests : List (Probe A)} {pick : Probe A → Clause A B}
  {old visible : Val A → Prop} {hidden : Val B → Prop} {prev next : Stage A}

/-- 每列给出可补的各点及参照模型。入口限制只查各中心实际含哪些撤项。 -/
structure Columns (tests : List (Probe A)) (old visible : Val A → Prop)
    (prev next : Stage A) (side : I → Side A) (pivot : Probe A) : Prop where
  well : ∀ i, Mixed.Data tests old visible pivot (side i)
  only : ∀ i, ∀ p ∈ tests, ∀ a, p.remove a → (side i).center a → p = pivot
  different : Function.Injective (fun i => (side i).head)
  before : ∀ i, sub prev.pool (side i).ref ∧ ¬prev.labels (side i).head
  after : ∀ i, sub (side i).center next.pool ∧ next.labels (side i).head
  enlarge : sub prev.pool next.pool ∧ sub prev.labels next.labels

def cannotInclude (old : Val A → Prop) (s t : Side A) :=
  ∃ v w, old v ∧ sub s.ref v ∧ t.col w ∧ sub w v ∧ ¬v s.head

namespace Columns
variable {side : I → Side A} {pivot : Probe A}

/-- 本列若无新出口，唯一已占出口在各点都必须成立。剔除已能从前批
    推出的隐项后，其余隐前件都在以下集合中。 -/
def rest (rs : List (Clause A B)) (prev : Stage A) (s : Side A) (b : B) :=
  ¬H rs prev.pool b ∧ ∀ v, s.col v → H rs v b

def more (rs : List (Clause A B)) (paid : Clause A B → Prop) (s : Side A) :=
  ∃ r ∈ rs, ¬paid r ∧ r.gives = some (.inl s.head)

private theorem difference (e : Exact rs old visible hidden)
    (d : Columns tests old visible prev next side pivot)
    (a : ∀ p ∈ tests, p.pays rs (pick p))
    (u : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q) (i : I)
    (no : ¬more rs (occupied tests pick) (side i))
    {v : Val A} (model : old v) (ext : sub (side i).ref v) (missing : ¬v (side i).head) :
    ∃ b, rest rs prev (side i) b ∧ ¬H rs v b := by
  obtain ⟨r,on,force⟩ := outlet e ((d.well i).valid a u)
    (fun r m h => Classical.byContradiction fun n => no ⟨r,m,n,h⟩)
  apply Classical.byContradiction
  intro absent
  apply missing (force v model ext ?_)
  intro b hb
  apply Classical.byContradiction
  intro lost
  have notOld : ¬H rs prev.pool b :=
    fun h => lost (h_mono rs ext b (h_mono rs (d.before i).1 b h))
  exact absent ⟨b,⟨notOld,fun w k => on w k b hb⟩,lost⟩

private theorem alternatives (e : Exact rs old visible hidden)
    (d : Columns tests old visible prev next side pivot)
    (a : ∀ p ∈ tests, p.pays rs (pick p))
    (u : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q) :
    let pay := fun i => more rs (occupied tests pick) (side i)
    let row := fun i => rest rs prev (side i)
    (∀ i, ¬pay i → ∃ b, row i b) ∧
      ∀ i j, cannotInclude old (side i) (side j) → ¬pay i → ¬pay j → ¬sub (row i) (row j) := by
  intro pay row
  constructor
  · intro i n
    have w := (d.well i).missing
    obtain ⟨b,on,_⟩ := difference e d a u i n w.1 (fun _ => id) w.2
    exact ⟨b,on⟩
  · rintro i j ⟨v,w,h,k,l,m,f⟩ n _ incl
    obtain ⟨b,on,off⟩ := difference e d a u i n h k f
    exact off (h_mono rs m b ((incl b on).2 w l))

def name (side : I → Side A) : I ⊕ B → A ⊕ B
  | .inl i => .inl (side i).head
  | .inr b => .inr b

/-- 每个选中的不同读数都要有一条产生律。隐入口只有共同位置可能已计，
    所以把这个位置单独放在本组剩余表的表头即可。 -/
private theorem charge (d : Columns tests old visible prev next side pivot)
    (a : ∀ p ∈ tests, p.pays rs (pick p))
    (slots : List (I ⊕ B)) (nd : slots.Nodup)
    (hit : ∀ z ∈ slots, ∃ i, columnSlot (fun j => more rs (occupied tests pick) (side j))
      (fun j => rest rs prev (side j)) i z)
    (remain : List (Clause A B))
    (keep : ∀ r ∈ rs, ¬occupied tests pick r → ¬prev.covers rs r → next.covers rs r → r ∈ remain) :
    slots.length ≤ remain.length + 1 := by
  change slots.length ≤ (pick pivot :: remain).length
  apply count nd (fun z r => r.gives = some (name side z))
  · intro z m
    obtain ⟨i,k⟩ := hit z m
    cases z with
    | inl j =>
      obtain ⟨⟨r,hr,free,out⟩,rfl⟩ := k
      have fresh : ¬prev.covers rs r := by
        rintro (⟨x,h,hx⟩|⟨b,h,_⟩)
        · exact (d.before _).2 (Sum.inl.inj (Option.some.inj (h.symm.trans out)) ▸ hx)
        · simp [out] at h
      exact ⟨r,List.mem_cons_of_mem _ (keep r hr free fresh
        (.inl ⟨_,out,(d.after _).2⟩)),out⟩
    | inr b =>
      obtain ⟨_,notOld,all⟩ := k
      cases all _ (d.well i).start with
      | step r _ hr out front back =>
        refine ⟨r,?_,out⟩
        by_cases owner : occupied tests pick r
        · obtain ⟨p,hp,rfl⟩ := owner
          have shape := (a p hp).1.2
          rw [out] at shape
          obtain ⟨x,hx,kx⟩ := shape
          exact List.mem_cons.mpr (.inl (congrArg pick (d.only i p hp x hx (front x kx))))
        apply List.mem_cons_of_mem
        apply keep r hr owner
        · rintro (⟨x,h,_⟩|⟨y,h,_,on⟩)
          · simp [out] at h
          · exact notOld (Sum.inr.inj (Option.some.inj (h.symm.trans out)) ▸ on)
        · have active := h_closed r hr b out front back
          exact .inr ⟨b,out,fun x h => (d.after i).1 x (front x h),
            h_mono rs (d.after i).1 b active⟩
  · intro i _ j _ r hi hj
    have same := Option.some.inj (hi.symm.trans hj)
    cases i <;> cases j <;> simp [name] at same ⊢
    · exact d.different same
    · exact same

/-- 两列的一条分离见证，或三列按循环方向的三条见证，便足以计费。
    若某列另付显律，则只用其余未另付费列之间仍有关的比较。 -/
theorem two {s : Fin 2 → Side A} (e : Exact rs old visible hidden)
    (d : Columns tests old visible prev next s pivot)
    (a : ∀ p ∈ tests, p.pays rs (pick p))
    (u : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q)
    (cut : cannotInclude old (s 0) (s 1))
    (remain : List (Clause A B))
    (keep : ∀ r ∈ rs, ¬occupied tests pick r → ¬prev.covers rs r → next.covers rs r → r ∈ remain) :
    1 ≤ remain.length := by
  obtain ⟨live,apart⟩ := alternatives e d a u
  obtain ⟨x,y,p,q,n⟩ := two_columns _ _ live (apart _ _ cut)
  have h := charge d a [x,y] (by simp [n]) (by
    intro z m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨0,p⟩
    · exact ⟨1,q⟩) remain keep
  simp only [List.length_cons,List.length_nil] at h
  omega

theorem three {s : Fin 3 → Side A} (e : Exact rs old visible hidden)
    (d : Columns tests old visible prev next s pivot)
    (a : ∀ p ∈ tests, p.pays rs (pick p))
    (u : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q)
    (cut : cannotInclude old (s 0) (s 2) ∧ cannotInclude old (s 1) (s 0) ∧
      cannotInclude old (s 2) (s 1))
    (remain : List (Clause A B))
    (keep : ∀ r ∈ rs, ¬occupied tests pick r → ¬prev.covers rs r → next.covers rs r → r ∈ remain) :
    2 ≤ remain.length := by
  obtain ⟨live,apart⟩ := alternatives e d a u
  obtain ⟨x,y,z,p,q,r,l,m,n⟩ := three_columns _ _ live
    (apart _ _ cut.1) (apart _ _ cut.2.1) (apart _ _ cut.2.2)
  have h := charge d a [x,y,z] (by simp [l,m,n]) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,p⟩
    · exact ⟨1,q⟩
    · exact ⟨2,r⟩) remain keep
  simp only [List.length_cons,List.length_nil] at h
  omega

end Columns
end MedicalHarness.Unified.Irredundance.Factor

namespace MedicalHarness.Unified.Irredundance.Factor
open Global Global.Joint

/-- 折叠前按每个入口配每个出口。前件的次序与重数由 normalized 处理。 -/
def expanded {A : Type} (rest : List (Law A)) (bs : List (List A)) (rs : List (Law A)) :=
  rest ++ bs.flatMap fun b => rs.map fun r => ⟨b ++ r.needs,r.gives⟩

/-- 两次折叠共用原来的一份赋值。第二次的出口可以产生第一次的标记。
    回到原词表时，额外的律须各自含有同项肯定与明否，例如温毒与明否温毒。
    假设只核对两次展开的行与可见背景，不预设模型已经能扩充。 -/
theorem folded_pair (old extra rest : List (Law Int)) (bs : List (List Int))
    (rs : List (Law Int)) (next : List (Law (Int ⊕ Unit))) (cs : List (List (Int ⊕ Unit)))
    (ts : List (Law (Int ⊕ Unit)))
    (blocked : ∀ r ∈ extra, ∃ a, a ∈ r.needs ∧ -a ∈ r.needs)
    (first : ∀ h (P : Int → Prop),
      (∃ r ∈ old ++ extra, r.gives = h ∧ ∀ x, x ∈ r.needs ↔ P x) ↔
      (∃ r ∈ expanded rest bs rs, r.gives = h ∧ ∀ x, x ∈ r.needs ↔ P x))
    (second : ∀ h (P : Int ⊕ Unit → Prop),
      (∃ r ∈ fold rest bs rs, r.gives = h ∧ ∀ x, x ∈ r.needs ↔ P x) ↔
      (∃ r ∈ expanded next cs ts, r.gives = h ∧ ∀ x, x ∈ r.needs ↔ P x)) :
    (fold rest bs rs).length = rest.length + bs.length + rs.length ∧
    (fold next cs ts).length = next.length + cs.length + ts.length ∧
    ExactProjection (table Replay.consistent old)
      (table (Replay.consistent ∘ view ∘ view) (fold next cs ts)) (view ∘ view) := by
  have start : ExactProjection (table Replay.consistent old)
      (fun v => Replay.consistent v ∧ (∀ r ∈ rest, obey v r) ∧
        ∀ b ∈ bs, ∀ r ∈ rs, obey v ⟨b ++ r.needs,r.gives⟩) id := by
    intro v
    simp only [table,id_eq,exists_eq_right]
    refine and_congr_right fun legal => ?_
    have safe : ∀ r ∈ extra, obey v r := by
      intro r hr on
      obtain ⟨a,x,y⟩ := blocked r hr
      exact (legal a (on _ x) (on _ y)).elim
    have e := normalized v (old ++ extra) (expanded rest bs rs) first
    refine (and_iff_left safe).symm.trans ?_
    simpa only [expanded,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map] using e
  obtain ⟨len,one⟩ := layer Replay.consistent rest bs rs start
  refine ⟨len,layer (Replay.consistent ∘ view) next cs ts ?_⟩
  intro v
  rw [one v]
  apply exists_congr
  intro w
  have e := normalized w (fold rest bs rs) (expanded next cs ts) second
  simp only [expanded,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map] at e
  simp only [Function.comp_apply,id_eq,e]

end MedicalHarness.Unified.Irredundance.Factor

namespace MedicalHarness.Unified.Irredundance.Factor
open Global Global.Joint Mixed
variable {A B T : Type}

/-! 以下只按律表位置计费。先留出已占用位置，再按已纳入的行和后件
    划分余表。即使两处旧试验用了同一可见原子，也不会重复计费。 -/
private noncomputable def pickAll (xs : List T) (p : T → Prop) : List T := by
  classical
  exact xs.filter fun a => decide (p a)

private theorem picked {xs : List T} {p : T → Prop} {x : T} :
    x ∈ pickAll xs p ↔ x ∈ xs ∧ p x := by
  classical
  simp [pickAll]

private theorem budget (xs : List T) (p : T → Prop) :
    (pickAll xs p).length + (pickAll xs (fun x => ¬p x)).length = xs.length := by
  induction xs with
  | nil => simp [pickAll]
  | cons a l ih =>
    unfold pickAll at *
    by_cases h : p a <;> simp [h] at ih ⊢ <;> omega

private theorem increment {rs : List (Clause A B)} {prev next : Stage A}
    (p : Clause A B → Prop) (grow : sub prev.pool next.pool ∧ sub prev.labels next.labels)
    {n : Nat}
    (step : ∀ rem : List (Clause A B),
      (∀ r ∈ rs, ¬p r → ¬prev.covers rs r → next.covers rs r → r ∈ rem) → n ≤ rem.length) :
    let free := pickAll rs (fun r => ¬p r)
    (pickAll free (prev.covers rs)).length + n ≤ (pickAll free (next.covers rs)).length := by
  intro free
  let current := pickAll free (next.covers rs)
  have mono {r} (h : prev.covers rs r) : next.covers rs r := by
    rcases h with ⟨x,e,k⟩|⟨y,e,v,k⟩
    · exact .inl ⟨x,e,grow.2 x k⟩
    · exact .inr ⟨y,e,fun x m => grow.1 x (v x m),h_mono rs grow.1 y k⟩
  have eq : pickAll current (prev.covers rs) = pickAll free (prev.covers rs) := by
    classical
    unfold current pickAll
    rw [List.filter_filter]
    apply congrArg (fun f => List.filter f free)
    funext r
    by_cases h : prev.covers rs r
    · simp [h,mono h]
    · simp [h]
  rw [←eq]
  change _ ≤ current.length
  rw [← budget current (prev.covers rs)]
  apply Nat.add_le_add_left
  exact step _ fun _ m unused out inn =>
    picked.mpr ⟨picked.mpr ⟨picked.mpr ⟨m,unused⟩,inn⟩,out⟩

private theorem sevenBefore {rs : List (Clause A B)} {g : Seven A} {prev : Val A}
    {s : Stage A} (inPool : sub g.pool s.pool) (labels : s.labels g.x ∧ s.labels g.y)
    {r : Clause A B} (hit : g.Extra rs prev r) : s.covers rs r := by
  obtain ⟨v,h⟩ := hit
  rcases h with (q|q)|⟨z,e,on,_⟩
  · exact .inl ⟨_,q,labels.1⟩
  · exact .inl ⟨_,q,labels.2⟩
  · exact .inr ⟨z,e,fun x m => inPool x (v x m),h_mono rs inPool z on⟩

/-- 所有输入证据只谈旧模型、给定的可见点与集合包含。第一批取两组三行三列；
    继之两列、三列各一组；最后取任意多个有补充入口的双列组。
    最后一批为九组时，这一界比试验点数多十四。 -/
theorem multilevel {old visible : Val A → Prop} {hidden : Val B → Prop}
    {rs : List (Clause A B)} (e : Exact rs old visible hidden)
    (tests : List (Probe A)) (nd : tests.Nodup)
    (good : ∀ p ∈ tests, p.good old visible)
    (unique : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q)
    (f g : Seven A) (a b c : Stage A)
    (first : f.Valid old visible (fun _ => False) ∧ g.Valid old visible f.pool)
    (slots : (∃ x y t, f.Slots tests x y t) ∧ (∃ x y t, g.Slots tests x y t))
    (disjoint : ∀ x, f.pool x → ¬g.pool x)
    (beginning : sub f.pool a.pool ∧ sub g.pool a.pool ∧
      (a.labels f.x ∧ a.labels f.y) ∧ (a.labels g.x ∧ a.labels g.y))
    (two : Fin 2 → Side A) (three : Fin 3 → Side A)
    (panels : (∃ p, Columns tests old visible a b two p) ∧
      (∃ q, Columns tests old visible b c three q))
    (diff : cannotInclude old (two 0) (two 1))
    (cycle : cannotInclude old (three 0) (three 2) ∧ cannotInclude old (three 1) (three 0) ∧
      cannotInclude old (three 2) (three 1))
    (groups : List (Block A)) (uniq : groups.Nodup)
    (rows : ∀ x ∈ groups, Later c.pool c.labels x ∧
      (∃ v, x.left.col v ∧ sub v x.right.ref) ∧
      ∃ p, Mixed.Data tests old visible p x.left ∧ Mixed.Data tests old visible p x.right)
    (apart : ∀ x ∈ groups, ∀ y ∈ groups, x ≠ y → Apart old x y) :
    tests.length + 5 + groups.length ≤ rs.length := by
  obtain ⟨pick,h⟩ := e.assign good
  let used := occupied tests pick
  let free := pickAll rs (fun r => ¬used r)
  have use (p) (m : p ∈ tests) := (h p m).2
  have regular (p) (m : p ∈ tests) := (use p m).1
  have base : tests.length ≤ (pickAll rs used).length := by
    apply count nd (fun p r => pick p = r)
    · exact fun p m => ⟨pick p,picked.mpr ⟨(h p m).1,p,m,rfl⟩,rfl⟩
    · rintro p hp q hq r pr qr
      exact unique p hp q hq (shared (regular p hp) ((pr.trans qr.symm).symm ▸ regular q hq))
  obtain ⟨⟨_,_,_,sf⟩,⟨_,_,_,sg⟩⟩ := slots
  obtain ⟨r,m,n,fr⟩ := Seven.extra e first.1 sf regular
  obtain ⟨s,k,j,gs⟩ := Seven.extra e first.2 sg regular
  have ne : r ≠ s := fun eq => Seven.apart first.1 first.2 disjoint fr (eq.symm ▸ gs)
  have start : 2 ≤ (pickAll free (a.covers rs)).length := by
    have present {x} (mem : x ∈ rs) (other : ∀ p ∈ tests, pick p ≠ x) (hit : a.covers rs x) :
        x ∈ pickAll free (a.covers rs) :=
      picked.mpr ⟨picked.mpr ⟨mem,fun ⟨p,mp,eq⟩ => other p mp eq⟩,hit⟩
    have l := present m n (sevenBefore beginning.1 beginning.2.2.1 fr)
    have y := present k j (sevenBefore beginning.2.1 beginning.2.2.2 gs)
    change [r,s].length ≤ _
    apply count (by simp [ne]) Eq
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      exact ⟨x,hx.elim (fun t => t.symm ▸ l) (fun t => t.symm ▸ y),rfl⟩
    · exact fun _ _ _ _ _ p q => p.trans q.symm
  obtain ⟨⟨_,p⟩,⟨_,q⟩⟩ := panels
  have step := increment (rs := rs) (prev := a) (next := b) used p.enlarge
    (Columns.two e p use unique diff)
  have last := increment (rs := rs) (prev := b) (next := c) used q.enlarge
    (Columns.three e q use unique cycle)
  have tail := Mixed.lower e c.pool c.labels use unique groups uniq rows apart
    (pickAll free (fun x => ¬c.covers rs x))
    (fun _ m n out => picked.mpr ⟨picked.mpr ⟨m,n⟩,out⟩)
  have firstSum := budget rs used
  have nextSum := budget free (c.covers rs)
  change (pickAll rs used).length + free.length = rs.length at firstSum
  dsimp only [free] at *
  omega

end MedicalHarness.Unified.Irredundance.Factor
