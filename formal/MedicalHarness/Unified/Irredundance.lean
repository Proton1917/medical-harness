import MedicalHarness.Global.Solver.Options

/-! 有据联合完整表的大小下界。原子可以携带肯否号，缺项与明否分开。
    计数的单位是一个有向单后件或一个拒绝条件。外加背景另计。 -/
namespace MedicalHarness.Unified.Irredundance
open Global Global.Joint

variable {A I X Y : Type}

abbrev Val (A : Type) := A → Prop
def sub (a b : Val A) := ∀ x, a x → b x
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

/-- 容许新写任意前件和后件，甚至拒绝律。这里没有固定原律形状。 -/
theorem flat_bound (c : s.Certified) (tests : List I) (nd : tests.Nodup) (rs : List (Law A))
    (exactly : ∀ v, s.model v ↔ s.prop v ∧ ∀ r ∈ rs, obey v r) :
    tests.length ≤ rs.length := by
  apply count nd (fun i r => r ∈ rs ∧ ¬obey (s.point i) r)
  · intro i _
    apply Classical.byContradiction
    intro none
    have m := (exactly _).mpr ⟨c.legal i,fun r hr => Classical.byContradiction
      fun no => none ⟨r,hr,hr,no⟩⟩
    exact c.fail i (m.2 i)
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
  apply Classical.byContradiction
  exact fun missing => n fun b hb h hh => Classical.byContradiction fun e => missing ⟨b,hb,h,hh,e⟩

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

private theorem split_length (xs : List I) (p : I → Bool) :
    (xs.filter p).length + (xs.filter (fun i => !p i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : p i <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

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
    rw [← split_length paid pred,List.map_cons,List.sum_cons]
    exact Nat.add_le_add head tail

/-- 任意重写可混合直写、单层共用和拒绝。不同共用组允许相互重叠。 -/
theorem layered_bound (c : s.Certified) {paid : List I} (nd : paid.Nodup) (d : s.dual paid)
    (ps : List (Part A)) (exactly : ∀ v, s.model v ↔ s.prop v ∧ ∀ p ∈ ps, p.holds v) :
    paid.length ≤ (ps.map Part.cost).sum := by
  classical
  have sound : ∀ p ∈ ps, ∀ v, s.model v → p.holds v :=
    fun p hp v hv => ((exactly v).mp hv).2 p hp
  have hitAll : ∀ i ∈ paid, ∃ p ∈ ps, ¬p.holds (s.point i) := by
    intro i _
    apply Classical.byContradiction
    intro n
    exact c.fail i (((exactly _).mpr ⟨c.legal i,fun p hp =>
      Classical.byContradiction fun a => n ⟨p,hp,a⟩⟩).2 i)
  refine cover_bound nd ps (fun p i => ¬p.holds (s.point i)) Part.cost ?_ hitAll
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

/-- 只保留可补性时，只需阻断已覆盖全域的原边界。比对时禁止重取输入域。 -/
theorem projection_iff {D P Q K : Val A → Prop}
    (legal : ∀ s, K s → D s)
    (complete : ∀ s, D s → (¬P s ↔ ∃ k, K k ∧ sub k s))
    (weaker : ∀ s, P s → Q s)
    (down : ∀ k s, sub k s → Q s → Q k) :
    (∀ s, D s → (P s ↔ Q s)) ↔ ∀ k, K k → ¬Q k := by
  constructor
  · intro h k hk q
    exact (complete k (legal k hk)).mpr ⟨k,hk,fun _ => id⟩
      ((h k (legal k hk)).mpr q)
  · intro reject s ds
    refine ⟨weaker s,fun q => ?_⟩
    apply Classical.byContradiction
    intro n
    obtain ⟨k,hk,le⟩ := (complete s ds).mp n
    exact reject k hk (down k s le q)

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
      intro x
      apply Classical.byContradiction
      intro n
      exact missing ⟨x,fun i h => Classical.byContradiction fun no => n ⟨i,h,no⟩⟩
    let f x := Classical.choose (gap x)
    have pick (x) : offer x (f x) ∧ ¬on (f x) := Classical.choose_spec (gap x)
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

def increasing (P : Val A → Prop) := ∀ u v, sub u v → P u → P v

/-- 明否也可作独立原子。向上保持的问题包括任意肯否原子的正向合取与析取。
    任一省表模型都含一个原模型，恰好等于保住全部此类必然后果。 -/
theorem positive_iff {old new : Val A → Prop} (loose : ∀ v, old v → new v) :
    (∀ P, increasing P → ((∀ u, old u → P u) ↔ (∀ u, new u → P u))) ↔
    ∀ v, new v → ∃ u, old u ∧ sub u v := by
  constructor
  · intro all
    let P := fun v => ∃ u, old u ∧ sub u v
    have up : increasing P := by
      rintro v w s ⟨u,h,k⟩
      exact ⟨u,h,fun x hx => s x (k x hx)⟩
    exact (all P up).mp fun u h => ⟨u,h,fun _ => id⟩
  · intro fit P up
    constructor
    · intro orig v nv
      obtain ⟨u,h,s⟩ := fit v nv
      exact up u v s (orig u h)
    exact fun next v h => next v (loose v h)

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

end Cases
end MedicalHarness.Unified.Irredundance
