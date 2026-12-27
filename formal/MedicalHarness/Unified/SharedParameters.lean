import MedicalHarness.Global.Interpretation.Instantiation
import MedicalHarness.Global.Solver.Options
import MedicalHarness.Unified.Core

/-! 共存列的共享参数与真析取的联合投影。
    固定有向律、每列输入和显式正反证据，允许未给定的局部事实有不同补全。 -/
namespace MedicalHarness.Unified.SharedParameters
open Global Global.Joint Global.Solver.Options
open Global.Interpretation (Boundary shared_extension shared_signed)

section Columns
variable {I : Type} {R : Law Int → Prop} {G : I → Int → Prop}
  {S V : Int → Prop} {O : Choice → Prop} {u : Int → Prop} {q : I → Int → Prop}

/-- S 为两向共享位，V 为各列读回的正面触发项、成员。
    排除条件可以是成员的反面，也可以是独立禁令。 -/
structure Shape (R : Law Int → Prop) (G : I → Int → Prop)
    (S V : Int → Prop) (O : Choice → Prop) : Prop where
  both : ∀ a, S a → S (-a)
  pure : ∀ r, R r → (∃ a ∈ r.needs, S a) →
    contains S r.needs ∧ ∀ b, r.gives = some b → S b
  positive : ∀ a, V a → 0 < a
  separate : ∀ a, V a → ¬S a
  trigger : ∀ o, O o → V o.trigger
  pair : ∀ o, O o → ∀ p ∈ o.members, V p.1 ∧ ¬V p.2 ∧ ¬S p.2
  exclusive : ∀ o, O o → ∀ p ∈ o.members,
    p.2 = -p.1 ∨ ∃ r, R r ∧ r.gives = none ∧ ∀ a ∈ r.needs, a = p.1 ∨ a = p.2
  guard : ∀ r, R r → (∃ a ∈ r.needs, V a) →
    ∃ o, O o ∧ ((o.trigger ∈ r.needs ∧ ∀ p ∈ o.members, p.2 ∈ r.needs) ∨
      ∃ p ∈ o.members, p.1 ∈ r.needs ∧ p.2 ∈ r.needs)
  clean : ∀ i a, V a → ¬Derived R (G i) (-a)

private def column (R : Law Int → Prop) (G : I → Int → Prop)
    (S V : Int → Prop) (O : Choice → Prop) (q : I → Int → Prop)
    (i : I) (u m : Int → Prop) :=
  fits R (G i) m ∧ Replay.consistent m ∧ (∀ o, O o → realizes m o) ∧
  (∀ a, S a → (m a ↔ u a)) ∧ (∀ a, V a → (m a ↔ q i a))

/-- 固定整组析取答案 q，取所有列能同时读回的共享向量 u。 -/
def Realized (R : Law Int → Prop) (G : I → Int → Prop)
    (S V : Int → Prop) (O : Choice → Prop) (u : Int → Prop) (q : I → Int → Prop) :=
  Core.image (fun z : (Int → Prop) × (I → Int → Prop) =>
    (∀ a, z.1 a → S a) ∧ ∀ i, column R G S V O q i z.1 (z.2 i)) Prod.fst u

/-- 消去其余局部变量。这里的 Derived 只从输入出发，不借用交付的共存见证。 -/
structure Test (R : Law Int → Prop) (G : I → Int → Prop)
    (S V : Int → Prop) (O : Choice → Prop) (u : Int → Prop) (q : I → Int → Prop) : Prop where
  supported : ∀ a, u a → S a
  coherent : Replay.consistent u
  boundary : Boundary R S u
  safe : ∀ i, Safe R (G i)
  signed : ∀ i, Replay.consistent (Derived R (G i))
  fixed : ∀ i a, S a → Derived R (G i) a → u a
  localFacts : ∀ i a, V a → Derived R (G i) a → q i a
  unblocked : ∀ i o, O o → ∀ p ∈ o.members, q i p.1 → ¬Derived R (G i) p.2
  selected : ∀ i o, O o → q i o.trigger → ∃ p ∈ o.members, q i p.1

theorem necessary (i₀ : I) (s : Shape R G S V O) (h : Realized R G S V O u q) :
    Test R G S V O u q := by
  obtain ⟨⟨u,m⟩,⟨sub,hm⟩,rfl⟩ := h
  have common := (hm i₀).2.2.2.1
  refine ⟨sub,?_,?_,fun i => (joint_iff _ _).mp ⟨_,(hm i).1⟩,?_,?_,?_,?_,?_⟩
  · intro a ha hn
    exact (hm i₀).2.1 a ((common _ (sub _ ha)).mpr ha) ((common _ (sub _ hn)).mpr hn)
  · intro r hr hit
    obtain ⟨body,head⟩ := s.pure _ hr hit
    refine ⟨body,?_⟩
    intro ok
    obtain ⟨b,e,hb⟩ := (hm i₀).1.2 _ hr fun a ha => (common _ (body a ha)).mpr (ok a ha)
    exact ⟨b,e,(common _ (head b e)).mp hb⟩
  · exact fun i a ha hn => (hm i).2.1 a (least (hm i).1 ha) (least (hm i).1 hn)
  · exact fun i a hs ha => ((hm i).2.2.2.1 _ hs).mp (least (hm i).1 ha)
  · exact fun i a hv ha => ((hm i).2.2.2.2 _ hv).mp (least (hm i).1 ha)
  · intro i o ho p hp chosen denied
    have a := ((hm i).2.2.2.2 _ (s.pair _ ho _ hp).1).mpr chosen
    have b := least (hm i).1 denied
    rcases s.exclusive _ ho _ hp with e|⟨r,hr,hn,hb⟩
    · exact (hm i).2.1 _ a (e ▸ b)
    obtain ⟨_,bad,_⟩ := (hm i).1.2 r hr fun x hx =>
      (hb x hx).elim (fun h => h.symm ▸ a) (fun h => h.symm ▸ b)
    simp [hn] at bad
  · intro i o ho ht
    have vis := (hm i).2.2.2.2
    obtain ⟨p,hp,hx,_⟩ := (hm i).2.2.1 _ ho ((vis _ (s.trigger _ ho)).mpr ht)
    exact ⟨p,hp,(vis _ (s.pair _ ho _ hp).1).mp hx⟩

/-- 同时补回所有指定的共享量与析取读数，无须为不同的成员另挑模型。 -/
theorem sufficient (s : Shape R G S V O) (h : Test R G S V O u q) :
    Realized R G S V O u q := by
  rw [Realized,Core.fibres (fun v => ∀ a, v a → S a) (column R G S V O q)]
  refine ⟨h.supported,fun i => ?_⟩
  let d := Derived R (G i)
  let b := Global.Interpretation.extend d u
  let m a := b a ∨ (V a ∧ q i a)
  obtain ⟨base,fixed⟩ := shared_extension R S u (G i) d (canonical (h.safe i))
    h.boundary (h.fixed i) h.supported
  have safe : Replay.consistent b := shared_signed S u d (h.signed i)
    h.coherent (h.fixed i) (fun a ha => s.both _ (h.supported a ha))
  have vis : ∀ a, V a → (m a ↔ q i a) := by
    intro a ha
    exact ⟨fun hx => hx.elim (fun k => k.elim (h.localFacts i a ha)
      (fun y => (s.separate a ha (h.supported a y)).elim)) And.right,
      fun k => .inr ⟨ha,k⟩⟩
  have free : ∀ o, O o → ∀ p ∈ o.members, m p.1 → ¬m p.2 := by
    intro o ho p hp ha hb
    obtain ⟨a,nv,ns⟩ := s.pair _ ho _ hp
    exact h.unblocked i _ ho _ hp ((vis _ a).mp ha)
      ((hb.resolve_right fun k => nv k.1).resolve_right fun k => ns (h.supported _ k))
  have actual : ∀ o, O o → realizes m o := by
    intro o ho ht
    obtain ⟨p,hp,a⟩ := h.selected i _ ho ((vis _ (s.trigger _ ho)).mp ht)
    have hit := (vis _ (s.pair _ ho _ hp).1).mpr a
    exact ⟨p,hp,hit,free _ ho _ hp hit⟩
  have clean : ∀ a, V a → ¬m (-a) := by
    rintro a va ((ha|ha)|⟨na,_⟩)
    · exact s.clean i a va ha
    · exact s.separate _ va (by simpa using s.both _ (h.supported _ ha))
    · have := s.positive a va
      have := s.positive (-a) na
      omega
  refine ⟨m,⟨fun a ha => .inl (base.1 _ ha),?_⟩,?_,actual,?_,vis⟩
  · intro r hr ready
    by_cases hit : ∃ a ∈ r.needs, V a
    · obtain ⟨o,ho,⟨ht,all⟩|⟨p,hp,x,y⟩⟩ := s.guard _ hr hit
      · obtain ⟨p,hp,_,no⟩ := actual o ho (ready _ ht)
        exact (no (ready _ (all _ hp))).elim
      · exact (free _ ho _ hp (ready _ x) (ready _ y)).elim
    · obtain ⟨a,e,ha⟩ := base.2 r hr fun x hx =>
        (ready x hx).resolve_right fun y => hit ⟨x,hx,y.1⟩
      exact ⟨a,e,.inl ha⟩
  · rintro a (ha|ha) hn
    · exact safe a ha (hn.resolve_right fun k => clean _ k.1 (by simpa using (Or.inl ha : m a)))
    · exact clean _ ha.1 hn
  · intro a sa
    exact ⟨fun k => (fixed _ sa).mp (k.resolve_right fun w => s.separate _ w.1 sa),
      fun k => .inl ((fixed _ sa).mpr k)⟩

theorem projection_iff (i₀ : I) (s : Shape R G S V O) :
    Realized R G S V O u q ↔ Test R G S V O u q :=
  ⟨necessary i₀ s,sufficient s⟩

/-- 只改变共享量时，可以同时保留所有列的触发项和成员，反之亦然。 -/
theorem recombine (i₀ : I) (s : Shape R G S V O) {u' : Int → Prop} {q' : I → Int → Prop}
    (left : Realized R G S V O u q) (right : Realized R G S V O u' q') :
    Realized R G S V O u q' := by
  have h := necessary i₀ s left
  have k := necessary i₀ s right
  exact sufficient s {h with localFacts := k.localFacts, unblocked := k.unblocked, selected := k.selected}

theorem restrict {T : Law Int → Prop} (sub : ∀ r, R r → T r)
    (h : Realized T G S V O u q) : Realized R G S V O u q := by
  obtain ⟨z,⟨scope,ok⟩,e⟩ := h
  exact ⟨z,⟨scope,fun i => ⟨⟨(ok i).1.1,fun r hr => (ok i).1.2 r (sub _ hr)⟩,(ok i).2⟩⟩,e⟩

/-- 上界有实例且未增加任何读数限制时，区间内所有规则组有完全相同的联合投影。
    与只查两个端点都有模型相比，还要求共享律不变，逐列核对成员、触发项及阻挡。 -/
theorem interval_iff {B T : Law Int → Prop} {u₀ : Int → Prop} {q₀ : I → Int → Prop}
    (i₀ : I) (low : Shape R G S V O) (high : Shape T G S V O)
    (lo : ∀ r, R r → B r) (hi : ∀ r, B r → T r)
    (sample : Realized T G S V O u₀ q₀)
    (common : ∀ r, T r → (∃ x ∈ r.needs, S x) → R r)
    (unchanged : ∀ i a, (S a ∨ V a ∨ ∃ o, O o ∧ ∃ p ∈ o.members, p.2 = a) →
      Derived T (G i) a → Derived R (G i) a) :
    Realized B G S V O u q ↔ Realized R G S V O u q := by
  refine ⟨restrict lo,?_⟩
  intro h
  have k := necessary i₀ low h
  have base := necessary i₀ high sample
  apply restrict hi
  apply sufficient high
  exact ⟨k.supported,k.coherent,fun r hr hit => k.boundary r (common r hr hit) hit,
    base.safe,base.signed,
    fun i a sa d => k.fixed i a sa (unchanged _ _ (.inl sa) d),
    fun i a va d => k.localFacts i a va (unchanged _ _ (.inr (.inl va)) d),
    fun i o ho p hp yes no => k.unblocked i o ho p hp yes
      (unchanged _ _ (.inr (.inr ⟨o,ho,p,hp,rfl⟩)) no), k.selected⟩

/-- 不出现于任何生效律、输入和析取的成对空位可以整体重填。
    保留每一项其他局部事实，连未列入投影的也保留。 -/
theorem silent_sites (d : Int → Prop) (flip : ∀ a, d a → d (-a))
    (outside : ∀ i a, G i a → ¬d a)
    (unused : ∀ r, R r → (∀ a ∈ r.needs, ¬d a) ∧ ∀ a, r.gives = some a → ¬d a)
    (away : ∀ o, O o → ¬d o.trigger ∧ ∀ p ∈ o.members, ¬d p.1 ∧ ¬d p.2)
    (m : I → Int → Prop) (base : ∀ i, fits R (G i) (m i) ∧ Replay.consistent (m i) ∧
      ∀ o, O o → realizes (m i) o) (ok : Replay.consistent u) :
    ∃ w : I → Int → Prop, ∀ i, fits R (G i) (w i) ∧ Replay.consistent (w i) ∧
      (∀ o, O o → realizes (w i) o) ∧ (∀ a, d a → (w i a ↔ u a)) ∧
      (∀ a, ¬d a → (w i a ↔ m i a)) := by
  let w i a := (d a ∧ u a) ∨ (¬d a ∧ m i a)
  have rest : ∀ i a, ¬d a → (w i a ↔ m i a) := fun i a h => by simp [w,h]
  refine ⟨w,fun i => ⟨⟨fun a ha => .inr ⟨outside _ _ ha,(base i).1.1 _ ha⟩,?_⟩,?_,?_,
    fun a h => by simp [w,h],rest i⟩⟩
  · intro r hr ready
    obtain ⟨b,e,hb⟩ := (base i).1.2 _ hr fun a ha =>
      (rest _ _ ((unused r hr).1 _ ha)).mp (ready _ ha)
    exact ⟨b,e,(rest _ _ ((unused r hr).2 _ e)).mpr hb⟩
  · rintro a (⟨h,x⟩|⟨h,x⟩) (⟨k,y⟩|⟨k,y⟩)
    · exact ok a x y
    · exact k (flip a h)
    · exact h (by simpa using flip _ k)
    · exact (base i).2.1 _ x y
  · intro o ho ht
    obtain ⟨p,hp,y,n⟩ := (base i).2.2 _ ho ((rest _ _ (away o ho).1).mp ht)
    obtain ⟨a,b⟩ := (away o ho).2 _ hp
    exact ⟨p,hp,(rest _ _ a).mpr y,fun t => n ((rest _ _ b).mp t)⟩

end Columns

section Coordinates
variable {A : Type}

/-- 逐格约束下，可把任意一个许可值放进已知的整份赋值，保持其余各格。
    同一构造给出单格投影的逆向扩充和最少补查所需的成对见证。 -/
theorem replace_cell {I : Type u} {V : Type v} (cell : I → V → Prop)
    {x : I → V} (base : ∀ j, cell j (x j)) (i : I) (a : V) (ok : cell i a) :
    ∃ y : I → V, (∀ j, cell j (y j)) ∧ y i = a ∧ ∀ j, j ≠ i → y j = x j := by
  classical
  refine ⟨fun j => if j = i then a else x j,?_,if_pos rfl,fun _ ne => if_neg ne⟩
  intro j
  by_cases e : j = i
  · simpa [e] using ok
  · simpa [e] using base j

/-- 每个问题可在给定背景下读一个坐标，同一坐标可反复被问。
    恰须观察那些确能改变至少一个回答的坐标。 -/
theorem read_cells {I : Type u} {J : Type v} {V : Type w} {W : Type z}
    (cell : I → V → Prop) (sample : ∃ x : I → V, ∀ i, cell i (x i))
    (key : J → I) (ask : J → V → W) (seen : I → Prop) :
    (∀ x y : I → V, (∀ i, cell i (x i)) → (∀ i, cell i (y i)) →
      (∀ i, seen i → x i = y i) → ∀ j, ask j (x (key j)) = ask j (y (key j))) ↔
    ∀ j a b, cell (key j) a → cell (key j) b → ask j a ≠ ask j b → seen (key j) := by
  let need i := ∃ j, key j = i ∧ ∃ a b, cell i a ∧ cell i b ∧ ask j a ≠ ask j b
  let q (x : I → V) j := ask j (x (key j))
  refine Iff.trans ?_ ((Core.least (fun x : I → V => ∀ i, cell i (x i)) (fun _ => ()) q
    (Y := fun _ : I => V) (fun i x => x i) need seen ?_ ?_).trans ?_)
  · simp [q,funext_iff]
  · intro x y hx hy _ same
    funext j
    exact Classical.byContradiction fun ne => ne (congrArg (ask j)
      (same _ ⟨j,rfl,_,_,hx _,hy _,ne⟩))
  · rintro i ⟨j,rfl,a,b,ha,hb,ne⟩
    obtain ⟨z,hz⟩ := sample
    obtain ⟨x,hx,ex,sx⟩ := replace_cell cell hz _ a ha
    obtain ⟨y,hy,ey,sy⟩ := replace_cell cell hz _ b hb
    refine ⟨x,y,hx,hy,rfl,?_,fun k n => (sx k n).trans (sy k n).symm⟩
    intro e
    exact ne (by simpa [q,ex,ey] using congrFun e j)
  · constructor
    · exact fun h j a b ha hb ne => h _ ⟨j,rfl,a,b,ha,hb,ne⟩
    · rintro h _ ⟨j,rfl,a,b,ha,hb,ne⟩
      exact h j a b ha hb ne

/-- 每条对齐要求把一个分量固定为多或少。不选对齐时允许两向都不作取值。 -/
def pins (p : A → Bool → Prop) (x : A → Option Bool) :=
  ∀ i b, p i b → x i = some b

theorem pins_iff (p : A → Bool → Prop) :
    (∃ x, pins p x) ↔ ∀ i, ¬(p i true ∧ p i false) := by
  classical
  refine (Core.fixed (Y := fun _ : A => Option Bool)
    (fun i x => ∀ b, p i b → x = some b)).trans (forall_congr' fun i => ?_)
  constructor
  · rintro ⟨x,h⟩ ⟨a,b⟩
    exact Bool.noConfusion (Option.some.inj ((h _ a).symm.trans (h _ b)))
  · intro ok
    refine ⟨some (decide (p i true)),?_⟩
    rintro (_|_) hb
    · simp [show ¬p i true from fun ht => ok ⟨ht,hb⟩]
    · simp [hb]

/-- 固定参数的可识别性。要恢复整份参数，且每次只读一个原坐标，
    恰须读遍所有未被要求固定的坐标。 -/
theorem identify_iff (p : A → Bool → Prop) (seen : A → Prop) (sample : ∃ x, pins p x) :
    (∀ x y, pins p x → pins p y → (∀ i, seen i → x i = y i) → x = y) ↔
      ∀ i, (∀ b, ¬p i b) → seen i := by
  have test := read_cells (fun i v => ∀ b, p i b → v = some b) sample id (fun _ => id) seen
  simp only [pins,funext_iff]
  refine test.trans ⟨?_,?_⟩
  · exact fun h i free => h i (some true) (some false)
      (fun b hb => (free b hb).elim) (fun b hb => (free b hb).elim) (by decide)
  · exact fun h i _ _ a b ne => h i fun c hc => ne ((a c hc).trans (b c hc).symm)

/-- 前两篇同向，第三篇同向或异向。低三位依次控制三次投射。 -/
def widths (agree : Bool) :=
  (List.range 8).map fun k =>
    ([none,some true,some false].filter fun x =>
      (!(k.testBit 0 || k.testBit 1) || x == some true) &&
      (!k.testBit 2 || x == some agree)).length

theorem three_sources :
    widths true = [3,1,1,1,1,1,1,1] ∧ widths false = [3,1,1,1,1,0,0,0] := by decide

theorem totals :
    3^6 = 729 ∧ 8^2 * 5^4 * 7 * 2^10 = 286720000 ∧
    10^2 * 7^4 * 7 * 2^10 = 1721036800 ∧ 2^4 * 3 = 48 := by decide

/-- 在六个空位中，两个同向坐标各可容纳三条，四个异向坐标各至多容纳两条。
    其余局部位置能同时保留十二条。取这些上界见证的任意子集，空位只会增加。 -/
def capacity (n f : Nat) :=
  ∃ a b : Nat, a ≤ 2 ∧ b ≤ 4 ∧ a + b + f ≤ 6 ∧ n ≤ 12 + 3*a + 2*b

theorem capacity_iff (n f : Nat) :
    capacity n f ↔ f ≤ 6 ∧ n + 2*f ≤ 26 ∧ n + 3*f ≤ 30 := by
  constructor
  · rintro ⟨a,b,ha,hb,h,k⟩
    omega
  · rintro ⟨h,k,j⟩
    by_cases g : f ≤ 4
    · exact ⟨2,4-f,by omega,by omega,by omega,by omega⟩
    · exact ⟨6-f,0,by omega,by omega,by omega,by omega⟩

/-- 一个三选触发位变成必取，另一组二选失去一个成员。
    在未强制触发时，成员本身仍可出现。 -/
def choices (arity : Nat) (trigger banFirst : Bool) :=
  ((List.range (2^arity)).flatMap fun m => [false,true].filter fun t =>
    (!trigger || t) && (!t || m != 0) && (!banFirst || !m.testBit 0)).length

theorem choice_cost :
    choices 3 false false = 15 ∧ choices 3 true false = 7 ∧
    choices 2 false false = 7 ∧ choices 2 false true = 3 := by decide

end Coordinates

section Histories

/-- 同一观察窗的肯定、明否可来自同一个已经定值的事实，当且仅当两位恰一真。
    未问、未答仍是输入的缺记，不要求记录本身给出答案。 -/
theorem one_window (a b : Bool) :
    (∃ event : Prop, (a = true ↔ event) ∧ (b = true ↔ ¬event)) ↔ a ≠ b := by
  constructor
  · rintro ⟨v,x,y⟩ rfl
    by_cases h : v
    · exact y.mp (x.mpr h) h
    · exact h (x.mp (y.mpr h))
  · intro h
    exact ⟨a = true,Iff.rfl,by cases a <;> cases b <;> simp_all⟩

/-- 同一起点、截至各次记录的累计病史。按记录时间单调恰好保证可放回一条事件史。
    反向只在阳性记录日构造事件，未假设真实处置一定发生在复诊日。 -/
theorem cumulative_iff {J : Type} (time : J → Nat) (done : J → Prop) :
    (∃ event : Nat → Prop, ∀ i, (∃ t, t ≤ time i ∧ event t) ↔ done i) ↔
      ∀ i j, time i ≤ time j → done i → done j := by
  constructor
  · rintro ⟨_,ok⟩ i j earlier yes
    obtain ⟨t,ht,h⟩ := (ok i).mpr yes
    exact (ok j).mp ⟨t,Nat.le_trans ht earlier,h⟩
  · intro mono
    refine ⟨fun t => ∃ i, time i = t ∧ done i,fun j => ⟨?_,?_⟩⟩
    · rintro ⟨_,le,i,rfl,h⟩
      exact mono i j le h
    · exact fun h => ⟨time j,Nat.le_refl _,j,rfl,h⟩

theorem exclusive_counts :
    ([(false,false),(true,false),(false,true),(true,true)].filter fun x => x.1 || x.2).length = 3 ∧
    ([(false,false),(true,false),(false,true),(true,true)].filter fun x => x.1 != x.2).length = 2 ∧
    3^4 = 81 ∧ 2^4 = 16 ∧ 2^2 * 3 = 12 ∧ 2^2 * 2 = 8 := by decide

end Histories

section Distinguish
variable {A : Type} {p q : A → Bool → Prop}

/-- 已有一个解时，要求可由全部可行读数恢复。无要求的分量还能留空。
    这个恢复只认所要求的值，无法恢复提出同一要求的篇目。 -/
theorem forced_iff (ok : ∃ x, pins p x) (i : A) (b : Bool) :
    p i b ↔ ∀ x, pins p x → x i = some b := by
  classical
  refine ⟨fun h x hx => hx i b h,?_⟩
  intro all
  obtain ⟨z,hz⟩ := ok
  by_cases h : ∃ a, p i a
  · obtain ⟨a,ha⟩ := h
    have e := Option.some.inj ((hz i a ha).symm.trans (all z hz))
    exact e ▸ ha
  · obtain ⟨w,hw,e,_⟩ := replace_cell (fun j v => ∀ c, p j c → v = some c)
      hz i none (fun c hc => (h ⟨c,hc⟩).elim)
    cases e.symm.trans (all w hw)

theorem same_image_iff (left : ∃ x, pins p x) (right : ∃ x, pins q x) :
    (∀ x, pins p x ↔ pins q x) ↔ ∀ i b, p i b ↔ q i b := by
  constructor
  · intro h i b
    rw [forced_iff left,forced_iff right]
    exact ⟨fun k x hx => k _ ((h x).mpr hx),fun k x hx => k _ ((h x).mp hx)⟩
  · intro h x
    simp only [pins,h]

end Distinguish
end MedicalHarness.Unified.SharedParameters
