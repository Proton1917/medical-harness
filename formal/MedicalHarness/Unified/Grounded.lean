import MedicalHarness.Unified.SharedParameters

/-! 同一输入先取有向最小闭包，再允许已触发、未阻断的析取成员。
    负号为明否，缺少证明不能贡献明否。 -/
namespace MedicalHarness.Unified.Grounded

open Global Global.Joint Global.Solver.Options

abbrev Facts := Int → Prop
abbrev Menu := Choice → Prop

/-- base 取原有向表的 Derived。live 中的析取仍须核对触发与阻挡。 -/
structure Sheet where
  base : Facts
  live : Menu

def Sheet.upper (s : Sheet) := extend s.live s.base

def Hit (s : Sheet) (m : Facts) (o : Choice) :=
  ∃ p ∈ o.members, m p.1 ∧ ¬s.base p.2

structure Row (s : Sheet) (m : Facts) : Prop where
  given : ∀ a, s.base a → m a
  supported : ∀ a, m a → s.upper a
  meet : ∀ o, s.live o → s.base o.trigger → Hit s m o

/-- 整个上界可取，触发与阻挡不受选项反向影响。 -/
structure Regular (s : Sheet) : Prop where
  top : Row s s.upper
  trigger : ∀ o, s.live o → s.upper o.trigger → s.base o.trigger
  blocker : ∀ o, s.live o → ∀ p ∈ o.members, s.upper p.2 → s.base p.2

variable {s g l : Sheet} {m v : Facts}

section Bridge

variable {r : Law Int → Prop} {i : Facts} {o : Menu} {t : Blocks}

def panel (r : Law Int → Prop) (i : Facts) (o : Menu) : Sheet :=
  ⟨Derived r i,o⟩

/-- 复用全表原有检查。上界逐项取全可行，且不会增加任何触发项或阻挡项。 -/
theorem regular_panel (typed : ∀ k, o k → shape t k)
    (enabled : ∀ k, o k → r k.denial) (ok : Safe r i) :
    Regular (panel r i o) := by
  have on : ∀ k, o k → extend o (Derived r i) k.trigger → Derived r i k.trigger := by
    intro k h
    have z := typed k h
    simp only [shape,Bool.and_eq_true] at z
    exact unchanged typed (by simpa using z.1.1.1)
  refine ⟨⟨fun _ h => .inl h,fun _ h => h,?_⟩,on,?_⟩
  · intro k h hk
    obtain ⟨p,hp,u,n⟩ := meets_choice typed k h ((canonical ok).2 _ (enabled k h)) (.inl hk)
    exact ⟨p,hp,u,fun z => n (.inl z)⟩
  · intro k h p hp
    have z := typed k h
    rw [shape,Bool.and_eq_true] at z
    have w := List.all_eq_true.mp z.2 p hp
    simp at w
    exact unchanged typed w.1.2

/-- 新语义在旧满足关系中恰好截去无支持的额外真值。相容、符号一致另作前提。 -/
theorem row_iff (typed : ∀ k, o k → shape t k) (guard : ∀ q, r q → guarded t q)
    (enabled : ∀ k, o k → r k.denial) (ok : Safe r i)
    (initial : ∀ a, i a → -a ∉ t) (signed : Replay.consistent (Derived r i)) :
    Row (panel r i o) m ↔ fits r i m ∧ Replay.consistent m ∧
      (∀ k, o k → realizes m k) ∧ (∀ a, m a → extend o (Derived r i) a) := by
  have z := regular_panel typed enabled ok
  constructor
  · intro e
    have safe := still_consistent typed (clean_closure initial guard) signed
    refine ⟨⟨fun a ha => e.given a (.input a ha),?_⟩,
      fun a ha hn => safe a (e.supported a ha) (e.supported _ hn),?_,e.supported⟩
    · intro q hq ready
      have had : contains (Derived r i) q.needs := by
        intro a ha
        apply Classical.byContradiction
        intro n
        obtain ⟨b,hb,out,_,nb⟩ := addition typed a (e.supported a (ready a ha)) n
        have check := guard q hq
        rw [guarded,Bool.and_eq_true] at check
        have body : b ∈ q.needs := by
          simpa [hb,Option.all] using List.all_eq_true.mp check.2 a ha
        exact nb (unchanged typed out (e.supported b (ready b body)))
      obtain ⟨x,h,hx⟩ := (canonical ok).2 q hq had
      exact ⟨x,h,e.given x hx⟩
    · intro k h hk
      obtain ⟨p,hp,u,n⟩ := e.meet k h (z.trigger k h (e.supported _ hk))
      exact ⟨p,hp,u,fun b => n (z.blocker _ h _ hp (e.supported _ b))⟩
  · rintro ⟨h,_,hit,sub⟩
    refine ⟨fun _ d => least h d,sub,?_⟩
    intro k hk ht
    obtain ⟨p,hp,y,n⟩ := hit k hk (least h ht)
    exact ⟨p,hp,y,fun d => n (least h d)⟩

end Bridge

/-- 触发且除 a 外的所有成员均被阻断。未触发的析取不贡献可选项。 -/
def Forced (s : Sheet) (a : Int) :=
  s.base a ∨ ∃ o, s.live o ∧ s.base o.trigger ∧ ∀ p ∈ o.members, ¬s.base p.2 → p.1 = a

theorem forced_iff (ok : Regular s) (a : Int) :
    Forced s a ↔ (∃ w, Row s w) ∧ ∀ w, Row s w → w a := by
  rw [and_iff_right (show ∃ w, Row s w from ⟨_,ok.top⟩)]
  constructor
  · rintro (h|⟨o,ho,t,u⟩) w hw
    · exact hw.given a h
    obtain ⟨p,hp,k,n⟩ := hw.meet o ho t
    exact u p hp n ▸ k
  · intro h
    apply Classical.byContradiction
    intro no
    let w : Facts := fun x => s.upper x ∧ x ≠ a
    have hw : Row s w := by
      refine ⟨fun x hx => ⟨.inl hx,fun e => no (.inl (e ▸ hx))⟩, fun _ hx => hx.1,?_⟩
      intro o ho t
      apply Classical.byContradiction
      intro miss
      refine no (.inr ⟨o,ho,t,?_⟩)
      rintro ⟨x,b⟩ hp n
      apply Classical.byContradiction
      intro neq
      exact miss ⟨(x,b),hp,⟨.inr ⟨o,ho,t,b,hp,n⟩,neq⟩,n⟩
    exact (h w hw).2 rfl

theorem forced_nonempty (ok : Regular s) (a : Int) (h : Forced s a) : s.upper a :=
  ((forced_iff ok a).mp h).2 _ ok.top

/-- 全局与分书使用相同的符号。只在实际共享的判断上要求同值。 -/
structure View (g l : Sheet) (v : Facts) : Prop where
  base : ∀ a, l.base a → g.base a
  localBase : ∀ a, l.base a → v a
  sub : ∀ o, l.live o → g.live o
  trigger : ∀ o, l.live o → v o.trigger
  pair : ∀ o, l.live o → ∀ p ∈ o.members, v p.1 ∧ v p.2
  foreign : ∀ o, g.live o → ¬l.live o → ∀ p ∈ o.members, l.upper p.1 → l.base p.1

def read (v m : Facts) : Facts := fun a => v a ∧ m a

def Projects (g l : Sheet) (v : Facts) := ∀ w, Row g w → Row l (read v w)
def Lifts (g l : Sheet) (v : Facts) := ∀ w, Row l w → ∃ u, Row g u ∧ read v u = w

theorem visible (h : View g l v) {a : Int} (u : l.upper a) : v a := by
  rcases u with z|⟨o,ho,_,b,hp,_⟩
  · exact h.localBase _ z
  · exact (h.pair _ ho (a,b) hp).1

theorem restrict_iff (h : View g l v) (u : Row g m) :
    Row l (read v m) ↔ ∀ a, v a → m a → l.upper a := by
  refine ⟨fun e a y ha => e.supported _ ⟨y,ha⟩,?_⟩
  intro bound
  refine ⟨fun a ha => ⟨h.localBase a ha,u.given a (h.base a ha)⟩,
          fun a ha => bound a ha.1 ha.2,?_⟩
  intro o ho t
  obtain ⟨p,hp,y,n⟩ := u.meet _ (h.sub _ ho) (h.base _ t)
  exact ⟨p,hp,⟨(h.pair _ ho _ hp).1,y⟩,fun z => n (h.base _ z)⟩

/-- 联合投回去只需核一份最大赋值。 -/
theorem projects_iff (h : View g l v) (ok : Regular g) :
    Projects g l v ↔ ∀ a, v a → g.upper a → l.upper a := by
  exact ⟨fun e => (restrict_iff h ok.top).mp (e _ ok.top),
    fun f _ u => (restrict_iff h u).mpr fun a y ha => f a y (u.supported a ha)⟩

def ForeignHit (g l : Sheet) (v : Facts) :=
  ∀ o, g.live o → ¬l.live o → g.base o.trigger →
    ∃ p ∈ o.members, ¬g.base p.2 ∧ (v p.1 → l.base p.1)

theorem under_upper (h : View g l v) (ok : Regular l) (u : Row l m)
    (carry : ∀ a, v a → g.base a → m a) : ∀ a, m a → g.upper a := by
  intro a ha
  rcases u.supported a ha with z|⟨o,ho,t,b,hp,n⟩
  · exact .inl (h.base _ z)
  have y := (h.pair _ ho (a,b) hp).2
  exact .inr ⟨o,h.sub _ ho,h.base _ t,b,hp,fun z =>
    n (ok.blocker _ ho (a,b) hp (u.supported b (carry b y z)))⟩

/-- 联合闭包里本书可见的事实都已保留时，本书提供的见证在联合中仍未被阻挡。
    保一行和同时保留整组行都用这一步。 -/
private theorem source_hit (h : View g l v) (ok : Regular l) (u : Row l m)
    (carry : ∀ a, v a → g.base a → m a) (o : Choice) (own : l.live o)
    (ht : g.base o.trigger) : Hit g m o := by
  have here a (y : v a) (z : g.base a) := u.supported a (carry a y z)
  obtain ⟨p,hp,k,n⟩ := u.meet o own (ok.trigger _ own (here _ (h.trigger _ own) ht))
  exact ⟨p,hp,k,fun b => n (ok.blocker _ own p hp (here _ (h.pair _ own _ hp).2 b))⟩

/-- 任取一份局部行，隐藏处一律补足联合上界，保留全部可见读数。 -/
theorem single_lift_iff (h : View g l v) (ok : Regular l) (u : Row l m) :
    (∃ w, Row g w ∧ read v w = m) ↔
      (∀ a, v a → g.base a → m a) ∧ ForeignHit g l v := by
  constructor
  · rintro ⟨w,t,rfl⟩
    refine ⟨fun a y z => ⟨y,t.given a z⟩,?_⟩
    intro o ho no ht
    obtain ⟨p,hp,k,n⟩ := t.meet o ho ht
    exact ⟨p,hp,n,fun y => h.foreign o ho no p hp (u.supported _ ⟨y,k⟩)⟩
  · rintro ⟨carry,abroad⟩
    let w : Facts := fun a => g.upper a ∧ (v a → m a)
    refine ⟨w,⟨fun a z => ⟨.inl z,fun y => carry a y z⟩,fun _ z => z.1,?_⟩,?_⟩
    · intro o ho ht
      by_cases own : l.live o
      · obtain ⟨p,hp,k,n⟩ := source_hit h ok u carry o own ht
        exact ⟨p,hp,⟨under_upper h ok u carry _ k,fun _ => k⟩,n⟩
      · obtain ⟨⟨x,b⟩,hp,n,c⟩ := abroad o ho own ht
        exact ⟨(x,b),hp,⟨.inr ⟨o,ho,ht,b,hp,n⟩,fun y => u.given _ (c y)⟩,n⟩
    · funext a
      apply propext
      exact ⟨fun z => z.2.2 z.1, fun z =>
        ⟨visible h (u.supported a z),under_upper h ok u carry a z,fun _ => z⟩⟩

theorem lifts_iff (h : View g l v) (ok : Regular l) :
    Lifts g l v ↔ (∀ a, v a → g.base a → Forced l a) ∧ ForeignHit g l v := by
  constructor
  · intro lift
    exact ⟨fun a y d => (forced_iff ok a).mpr ⟨⟨_,ok.top⟩,fun _ u =>
      ((single_lift_iff h ok u).mp (lift _ u)).1 a y d⟩,
      ((single_lift_iff h ok ok.top).mp (lift _ ok.top)).2⟩
  · rintro ⟨f,k⟩ _ u
    exact (single_lift_iff h ok u).mpr ⟨fun a y d =>
      ((forced_iff ok a).mp (f a y d)).2 _ u,k⟩

theorem intersects_iff (h : View g l v) (ok : Regular l) :
    (∃ w, Row g w ∧ Row l (read v w)) ↔
      (∀ a, v a → g.base a → l.upper a) ∧ ForeignHit g l v := by
  constructor
  · rintro ⟨w,t,u⟩
    obtain ⟨bound,abroad⟩ := (single_lift_iff h ok u).mp ⟨w,t,rfl⟩
    exact ⟨fun a y d => u.supported _ (bound a y d),abroad⟩
  · intro test
    obtain ⟨w,t,e⟩ := (single_lift_iff h ok ok.top).mpr test
    exact ⟨w,t,e.symm ▸ ok.top⟩

/-- 把投影失败定位到两个来源，实际后件和外书选项。 -/
theorem project_sources (h : View g l v) (ok : Regular l) (valid : Regular g) :
    Projects g l v ↔ (∀ a, v a → g.base a → l.upper a) ∧
      (∀ o, g.live o → ¬l.live o → g.base o.trigger →
        ∀ p ∈ o.members, ¬g.base p.2 → v p.1 → l.base p.1) := by
  rw [projects_iff h valid]
  constructor
  · intro e
    refine ⟨fun a y d => e a y (.inl d),?_⟩
    rintro o ho no ht ⟨a,b⟩ hp n y
    exact h.foreign _ ho no _ hp (e a y (.inr ⟨o,ho,ht,b,hp,n⟩))
  · rintro ⟨f,k⟩ a y (d|⟨o,ho,ht,b,hp,n⟩)
    · exact f _ y d
    by_cases own : l.live o
    · exact .inr ⟨o,own,ok.trigger _ own (f _ (h.trigger _ own) ht),b,hp,
                  fun z => n (h.base _ z)⟩
    exact .inl (k _ ho own ht (a,b) hp n y)

/-- 局部行已符合其余所有共同条件时，取开放扩充后可删去没有来源的隐藏取值。
    禁止用新语义直接定义这些共同条件。 -/
theorem assembly_iff {I : Type} {part : I → Sheet} {see : I → Facts}
    (h : ∀ j, View g (part j) (see j)) (ok : ∀ j, Regular (part j))
    (owner : ∀ o, g.live o → ∃ j, (part j).live o)
    (w : I → Facts) (each : ∀ j, Row (part j) (w j))
    (openFits : Facts → Prop)
    (base : ∀ u, openFits u → ∀ a, g.base a → u a)
    (old : ∀ u, Row g u → openFits u) :
    (∃ u, openFits u ∧ ∀ j, read (see j) u = w j) ↔
    (∃ u, Row g u ∧ ∀ j, read (see j) u = w j) := by
  refine ⟨?_,fun ⟨u,t,e⟩ => ⟨u,old u t,e⟩⟩
  rintro ⟨u,t,e⟩
  have carry : ∀ j a, see j a → g.base a → w j a := by
    intro j a y z
    rw [← e j]
    exact ⟨y,base _ t a z⟩
  let m : Facts := fun a => g.base a ∨ ∃ j, w j a
  refine ⟨m,⟨fun _ z => .inl z,?_,?_⟩,?_⟩
  · rintro a (z|⟨j,k⟩)
    · exact .inl z
    · exact under_upper (h j) (ok j) (each j) (carry j) _ k
  · intro o ho ht
    obtain ⟨j,own⟩ := owner _ ho
    obtain ⟨p,hp,y,n⟩ := source_hit (h j) (ok j) (each j) (carry j) o own ht
    exact ⟨p,hp,.inr ⟨j,y⟩,n⟩
  · intro j
    funext a
    apply propext
    constructor
    · rintro ⟨y,z|⟨k,z⟩⟩
      · exact carry _ _ y z
      rw [← e k] at z
      rw [← e j]
      exact ⟨y,z.2⟩
    · intro z
      exact ⟨visible (h j) ((each j).supported _ z),.inr ⟨j,z⟩⟩

/-- 筛掉在其他书没有依据的可选读数。全集合仍满足各已触发的析取才有共同组。 -/
def retained {I : Type} (g : Sheet) (part : I → Sheet) (see : I → Facts) : Facts :=
  fun a => g.upper a ∧ ∀ j, see j a → (part j).upper a

theorem simultaneous_iff {I : Type} (part : I → Sheet) (see : I → Facts)
    (h : ∀ j, View g (part j) (see j)) :
    (∃ u, Row g u ∧ ∀ j, Row (part j) (read (see j) u)) ↔
      Row g (retained g part see) := by
  constructor
  · rintro ⟨u,e,z⟩
    have sub : ∀ a, u a → retained g part see a :=
      fun a ha => ⟨e.supported _ ha,fun j y => (z j).supported _ ⟨y,ha⟩⟩
    refine ⟨fun a k => sub a (e.given a k),fun _ k => k.1,?_⟩
    intro o ho t
    obtain ⟨p,hp,a,b⟩ := e.meet _ ho t
    exact ⟨p,hp,sub _ a,b⟩
  · intro e
    exact ⟨_,e,fun j => (restrict_iff (h j) e).mpr fun _ y k => k.2 j y⟩

/-- 任一局部可见的新增结论，可以沿有限证明树回溯到第一条外来律。
    这里的 w 可以是分书最小闭包、最大行或各行都持有的事实。 -/
theorem first_source {r q : Law Int → Prop} {i w : Facts}
    (inputs : ∀ a, v a → i a → w a)
    (scope : ∀ k, q k → ∀ x ∈ k.needs, v x)
    (closed : ∀ k, q k → obey w k)
    (check : ∀ k, r k → ¬q k → ∀ a, k.gives = some a → v a → Derived r i a → w a) :
    ∀ a, Derived r i a → v a → w a := by
  intro a p
  induction p with
  | input a ha => exact fun y => inputs a y ha
  | step k x hk e d ih =>
    intro y
    by_cases own : q k
    · obtain ⟨b,hb,u⟩ := closed _ own fun z hz => ih z hz (scope k own z hz)
      exact Option.some.inj (hb.symm.trans e) ▸ u
    exact check k hk own x e y (.step k x hk e d)

/-- 每个非空模型族的共同事实也遵守有向单后件律。 -/
theorem intersection_closed {q : Law Int → Prop}
    (ok : Regular s) (all : ∀ u, Row s u → ∀ k, q k → obey u k) :
    ∀ k, q k → obey (Forced s) k := by
  intro k hk ready
  have step : ∀ u, Row s u → ∃ a, k.gives = some a ∧ u a :=
    fun u hu => all _ hu _ hk fun a ha => ((forced_iff ok a).mp (ready a ha)).2 u hu
  obtain ⟨a,h,_⟩ := step _ ok.top
  refine ⟨a,h,(forced_iff ok a).mpr ⟨⟨_,ok.top⟩,?_⟩⟩
  intro u hu
  obtain ⟨b,e,hb⟩ := step _ hu
  exact Option.some.inj (e.symm.trans h) ▸ hb

/-- 单一可见候选的隐藏支若均被阻挡，原析取就会强迫它。 -/
theorem only_visible (o : Choice) (a : Int)
    (one : ∀ p ∈ o.members, v p.1 ↔ p.1 = a) :
    (¬∃ p ∈ o.members, ¬g.base p.2 ∧ (v p.1 → l.base p.1)) ↔
      (∀ p ∈ o.members, ¬g.base p.2 → p.1 = a) ∧ ¬l.base a ∨
      ∀ p ∈ o.members, g.base p.2 := by
  constructor
  · intro no
    by_cases all : ∀ p ∈ o.members, g.base p.2
    · exact .inr all
    have f : ∀ p ∈ o.members, ¬g.base p.2 → p.1 = a := by
      intro p hp n
      apply Classical.byContradiction
      intro ne
      exact no ⟨p,hp,n,fun y => (ne ((one p hp).mp y)).elim⟩
    refine .inl ⟨f,?_⟩
    intro z
    exact all fun p hp => Classical.byContradiction fun n =>
      no ⟨p,hp,n,fun _ => (f p hp n).symm ▸ z⟩
  · rintro (⟨f,n⟩|all) ⟨p,hp,b,y⟩
    · exact n (f p hp b ▸ y ((one p hp).mpr (f p hp b)))
    · exact b (all p hp)

/-- 一个条件可由正向支持和一个会消除差异的条件刻画。
    若已有输入有差异，缩至正向支持时差异仍在，不要求它对超集保持。 -/
theorem support_test {X K : Type} (domain : (X → Prop) → Prop)
    (start cancel : K → (X → Prop) → Prop) (pool : (X → Prop) → Prop)
    (down : ∀ u w, domain u → (∀ x, w x → u x) → domain w)
    (cover : ∀ k u, domain u → start k u →
      ∃ w, pool w ∧ (∀ x, w x → u x) ∧ start k w)
    (mono : ∀ k u w, domain u → (∀ x, w x → u x) →
      start k w → cancel k w → cancel k u) :
    (∃ k u, domain u ∧ start k u ∧ ¬cancel k u) ↔
      ∃ k w, pool w ∧ domain w ∧ start k w ∧ ¬cancel k w := by
  constructor
  · rintro ⟨k,u,d,t,n⟩
    obtain ⟨w,a,h,b⟩ := cover k u d t
    exact ⟨k,w,a,down u w d h,b,fun c => n (mono k u w d h b c)⟩
  · rintro ⟨k,w,_,d,b,n⟩
    exact ⟨k,w,d,b,n⟩


/-- 对扩大的相容输入，强制成员仍强制。只需在同一选择清单下比较。 -/
theorem forced_mono (same : l.live = g.live) (sub : ∀ a, l.base a → g.base a)
    {a : Int} (h : Forced l a) : Forced g a := by
  rcases h with d|⟨o,ho,t,u⟩
  · exact .inl (sub _ d)
  exact .inr ⟨o,same ▸ ho,sub _ t,fun p hp n => u p hp (fun k => n (sub _ k))⟩

/-- 上界一般会因阻挡增加而缩小。只在整表已推出该项时使用下面的条件。 -/
theorem available_mono (same : l.live = g.live) (sub : ∀ a, l.base a → g.base a)
    {a : Int} (allowed : ∀ k, g.live k → ∀ b, (a,b) ∈ k.members → ¬g.base b)
    (h : l.upper a) : g.upper a := by
  rcases h with d|⟨o,ho,t,b,hp,_⟩
  · exact .inl (sub _ d)
  have k : g.live o := same ▸ ho
  exact .inr ⟨o,k,sub _ t,b,hp,allowed o k b hp⟩

section Tuple

variable {I : Type} {part : I → Sheet} {see : I → Facts} {w z : I → Facts}

def Compatible (part : I → Sheet) (see : I → Facts) (w : I → Facts) :=
  (∀ i, Row (part i) (w i)) ∧
  ∀ i j a, see i a → see j a → (w i a ↔ w j a)

/-- 每个重叠位至少有一书不能把它作为可补入的析取成员。 -/
def Determined (part : I → Sheet) (see : I → Facts) :=
  ∀ i j, i ≠ j → ∀ a, see i a → see j a →
    ∃ k, see k a ∧ (∀ u, Row (part k) u → u a → (part k).base a)

def Keeps (see : I → Facts) (w : I → Facts) (i : I) (u : Facts) :=
  ∀ j, i ≠ j → ∀ a, see i a → see j a → (u a ↔ w i a)

theorem fixed_overlap (d : Determined part see) (h : Compatible part see w)
    (k : Compatible part see z) (i : I) : Keeps see w i (z i) := by
  intro j diff a y t
  obtain ⟨r,v,f⟩ := d i j diff a y t
  rw [k.2 i r a y v,h.2 i r a y v]
  exact ⟨fun x => (h.1 r).given _ (f _ (k.1 r) x),fun x => (k.1 r).given _ (f _ (h.1 r) x)⟩

/-- 在独立核对共同条件不读可变项后，非空的共同组恰为各书保留重叠值的直积。 -/
theorem tuple_iff (d : Determined part see) (h : Compatible part see w)
    (B : (I → Facts) → Prop) (bound : B w)
    (stable : ∀ u, Compatible part see u → B w → B u) :
    (Compatible part see z ∧ B z) ↔ ∀ i, Row (part i) (z i) ∧ Keeps see w i (z i) := by
  refine ⟨fun q i => ⟨q.1.1 i,fixed_overlap d h q.1 i⟩,?_⟩
  intro all
  have valid : Compatible part see z := by
    refine ⟨fun i => (all i).1,?_⟩
    intro i j a y t
    by_cases e : i = j
    · rw [e]
    exact ((all i).2 j e a y t).trans ((h.2 i j a y t).trans
      ((all j).2 i (Ne.symm e) a t y).symm)
  exact ⟨valid,stable _ valid bound⟩

theorem marginal_iff (d : Determined part see) (h : Compatible part see w)
    (B : (I → Facts) → Prop) (bound : B w)
    (stable : ∀ u, Compatible part see u → B w → B u) (i : I) :
    (∃ u, (Compatible part see u ∧ B u) ∧ u i = m) ↔
      Row (part i) m ∧ Keeps see w i m := by
  let cell j x := Row (part j) x ∧ Keeps see w j x
  have factor (u : I → Facts) : (Compatible part see u ∧ B u) ↔ ∀ j, cell j (u j) :=
    tuple_iff d h B bound stable
  have base := (factor w).mp ⟨h,bound⟩
  refine (Core.projection (cell i) (fun u => Compatible part see u ∧ B u) (· i)
    (fun u e => (factor u).mp e i) ?_ m).symm
  intro x hx
  obtain ⟨u,hu,e,_⟩ := SharedParameters.replace_cell cell base i x hx
  exact ⟨u,(factor u).mpr hu,e⟩

/-- 共同律若只读取不会由选择改变的位，就不会让两个重叠相符的组再按补值分化。 -/
theorem tail_constant {r : Law Int} {u w : Facts} (f : ∀ a ∈ r.needs, w a → u a)
    (b : ∀ a, r.gives = some a → u a → w a) (law : obey u r) : obey w r := by
  intro hit
  obtain ⟨a,e,y⟩ := law fun a ha => f a ha (hit a ha)
  exact ⟨a,e,b a e y⟩

end Tuple

/-- 若每家每行都有所有分书仍有据的扩充，则联合也不能多投出无据的行。
    理由是联合上界中的选项在其来源书上界中已可取。 -/
theorem complete_iff {I : Type} (part : I → Sheet) (see : I → Facts)
    (h : ∀ j, View g (part j) (see j)) (ok : ∀ j, Regular (part j))
    (joint : Regular g) (owner : ∀ o, g.live o → ∃ j, (part j).live o) :
    (∀ i m, Row (part i) m → ∃ u, Row g u ∧ (∀ j, Row (part j) (read (see j) u)) ∧
                                   read (see i) u = m) ↔
    (∀ i, Projects g (part i) (see i) ∧ Lifts g (part i) (see i)) := by
  constructor
  · intro full
    have top (i : I) := full i _ (ok i).top
    intro i
    refine ⟨(projects_iff (h i) joint).mpr ?_,?_⟩
    · rintro a va (d|⟨o,ho,t,b,hp,n⟩)
      · obtain ⟨u,e,p,_⟩ := top i
        exact (p i).supported a ⟨va,e.given a d⟩
      · obtain ⟨j,own⟩ := owner _ ho
        obtain ⟨u,e,p,f⟩ := top j
        have on := (ok j).trigger o own ((p j).supported _ ⟨(h j).trigger _ own,e.given _ t⟩)
        have member : (part j).upper a :=
          .inr ⟨o,own,on,b,hp,fun q => n ((h j).base _ q)⟩
        have here : read (see j) u a := f.symm ▸ member
        exact (p i).supported _ ⟨va,here.2⟩
    · intro m hm
      obtain ⟨u,e,_,f⟩ := full _ _ hm
      exact ⟨u,e,f⟩
  · intro both i m hm
    obtain ⟨u,e,f⟩ := (both i).2 _ hm
    exact ⟨u,e,fun j => (both j).1 u e,f⟩

end MedicalHarness.Unified.Grounded
