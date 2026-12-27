import MedicalHarness.Unified.LayerCosts.Section

/-! 私有行列的精确费用。撤前件和补后件的试验可混用，按同一截面内
    确实消失的律计。接回只用一个新有号标记，列上的附加条件各自保留。 -/
namespace MedicalHarness.Unified.LayerCosts.Section.Panel
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {A B : Type} {visible old small : Val A → Prop} {f : Pin A}

/-- 所有可能用到的撤项都关闭。只补不撤时，补项须已固定为真。 -/
def fixed (f : Pin A) (p : Probe A) :=
  (∀ x, p.remove x → f.off x) ∧
    ((∃ x, p.remove x) ∨ ∃ y, p.insert = some y ∧ f.yes y)

private theorem dropped {p : Probe A} {r : Clause A B} (g : Pin B)
    (a : fixed f p) (u : p.uses r) : (f.both g).drop r := by
  have mark (x) (hx : p.remove x) (h : Sum.inl x ∈ r.needs) : (f.both g).drop r :=
    .inr ⟨_,h,a.1 x hx⟩
  obtain ⟨_,how⟩ := u
  cases h : r.gives with
  | none =>
    rw [h] at how
    obtain ⟨x,hx,m⟩ := how
    exact mark x hx m
  | some z =>
    cases z with
    | inr z =>
      rw [h] at how
      obtain ⟨x,hx,m⟩ := how
      exact mark x hx m
    | inl y =>
      rw [h] at how
      rcases a.2 with ⟨x,hx⟩|⟨z,k,yes⟩
      · exact mark x hx (how.2.2 _ hx)
      · exact .inl ⟨_,h,show f.yes y from how.2.1 _ k ▸ yes⟩

private theorem overlap {p q : Probe A} {r : Clause A B}
    (u : p.uses r) (v : q.uses r) : p.overlap q := by
  obtain ⟨a,c⟩ := u
  obtain ⟨b,d⟩ := v
  have hits (i : ∃ x, p.remove x ∧ Sum.inl x ∈ r.needs)
      (j : ∃ x, q.remove x ∧ Sum.inl x ∈ r.needs) : p.overlap q := by
    obtain ⟨x,hx,m⟩ := i
    obtain ⟨y,hy,n⟩ := j
    exact .inl ⟨⟨x,hx,b x m⟩,y,hy,a y n⟩
  cases h : r.gives with
  | none => rw [h] at c d; exact hits c d
  | some z =>
    cases z with
    | inr z => rw [h] at c d; exact hits c d
    | inl y =>
      rw [h] at c d
      exact .inr ⟨y,⟨c.1,c.2.1,fun x hx => b x (c.2.2 x hx)⟩,
        d.1,d.2.1,fun x hx => a x (d.2.2 x hx)⟩

/-- 计数只落在可删子表中。可有拒绝律、只撤不补的点以及隐项间的环。 -/
theorem removed {b : Alphabet} {rs : List (Clause A b.sym)}
    (e : Exact rs old visible b.legal) (g : Pin b.sym) (tests : List (Probe A))
    (nd : tests.Nodup) (good : ∀ p ∈ tests, p.good old visible ∧ fixed f p)
    (apart : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q) :
    tests.length ≤ ((f.both g).gone rs).length := by
  apply count nd Probe.uses
  · intro p hp
    obtain ⟨r,m,u⟩ := exclude e.down e.iff (good p hp).1
    exact ⟨r,List.mem_filter.mpr ⟨m,decide_eq_true (dropped g (good p hp).2 u)⟩,u⟩
  · exact fun _ hp _ hq _ u v => apart _ hp _ hq (overlap u v)

private def bit : Alphabet where
  sym := Bool
  neg := (!·)
  flip := by intro z; cases z <;> rfl
  different := by intro z; cases z <;> decide
  names := [false,true]
  full := by intro z; cases z <;> simp

/-- 各行任一齐备，逐列按该列原有条件推出后件，后件也可以是拒绝。 -/
theorem upper (visible : Val A → Prop) (rows : List (List A)) (cols : List (Law A)) :
    Cost visible (table visible (expanded [] rows cols)) (rows.length + cols.length) := by
  let start (s : List A) : Clause A Bool := ⟨s.map Sum.inl, some (.inr true)⟩
  let stop (r : Law A) : Clause A Bool :=
    ⟨.inr true :: r.needs.map Sum.inl, r.gives.map Sum.inl⟩
  let rules := rows.map start ++ cols.map stop
  have entry (s : List A) (v : Val A) (w : Val Bool) :
      obey (Sum.elim v w) (start s) ↔ (contains v s → w true) := by
    simp [start,obey,contains]
  have exit (r : Law A) (v : Val A) (w : Val Bool) :
      obey (Sum.elim v w) (stop r) ↔ (w true → obey v r) := by
    obtain ⟨s,_|y⟩ := r <;> simp [stop,obey,contains]
  have use (v : Val A) (w : Val Bool) : Models rules v w ↔
      (∀ s ∈ rows, contains v s → w true) ∧ (∀ r ∈ cols, w true → obey v r) := by
    simp only [Models,rules,List.forall_mem_append,List.forall_mem_map,entry,exit]
  refine ⟨bit,rules,⟨fun _ _ h le x hx hy => h x (le _ hx) (le _ hy),?_⟩,by simp [rules]⟩
  intro v
  simp only [table,expanded,List.nil_append,List.forall_mem_flatMap,List.forall_mem_map,
    conditioned]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨m,a,c⟩
    let w : Val Bool := fun z => z = true ∧ m
    refine ⟨w,?_,(use v w).mpr ⟨fun s h p => ⟨rfl,a _ h p⟩,fun r h p => c _ h p.2⟩⟩
    intro z
    cases z <;> simp [w,bit]
  · rintro ⟨w,_,ok⟩
    exact ⟨_,(use v w).mp ok⟩

/-- 在同一截面逐点收费，接回时与余表另取隐名。无需事先拆分候选隐项。 -/
theorem gap (rows : List (List A)) (cols : List (Law A)) (tests : List (Probe A))
    (valid : ∀ v, visible v → visible (f.fill v))
    (live : ∃ v, old (f.fill v)) (eq : small = projection visible old f)
    (split : ∀ v, old v ↔ small v ∧ table visible (expanded [] rows cols) v)
    (nd : tests.Nodup) (good : ∀ p ∈ tests, p.good old visible ∧ fixed f p)
    (apart : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q)
    (size : rows.length + cols.length ≤ tests.length) :
    Gap visible old small (rows.length + cols.length) := by
  apply discount
  · intro b rs e
    exact ⟨f,fun _ => False,valid,live,fun _ _ _ _ h => h.elim,eq,
      Nat.le_trans size (removed e _ tests nd good apart)⟩
  · exact fun _ plan => attach split plan (upper visible rows cols)

/-- 在有号可见背景下固定真项时，须同时关闭其反项。 -/
theorem signed {f : Pin Int} (safe : ∀ x, f.yes x → f.off (-x))
    (v : Val Int) (h : Replay.consistent v) : Replay.consistent (f.fill v) := by
  rintro x (a|⟨a,u⟩) (b|⟨b,w⟩)
  · exact (safe _ a).2 b
  · exact w (safe _ a).1
  · exact u (by simpa using (safe _ b).1)
  · exact h x a b

/-- 只查余表使用的位置。固定项的反号若未被固定，仍可在余表中使用。 -/
def untouched (f : Pin A) (rest : List (Law A)) :=
  ∀ r ∈ rest, ∀ x, x ∈ r.needs ∨ r.gives = some x → ¬f.yes x ∧ ¬f.no x

theorem preserved {rest : List (Law A)} (free : untouched f rest) (v : Val A) :
    (∀ r ∈ rest, obey (f.fill v) r) ↔ ∀ r ∈ rest, obey v r := by
  have same (r) (hr : r ∈ rest) (x) (hx : x ∈ r.needs ∨ r.gives = some x) :
      f.fill v x ↔ v x := by
    obtain ⟨a,b⟩ := free r hr x hx
    simp [Pin.fill,a,b]
  constructor
  · intro ok r hr on
    obtain ⟨x,g,y⟩ := ok r hr (fun x h => (same r hr x (.inl h)).mpr (on _ h))
    exact ⟨x,g,(same r hr x (.inr g)).mp y⟩
  · intro ok r hr on
    obtain ⟨x,g,y⟩ := ok r hr (fun x h => (same r hr x (.inl h)).mp (on _ h))
    exact ⟨x,g,(same r hr x (.inr g)).mpr y⟩

/-- 各入口含一个关闭项且余表不触及固定位置时，截面恰为余表。
    两行可把前两列的对角格留给列、反对角格留给行，其余每列再取一格。 -/
theorem private_block (rest : List (Law A)) (rows : List (List A)) (cols : List (Law A))
    (tests : List (Probe A)) (valid : ∀ v, visible v → visible (f.fill v))
    (live : ∃ v, table visible rest v) (free : untouched f rest)
    (off : ∀ s ∈ rows, ∃ x ∈ s, f.off x)
    (nd : tests.Nodup) (good : ∀ p ∈ tests,
      p.good (table visible (expanded rest rows cols)) visible ∧ fixed f p)
    (apart : ∀ p ∈ tests, ∀ q ∈ tests, p.overlap q → p = q)
    (size : rows.length + cols.length ≤ tests.length) :
    Gap visible (table visible (expanded rest rows cols)) (table visible rest)
      (rows.length + cols.length) := by
  have split (v) : table visible (expanded rest rows cols) v ↔
      table visible rest v ∧ table visible (expanded [] rows cols) v := by
    simp only [table,expanded,List.nil_append,List.forall_mem_append]
    exact ⟨fun ⟨h,a,b⟩ => ⟨⟨h,a⟩,h,b⟩,fun ⟨⟨h,a⟩,_,b⟩ => ⟨h,a,b⟩⟩
  have eq : table visible rest = projection visible (table visible (expanded rest rows cols)) f := by
    funext v
    apply propext
    unfold projection
    rw [split]
    constructor
    · rintro ⟨h,ok⟩
      refine ⟨h,⟨valid v h,(preserved free v).mpr ok⟩,valid v h,?_⟩
      simp only [expanded,List.nil_append,List.forall_mem_flatMap,List.forall_mem_map]
      intro s hs r _ on
      obtain ⟨x,hx,no,absent⟩ := off _ hs
      have yes : f.fill v x := on x (List.mem_append.mpr (.inl hx))
      exact ((yes.resolve_left absent).2 no).elim
    · exact fun ⟨h,⟨_,ok⟩,_⟩ => ⟨h,(preserved free v).mp ok⟩
  obtain ⟨v,h⟩ := live
  rw [eq] at h
  exact gap rows cols tests valid ⟨v,h.2⟩ eq split nd good apart size

end MedicalHarness.Unified.LayerCosts.Section.Panel

/-! 两路共用一个可自由补入的旧条件。先固定第一出口，再改用关闭该出口的
    截面。对任意表示，只重放最小隐闭包中确有推导的步骤。 -/
namespace MedicalHarness.Unified.LayerCosts.Section.Free
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {A B : Type} {visible old small : Val A → Prop} {x y m n : A}
    {u v : Val A} {rs : List (Clause A B)} {hidden : Val B → Prop}

/-- 两个入口各可在两个条件下单独试验。u、v 都可以包含多项。 -/
structure Trials (old visible : Val A → Prop) (x y m n : A) (u v : Val A) : Prop where
  xy : x ≠ y
  mn : m ≠ n
  first : old u
  second : old v
  absent : ¬u x ∧ ¬u y ∧ ¬v x ∧ ¬v y
  xm : Hole old visible (put u x) m
  ym : Hole old visible (put u y) m
  xn : Hole old visible (put v x) n
  yn : Hole old visible (put v y) n

/-- 给参考模型加 x 并暂准一批隐项。第一条越出这份赋值的律必读新增位置。 -/
private structure Step (rs : List (Clause A B)) (v : Val A)
    (x y m : A) (prev : List B) (r : Clause A B) : Prop where
  mem : r ∈ rs
  avoid : Sum.inl y ∉ r.needs
  read : Sum.inl x ∈ r.needs ∨ ∃ z ∈ prev, Sum.inr z ∈ r.needs
  out : r.gives = some (.inl m) ∨
    ∃ z, r.gives = some (.inr z) ∧ ¬H rs v z ∧ z ∉ prev

private theorem advance (e : Exact rs old visible hidden) (xy : x ≠ y)
    (trial : Hole old visible (put u x) m)
    (base : old v) (le : sub u v) (avoid : ¬v y) (miss : ¬v m) (prev : List B) :
    ∃ r, Step rs v x y m prev r := by
  apply Classical.byContradiction
  intro none
  let high : Val B := fun z => H rs v z ∨ z ∈ prev
  have pay (r : Clause A B) (mem : r ∈ rs) (on : vis r (put u x)) (ready : hid r high)
      (out : r.gives = some (.inl m) ∨ ∃ z, r.gives = some (.inr z) ∧ ¬high z) :
      False := by
    have away : Sum.inl y ∉ r.needs := fun h =>
      (on y h).elim (fun a => avoid (le _ a)) (Ne.symm xy)
    have hit : Sum.inl x ∈ r.needs ∨ ∃ z ∈ prev, Sum.inr z ∈ r.needs := by
      apply Classical.byContradiction
      intro no
      have a : vis r v := fun i h =>
        le i ((on i h).resolve_right fun eq => no (.inl (eq ▸ h)))
      have c : hid r (H rs v) := fun z h =>
        (ready z h).resolve_right fun p => no (.inr ⟨z,p,h⟩)
      obtain ⟨t,g,k⟩ := e.model base r mem (body.mpr ⟨a,c⟩)
      rcases out with q|⟨z,q,absent⟩
      · rw [Option.some.inj (g.symm.trans q)] at k
        exact miss k
      · rw [Option.some.inj (g.symm.trans q)] at k
        exact absent (.inl k)
    refine none ⟨r,mem,away,hit,?_⟩
    rcases out with q|⟨z,q,absent⟩
    · exact .inl q
    · exact .inr ⟨z,q,fun h => absent (.inl h),fun h => absent (.inr h)⟩
  have transfer : sub (H rs (put u x)) high := by
    intro z h
    induction h with
    | step r z mem g on _ ih =>
      exact Classical.byContradiction fun absent => pay r mem on ih (.inr ⟨z,g,absent⟩)
  obtain ⟨r,mem,g,on,hid⟩ := e.fire trial.1 trial.2.1 trial.2.2.1
  exact pay r mem on (fun z hz => transfer _ (hid z hz)) (.inl g)

variable {prev : List B} {r : Clause A B}

private theorem Step.initial (a : Step rs v x y m [] r) : Sum.inl x ∈ r.needs :=
  a.read.resolve_right (by simp)

private theorem Step.other (a : Step rs v x y n prev r) (mn : m ≠ n) :
    r.gives ≠ some (.inl m) := by
  intro g
  rcases a.out with h|⟨_,h,_⟩
  · exact mn (Sum.inl.inj (Option.some.inj (g.symm.trans h)))
  · simp [g] at h

private theorem Step.common (a : Step rs u x y m prev r) (b : Step rs v x y n prev r)
    (mn : m ≠ n) : ∃ z, r.gives = some (.inr z) := by
  obtain ⟨z,g,_⟩ := a.out.resolve_left (b.other mn)
  exact ⟨z,g⟩

private theorem Step.fresh (a : Step rs v x y m prev r) {z : B} (g : r.gives = some (.inr z)) :
    ¬H rs v z ∧ z ∉ prev := by
  rcases a.out with h|⟨t,h,k⟩
  · simp [g] at h
  · exact Sum.inr.inj (Option.some.inj (h.symm.trans g)) ▸ k

private theorem triple {T : Type} {ls : List T} {a b c : T}
    (few : ¬4 ≤ ls.length) (ha : a ∈ ls) (hb : b ∈ ls) (hc : c ∈ ls)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ d ∈ ls, d = a ∨ d = b ∨ d = c := by
  intro d hd
  apply Classical.byContradiction
  intro no
  simp only [not_or] at no
  obtain ⟨da,db,dc⟩ := no
  apply few
  apply count (xs := [d,a,b,c]) (by simp [da,db,dc,ab,ac,bc]) (fun x y => x = y)
  · intro i h
    refine ⟨i,?_,rfl⟩
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  · exact fun _ _ _ _ _ p q => p.trans q.symm

/-- 保留余表的可见模型并补入 u，允许随后补入其他项，仍须缺 y 和第一出口 m。 -/
def extendible (visible old : Val A → Prop) (low : Pin A) (u : Val A) (y m : A) :=
  ∀ d, visible d → old (low.fill d) →
    ∃ w, old w ∧ sub u w ∧ sub (low.fill d) w ∧ ¬w y ∧ ¬w m

/-- 若第一截面只删三律，读 x 的律唯一。换到第二截面后，逐次暂准
    已见隐项。若仍未删足四律，两种条件就只能共用下一律，且该律必给
    一个新的隐项。补入旧条件保证这个隐项在整个第二截面上都可关闭。 -/
theorem removal (test : Trials old visible x y m n u v) (on low : Pin A)
    (fixed : on.off x ∧ on.off y ∧ on.yes m)
    (shut : low.off x ∧ low.off y) (lift : extendible visible old low u y m)
    (validOn : ∀ d, visible d → visible (on.fill d))
    (validLow : ∀ d, visible d → visible (low.fill d))
    (eqOn : small = projection visible old on)
    (eqLow : small = projection visible old low) (live : ∃ d, small d) :
    Removal visible old small 4 := by
  intro b rs e
  obtain ⟨d,ok⟩ := live
  have high := show projection visible old on d from eqOn ▸ ok
  have base := show projection visible old low d from eqLow ▸ ok
  let hi := on.both (hiddenPin b rs on fun _ => False)
  by_cases enough : 4 ≤ (hi.gone rs).length
  · exact ⟨on,fun _ => False,validOn,⟨d,high.2⟩,fun _ _ _ _ h => h.elim,eqOn,enough⟩
  have mark {r : Clause A b.sym} (h : r ∈ rs) (t : hi.drop r) : r ∈ hi.gone rs :=
    List.mem_filter.mpr ⟨h,decide_eq_true t⟩
  obtain ⟨ux,uy,vx,vy⟩ := test.absent
  have um : ¬u m := fun h => test.xm.2.2.2 (.inl h)
  have vn : ¬v n := fun h => test.xn.2.2.2 (.inl h)
  obtain ⟨r,R⟩ := advance e test.xy test.xn test.second (fun _ h => h) vy vn []
  obtain ⟨s,S⟩ := advance e test.xy.symm test.yn test.second (fun _ h => h) vx vn []
  obtain ⟨q,mq,gq,pq,_⟩ := e.fire test.xm.1 test.xm.2.1 test.xm.2.2.1
  have diff : r ≠ s := fun eq => S.avoid (eq ▸ R.initial)
  have slot := triple enough
    (mark R.mem (.inr ⟨_,R.initial,fixed.1⟩))
    (mark S.mem (.inr ⟨_,S.initial,fixed.2.1⟩))
    (mark mq (.inl ⟨_,gq,fixed.2.2⟩)) diff
    (fun eq => R.other test.mn (eq.symm ▸ gq)) (fun eq => S.other test.mn (eq.symm ▸ gq))
  obtain ⟨q',mq',gq',pq',_⟩ := e.fire test.ym.1 test.ym.2.1 test.ym.2.2.1
  have same : q' = q := by
    rcases slot q' (mark mq' (.inl ⟨_,gq',fixed.2.2⟩)) with a|a|a
    · exact (R.other test.mn (a ▸ gq')).elim
    · exact (S.other test.mn (a ▸ gq')).elim
    · exact a
  have only {t : Clause A b.sym} (mt : t ∈ rs) (read : Sum.inl x ∈ t.needs) : t = r := by
    rcases slot t (mark mt (.inr ⟨_,read,fixed.1⟩)) with a|a|a
    · exact a
    · exact (S.avoid (a ▸ read)).elim
    · exact ((pq' x ((a.trans same.symm) ▸ read)).elim ux test.xy).elim
  obtain ⟨r',T⟩ := advance e test.xy test.xm test.first (fun _ h => h) uy um []
  have rt := only T.mem T.initial
  subst r'
  obtain ⟨z,gz⟩ := T.common R test.mn
  let deny : Val b.sym := fun a =>
    ∀ k, visible k → old (low.fill k) → ¬H rs (low.fill k) a
  let lo := low.both (hiddenPin b rs low deny)
  have gone {t : Clause A b.sym} (mt : t ∈ rs) (drop : lo.drop t) : t ∈ lo.gone rs :=
    List.mem_filter.mpr ⟨mt,decide_eq_true drop⟩
  have hide {a} (no : deny a) : lo.off (.inr a) := by
    refine ⟨Or.inr no,?_⟩
    exact fun h => no d base.1 base.2 (h_mono rs (fun _ p => .inl p) _ h)
  have push {w k prev t} (p : Step rs w x y k prev t)
      (safe : ∀ a ∈ prev, deny a) : t ∈ lo.gone rs := by
    rcases p.read with a|⟨i,h,a⟩
    · exact gone p.mem (.inr ⟨_,a,shut.1⟩)
    · exact gone p.mem (.inr ⟨_,a,hide (safe _ h)⟩)
  have never {prev t a} (out : t.gives = some (.inr a))
      (single : ∀ w j, Step rs w x y m prev j → j = t) : deny a := by
    intro k leg model
    obtain ⟨w,good,le,sub,ny,nm⟩ := lift k leg model
    obtain ⟨j,J⟩ := advance e test.xy test.xm good le ny nm prev
    have eq := single _ _ J
    exact fun h => (J.fresh (eq.symm ▸ out)).1 (h_mono rs sub _ h)
  have dz : deny z := never (prev := []) gz (fun _ _ j => only j.mem j.initial)
  refine ⟨low,deny,validLow,⟨d,base.2⟩,fun k a h _ n => n k a h,eqLow,?_⟩
  apply Classical.byContradiction
  intro few
  have paidR := gone R.mem (.inr ⟨_,R.initial,shut.1⟩)
  have paidS := gone S.mem (.inr ⟨_,S.initial,shut.2⟩)
  have safe : ∀ a ∈ [z], deny a := by simpa using dz
  obtain ⟨t,U⟩ := advance e test.xy test.xm test.first (fun _ h => h) uy um [z]
  have paidT := push U safe
  have slots := triple few paidR paidS paidT diff
    (fun eq => (U.fresh (eq ▸ gz)).2 (by simp)) (fun eq => U.avoid (eq ▸ S.initial))
  have second {w k j} (p : Step rs w x y k [z] j) : j = t := by
    rcases slots _ (push p safe) with a|a|a
    · exact ((p.fresh (a.symm ▸ gz)).2 (by simp)).elim
    · exact (p.avoid (a.symm ▸ S.initial)).elim
    · exact a
  obtain ⟨t',V⟩ := advance e test.xy test.xn test.second (fun _ h => h) vy vn [z]
  have tt' := second V
  subst t'
  obtain ⟨w,gw⟩ := U.common V test.mn
  have dw := never (prev := [z]) gw (fun _ _ j => second j)
  obtain ⟨j,J⟩ := advance e test.xy test.xm test.first (fun _ h => h) uy um [z,w]
  have safe' : ∀ a ∈ [z,w], deny a := by simp [dz,dw]
  rcases slots _ (push J safe') with a|a|a
  · exact (J.fresh (a.symm ▸ gz)).2 (by simp)
  · exact J.avoid (a.symm ▸ S.initial)
  · exact (J.fresh (a.symm ▸ gw)).2 (by simp)

/-- 两行两列。列条件允许多项，补入试验中的 u 也可包含条件以外的项。 -/
theorem gap (test : Trials old visible x y m n u v) (on low : Pin A)
    (fixed : on.off x ∧ on.off y ∧ on.yes m)
    (shut : low.off x ∧ low.off y) (lift : extendible visible old low u y m)
    (validOn : ∀ d, visible d → visible (on.fill d))
    (validLow : ∀ d, visible d → visible (low.fill d))
    (eqOn : small = projection visible old on)
    (eqLow : small = projection visible old low)
    (a c : List A) (split : ∀ d, old d ↔ small d ∧
      table visible (expanded [] [[x],[y]] [⟨a,some m⟩,⟨c,some n⟩]) d) :
    Gap visible old small 4 :=
  discount (removal test on low fixed shut lift validOn validLow eqOn eqLow
    ⟨u,((split u).mp test.first).1⟩)
    (fun _ plan => attach split plan
      (Panel.upper visible [[x],[y]] [⟨a,some m⟩,⟨c,some n⟩]))

/-- 补入的一组项只要触及余表的某个前件，该律的后件就已一同补入。
    允许多步后继、末端以外的旧项，不能由新增项触发拒绝律。 -/
def stable (rest : List (Law A)) (extra : Val A) :=
  ∀ r ∈ rest, ∀ a ∈ r.needs, extra a → ∃ h, r.gives = some h ∧ extra h

private theorem join {rest : List (Law A)} {extra : Val A}
    (p : stable rest extra) (prev : ∀ r ∈ rest, obey v r) :
    ∀ r ∈ rest, obey (fun i => v i ∨ extra i) r := by
  intro r hr on
  by_cases h : ∃ i ∈ r.needs, extra i
  · obtain ⟨i,hi,k⟩ := h
    obtain ⟨z,g,a⟩ := p _ hr _ hi k
    exact ⟨z,g,.inr a⟩
  · obtain ⟨z,g,a⟩ := prev _ hr (fun i hi =>
      (on i hi).resolve_right fun k => h ⟨i,hi,k⟩)
    exact ⟨z,g,.inl a⟩

private theorem idle (visible : Val A → Prop) (rest cols : List (Law A)) (d : Val A)
    (hx : ¬d x) (hy : ¬d y) :
    table visible (expanded rest [[x],[y]] cols) d ↔ table visible rest d := by
  simp only [table,expanded,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,List.forall_mem_cons]
  simp [obey,contains,hx,hy]

private theorem absent {f : Pin A} (off : f.off x) (d : Val A) : ¬f.fill d x :=
  fun h => (h.resolve_left off.2).2 off.1

private theorem cut {f : Pin A} {rest : List (Law A)}
    (valid : ∀ d, visible d → visible (f.fill d))
    (off : f.off x ∧ f.off y) (free : Panel.untouched f rest) (cols : List (Law A)) :
    table visible rest = projection visible (table visible (expanded rest [[x],[y]] cols)) f := by
  funext d
  apply propext
  unfold projection
  rw [idle visible rest cols _ (absent off.1 d) (absent off.2 d)]
  simp only [table,Panel.preserved free d]
  exact ⟨fun ⟨h,k⟩ => ⟨h,valid d h,k⟩,fun ⟨h,_,k⟩ => ⟨h,k⟩⟩

/-- 在有号表上检查两种固定、余表未触及的项，以及能随第一条件一并补入
    的项。未使用的反号可以在低截面关闭，无须把原模型假定为全赋值。 -/
theorem terminal {x y m n : Int} {u v : Val Int}
    (rest : List (Law Int)) (a c : List Int) (on low : Pin Int) (extra : Val Int)
    (test : Trials (table Replay.consistent
      (expanded rest [[x],[y]] [⟨a,some m⟩,⟨c,some n⟩])) Replay.consistent x y m n u v)
    (fixed : on.off x ∧ on.off y ∧ on.yes m)
    (shut : low.off x ∧ low.off y ∧ low.off m)
    (freeOn : Panel.untouched on rest) (freeLow : Panel.untouched low rest)
    (safeOn : ∀ i, on.yes i → on.off (-i)) (safeLow : ∀ i, low.yes i → low.off (-i))
    (inc : sub u extra) (ok : Replay.consistent extra) (away : ∀ i, extra i → low.off (-i))
    (skip : ¬extra x ∧ ¬extra y ∧ ¬extra m) (endpoints : stable rest extra) :
    Gap Replay.consistent (table Replay.consistent
      (expanded rest [[x],[y]] [⟨a,some m⟩,⟨c,some n⟩])) (table Replay.consistent rest) 4 := by
  let cols : List (Law Int) := [⟨a,some m⟩,⟨c,some n⟩]
  have off := And.intro shut.1 shut.2.1
  have hi := Panel.signed safeOn
  have lo := Panel.signed safeLow
  refine gap test on low fixed off ?_ hi lo (cut hi ⟨fixed.1,fixed.2.1⟩ freeOn cols)
    (cut lo off freeLow cols) a c ?_
  · intro d _ model
    let w : Val Int := fun i => low.fill d i ∨ extra i
    have nx : ¬w x := fun h => h.elim (absent shut.1 d) skip.1
    have ny : ¬w y := fun h => h.elim (absent shut.2.1 d) skip.2.1
    have nm : ¬w m := fun h => h.elim (absent shut.2.2 d) skip.2.2
    have prev := (idle Replay.consistent rest cols _ (absent shut.1 d)
      (absent shut.2.1 d)).mp model
    refine ⟨w,(idle Replay.consistent rest cols _ nx ny).mpr ⟨?_,join endpoints prev.2⟩,
      fun i h => .inr (inc i h),fun _ h => .inl h,ny,nm⟩
    rintro i (p|p) (q|q)
    · exact prev.1 _ p q
    · exact absent (by simpa using away _ q) d p
    · exact absent (away _ p) d q
    · exact ok _ p q
  · intro d
    simp only [table,expanded,List.nil_append,List.forall_mem_append]
    exact ⟨fun ⟨h,p,q⟩ => ⟨⟨h,p⟩,h,q⟩,fun ⟨⟨h,p⟩,_,q⟩ => ⟨h,p,q⟩⟩

/-- 先分出前三组私有行列，重算四条单现，再分出末组私有出口及公共条件组。
    逐步使用同一条可见关系作接口，保留每个预算下的双向可实现性。 -/
theorem chain {a b c d e f g h i j : Val A → Prop}
    (p : Gap visible a b 5) (q : Gap visible b c 4) (r : Gap visible c d 4)
    (s : Gap visible d e 1) (t : Gap visible e f 1) (w : Gap visible f g 1)
    (z : Gap visible g h 1) (last : Gap visible h i 4) (common : Gap visible i j 4) :
    Gap visible a j 25 :=
  (((((((p.trans q).trans r).trans s).trans t).trans w).trans z).trans last).trans common

end MedicalHarness.Unified.LayerCosts.Section.Free

/-! 有顶分量的精确可加性。同一候选可任意共用隐项。分别代入两组常量，
    第一份限制中保留的每条律，在第二份限制中都因后件固定为真而消失。 -/
namespace MedicalHarness.Unified.LayerCosts.Section.Component
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {A : Type} {visible old part rest : Val A → Prop} {f : Pin A}

/-- 只让顶内的可见项自由取值。 -/
def inside (p : Val A) : Pin A := ⟨fun _ => False,fun x => ¬p x⟩

/-- 顶为 f.yes。顶外全不取时得到 part，固定顶时得到 rest。
    可见关系必须真能合取恢复，余表一侧无须有顶。 -/
structure Split (visible old part rest : Val A → Prop) (f : Pin A) : Prop where
  top : old f.yes
  validLeft : ∀ v, visible v → visible ((inside f.yes).fill v)
  validRight : ∀ v, visible v → visible (f.fill v)
  left : part = projection visible old (inside f.yes)
  right : rest = projection visible old f
  join : ∀ v, old v ↔ part v ∧ rest v

private theorem below (p v : Val A) : sub ((inside p).fill v) p := by
  intro x h
  exact Classical.byContradiction ((h.resolve_left (fun e => e.elim)).2)

/-- 原律位置按列表计数，重复出现也逐个计。先筛出第一份保留的律，
    再证第二次删除的筛选在这张子表上恒真。 -/
private theorem disjoint {X : Type} (p q : Pin X) (rs : List (Law X))
    (pay : ∀ r ∈ rs, ¬p.drop r → q.drop r) :
    (p.rest rs).length ≤ (q.gone rs).length := by
  let keep (r : Law X) := !decide (p.drop r)
  let gone (r : Law X) := decide (q.drop r)
  have all : (rs.filter keep).filter gone = rs.filter keep := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨h,k⟩ := List.mem_filter.mp hr
    exact decide_eq_true (pay _ h (by simpa [keep] using k))
  have sub := (List.filter_sublist (l := rs) (p := keep)).filter gone
  rw [all] at sub
  simpa only [Pin.rest,Pin.gone,List.length_map] using sub.length_le

/-- 固定顶及其最小隐闭包，消失的律足以单独实现第一分量。
    只要求该分量的每个受限赋值落在顶内，无需对候选实现的结构作假设。 -/
theorem charged (s : Split visible old part rest f)
    {b : Alphabet} {rs : List (Clause A b.sym)} (e : Exact rs old visible b.legal) :
    Cost visible part (Outputs.removed b rs f).length := by
  let a := inside f.yes
  let deny : Val b.sym := fun z => ¬H rs f.yes z
  let p := a.both (hiddenPin b rs a deny)
  let q := f.both (hiddenPin b rs f fun _ => False)
  have live : old (a.fill f.yes) := by
    have eq : a.fill f.yes = f.yes := by
      funext x
      simp [a,inside,Pin.fill]
    exact eq.symm ▸ s.top
  have never (v) (_ : visible v) (_ : old (a.fill v)) (z) (hz : deny z) :
      ¬H rs (a.fill v) z := fun h => hz (h_mono rs (below f.yes v) z h)
  obtain ⟨left,_⟩ := restrict e a deny s.validLeft ⟨_,live⟩ never
  rw [s.left]
  refine ⟨b,p.rest rs,left,disjoint p q rs ?_⟩
  intro r hr keep
  have ready : contains (Sum.elim f.yes (H rs f.yes)) r.needs := by
    rintro (x|z) h
    · exact Classical.byContradiction fun no =>
        keep (.inr ⟨_,h,no,fun nil => nil.elim⟩)
    · apply Classical.byContradiction
      intro no
      have off : ¬H rs a.yes z :=
        fun h => no (h_mono rs (fun _ t => t.elim) z h)
      exact keep (.inr ⟨_,h,Or.inr no,off⟩)
  obtain ⟨t,g,on⟩ := e.model s.top r hr ready
  exact .inl ⟨_,g,on⟩

private theorem liveRight (s : Split visible old part rest f) : ∃ v, old (f.fill v) := by
  have eq : f.fill (fun _ => False) = f.yes := by funext x; simp [Pin.fill]
  exact ⟨_,eq.symm ▸ s.top⟩

/-- 逐预算的精确和式，不预设任一分量的最少费用已知。 -/
theorem additive (s : Split visible old part rest f) (n : Nat) :
    Cost visible old n ↔ ∃ k l, Cost visible part k ∧ Cost visible rest l ∧ k + l ≤ n := by
  constructor
  · rintro ⟨b,rs,e,size⟩
    obtain ⟨right,split⟩ := restrict e f (fun _ => False) s.validRight (liveRight s)
      (fun _ _ _ _ h => h.elim)
    rw [s.right]
    exact ⟨_,_,charged s e,⟨b,_,right,Nat.le_refl _⟩,Nat.le_trans (Nat.le_of_eq split) size⟩
  · rintro ⟨k,l,a,c,h⟩
    obtain ⟨b,rs,e,size⟩ := attach s.join a c
    exact ⟨b,rs,e,Nat.le_trans size h⟩

/-- 一侧达到已证下界后，可对任意候选使用同一可见截面，恰减该侧费用。 -/
theorem gap (s : Split visible old part rest f) {k : Nat}
    (upper : Cost visible part k) (lower : ∀ n, Cost visible part n → k ≤ n) :
    Gap visible old rest k := by
  apply discount
  · intro b rs e
    exact ⟨f,fun _ => False,s.validRight,liveRight s,fun _ _ _ _ h => h.elim,
      s.right,lower _ (charged s e)⟩
  · intro n plan
    rw [Nat.add_comm]
    exact attach s.join upper plan

/-- 固定顶为真，同时关闭其反号。 -/
def allOn (p : Val Int) : Pin Int := ⟨p,fun i => p (-i)⟩

/-- 所有读写项都在相容的顶中。顶内各律有后件，因此全取这些项就是模型。 -/
structure Top (p : Val Int) (block : List (Law Int)) : Prop where
  legal : Replay.consistent p
  support : ∀ r ∈ block, ∀ x, x ∈ r.needs ∨ r.gives = some x → p x
  positive : ∀ r ∈ block, ∃ x, r.gives = some x

/-- 只按原表检查。余表中既不出现顶内各项，也不出现它们的反号，
    且余表空赋值合法。后者由逐条前件非空保证，允许余表含拒绝律。 -/
theorem signed {p : Val Int} {block other : List (Law Int)}
    (top : Top p block) (apart : Panel.untouched (allOn p) other)
    (empty : ∀ r ∈ other, r.needs ≠ []) :
    Split Replay.consistent (table Replay.consistent (block ++ other))
      (table Replay.consistent block) (table Replay.consistent other) (allOn p) := by
  have hit (v : Val Int) (h : sub p v) : ∀ r ∈ block, obey v r := by
    intro r m _
    obtain ⟨x,g⟩ := top.positive r m
    exact ⟨x,g,h _ (top.support _ m _ (.inr g))⟩
  have idle (v : Val Int) (h : sub v p) : ∀ r ∈ other, obey v r := by
    intro r m on
    obtain ⟨x,k⟩ := List.exists_mem_of_ne_nil _ (empty r m)
    exact ((apart r m x (.inl k)).1 (h _ (on _ k))).elim
  have same : Panel.untouched (inside p) block := by
    intro r m i a
    exact ⟨fun h => h.elim,fun h => h (top.support r m i a)⟩
  have left (v) (legal : Replay.consistent v) : Replay.consistent ((inside p).fill v) :=
    fun i a b => legal i (a.resolve_left (fun t => t.elim)).1
      (b.resolve_left (fun t => t.elim)).1
  have right : ∀ v, Replay.consistent v → Replay.consistent ((allOn p).fill v) :=
    Panel.signed (fun i h => ⟨by simpa [allOn] using h,top.legal _ h⟩)
  refine ⟨⟨top.legal,List.forall_mem_append.mpr
      ⟨hit p (fun _ h => h),idle p (fun _ h => h)⟩⟩,left,right,?_,?_,?_⟩
  · funext v
    apply propext
    change table Replay.consistent block v ↔
      Replay.consistent v ∧ table Replay.consistent (block ++ other) ((inside p).fill v)
    simp only [table,List.forall_mem_append,Panel.preserved same v]
    exact ⟨fun ⟨h,a⟩ => ⟨h,left _ h,a,idle _ (below p v)⟩,fun ⟨h,_,a,_⟩ => ⟨h,a⟩⟩
  · funext v
    apply propext
    simp only [projection,table,List.forall_mem_append,Panel.preserved apart v]
    exact ⟨fun ⟨h,a⟩ => ⟨h,right _ h,hit _ (fun _ s => .inl s),a⟩,
      fun ⟨h,_,_,a⟩ => ⟨h,a⟩⟩
  · intro v
    simp only [table,List.forall_mem_append]
    exact ⟨fun ⟨h,a,b⟩ => ⟨⟨h,a⟩,h,b⟩,fun ⟨⟨h,a⟩,_,b⟩ => ⟨h,a,b⟩⟩

/-- 各有顶分量独立给出达到的上界和同数下界。沿列表逐分量分出费用，
    无顶余表保持原样。不同分量不必使用相同的下界判据。 -/
theorem family {I : Type} (items : List I) (rules : I → List (Law Int))
    (p : I → Val Int) (cost : I → Nat) (last : List (Law Int))
    (tops : ∀ i ∈ items, Top (p i) (rules i))
    (apart : items.Pairwise fun i j => Panel.untouched (allOn (p i)) (rules j))
    (outside : ∀ i ∈ items, Panel.untouched (allOn (p i)) last)
    (empty : ∀ r ∈ items.flatMap rules ++ last, r.needs ≠ [])
    (upper : ∀ i ∈ items, Cost Replay.consistent (table Replay.consistent (rules i)) (cost i))
    (lower : ∀ i ∈ items, ∀ n,
      Cost Replay.consistent (table Replay.consistent (rules i)) n → cost i ≤ n) :
    Gap Replay.consistent (table Replay.consistent (items.flatMap rules ++ last))
      (table Replay.consistent last) (items.map cost).sum := by
  induction items with
  | nil => intro n; simp
  | cons i items ih =>
    obtain ⟨away,sep⟩ := List.pairwise_cons.mp apart
    have tail : ∀ r ∈ items.flatMap rules ++ last, r.needs ≠ [] := by
      intro r hr
      apply empty
      rw [List.flatMap_cons,List.append_assoc]
      exact List.mem_append.mpr (.inr hr)
    have free : Panel.untouched (allOn (p i)) (items.flatMap rules ++ last) := by
      intro r m
      rcases List.mem_append.mp m with h|h
      · obtain ⟨j,hj,k⟩ := List.mem_flatMap.mp h
        exact away j hj r k
      · exact outside i List.mem_cons_self _ h
    have first := gap (signed (tops i List.mem_cons_self) free tail)
      (upper i List.mem_cons_self) (lower i List.mem_cons_self)
    have more := ih (fun j h => tops j (List.mem_cons_of_mem _ h)) sep
      (fun j h => outside j (List.mem_cons_of_mem _ h)) tail
      (fun j h => upper j (List.mem_cons_of_mem _ h))
      (fun j h => lower j (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons,List.append_assoc,List.map_cons,List.sum_cons]
    exact first.trans more

end MedicalHarness.Unified.LayerCosts.Section.Component

/-! 带外部条件的独占矩形。行、列均至少有两项时，恰好分出行数加列数条，
    当且仅当各行条件在余表中可同时给齐。各行可以使用不同的模型。 -/
namespace MedicalHarness.Unified.LayerCosts.Section.Rectangle
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {xs ys : List Int} {bg : Int → List Int} {rest : List (Law Int)}

def rows (xs : List Int) (bg : Int → List Int) := xs.map fun i => i :: bg i
def cols (ys : List Int) : List (Law Int) := ys.map fun i => ⟨[],some i⟩

/-- 每行的全部前件只用于推出各列，附加条件本身可以在余表任意共用。 -/
def whole (rest : List (Law Int)) (xs ys : List Int) (bg : Int → List Int) :=
  table Replay.consistent (expanded rest (rows xs bg) (cols ys))

def outside (xs ys : List Int) (i : Int) :=
  i ∉ xs ∧ i ∉ ys ∧ -i ∉ xs ∧ -i ∉ ys

structure Shape (rest : List (Law Int)) (xs ys : List Int) (bg : Int → List Int) : Prop where
  distinct : xs.Nodup
  unique : ys.Nodup
  many : 2 ≤ xs.length
  wide : 2 ≤ ys.length
  separate : ∀ i ∈ xs, i ∉ ys
  legal : Replay.consistent (fun i => i ∈ xs ∨ i ∈ ys)
  free : ∀ r ∈ rest, ∀ i, i ∈ r.needs ∨ r.gives = some i → outside xs ys i
  guards : ∀ x ∈ xs, ∀ i ∈ bg x, outside xs ys i

def live (rest : List (Law Int)) (xs : List Int) (bg : Int → List Int) :=
  ∀ x ∈ xs, ∃ v, table Replay.consistent rest v ∧ contains v (bg x)

theorem read (v : Val Int) : whole rest xs ys bg v ↔ table Replay.consistent rest v ∧
    ∀ x ∈ xs, v x → contains v (bg x) → ∀ y ∈ ys, v y := by
  simp only [whole,table,expanded,rows,cols,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map]
  have one (x y : Int) : obey v ⟨(x :: bg x) ++ [],some y⟩ ↔
      (v x → contains v (bg x) → v y) := by
    simp [obey,contains]
  simp only [one]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,fun x h p q y k => c x h y k p q⟩,
    fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,fun x h y k p q => c x h p q y k⟩⟩

private theorem restore (n : Nat) (plan : Cost Replay.consistent (table Replay.consistent rest) n)
    (xs ys : List Int) (bg : Int → List Int) :
    Cost Replay.consistent (whole rest xs ys bg) (n + (xs.length + ys.length)) := by
  have split (v) : whole rest xs ys bg v ↔ table Replay.consistent rest v ∧
      table Replay.consistent (expanded [] (rows xs bg) (cols ys)) v := by
    simp only [whole,table,expanded,List.nil_append,List.forall_mem_append]
    exact ⟨fun ⟨h,a,c⟩ => ⟨⟨h,a⟩,h,c⟩,fun ⟨⟨h,a⟩,_,c⟩ => ⟨h,a,c⟩⟩
  simpa only [rows,cols,List.length_map] using
    attach split plan (Panel.upper Replay.consistent (rows xs bg) (cols ys))

/-- 若一行背景在余表中无模型，整行都可删去，再接回其他行及各列。
    因此要求的精确差额会使余表的每份预算都能再减一条。 -/
theorem necessary (h : Gap Replay.consistent (whole rest xs ys bg)
    (table Replay.consistent rest) (xs.length + ys.length)) : live rest xs bg := by
  intro i hi
  apply Classical.byContradiction
  intro dead
  have eq : whole rest xs ys bg = whole rest (xs.erase i) ys bg := by
    funext v
    apply propext
    rw [read,read]
    constructor
    · rintro ⟨ok,all⟩
      exact ⟨ok,fun x hx => all x (List.mem_of_mem_erase hx)⟩
    · rintro ⟨ok,all⟩
      refine ⟨ok,?_⟩
      intro x hx on enabled
      have diff : x ≠ i := fun e => dead ⟨v,ok,e ▸ enabled⟩
      exact all x ((List.mem_erase_of_ne diff).mpr hx) on enabled
  have impossible (n : Nat) (plan : Cost Replay.consistent (table Replay.consistent rest) n) :
      False := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have p := restore n plan (xs.erase i) ys bg
      rw [←eq,List.length_erase_of_mem hi] at p
      obtain ⟨enough,less⟩ := (h _).mp p
      have := List.length_pos_of_mem hi
      exact ih _ (by omega) less
  have start := Panel.upper Replay.consistent [[]] rest
  have same : expanded [] [[]] rest = rest := by simp [expanded]
  rw [same] at start
  exact impossible _ start

private def frame (xs ys : List Int) (take : Val Int) : Pin Int :=
  ⟨take,fun i => ¬outside xs ys i⟩

private def pin (xs ys : List Int) := frame xs ys (· ∈ ys)

private theorem valid (d : Shape rest xs ys bg) {take : Val Int}
    (inside : ∀ i, take i → i ∈ xs ∨ i ∈ ys) :
    ∀ v, Replay.consistent v → Replay.consistent ((frame xs ys take).fill v) := by
  apply Panel.signed
  intro i h
  have a := inside i h
  refine ⟨?_,fun b => d.legal i a (inside _ b)⟩
  intro out
  have ne : i ∉ xs ∧ i ∉ ys := by simpa using out.2.2
  exact a.elim ne.1 ne.2

private theorem carry (d : Shape rest xs ys bg) {v w : Val Int}
    (same : ∀ i, outside xs ys i → (w i ↔ v i))
    (leg : Replay.consistent w) (ok : table Replay.consistent rest v) :
    table Replay.consistent rest w := by
  refine ⟨leg,?_⟩
  intro r m on
  obtain ⟨i,g,a⟩ := ok.2 _ m (fun i h => (same _ (d.free r m i (.inl h))).mp (on _ h))
  exact ⟨_,g,(same _ (d.free r m i (.inr g))).mpr a⟩

private theorem projected (d : Shape rest xs ys bg) :
    table Replay.consistent rest = projection Replay.consistent (whole rest xs ys bg) (pin xs ys) := by
  have free : Panel.untouched (pin xs ys) rest := by
    intro r m i h
    have out := d.free _ m i h
    exact ⟨out.2.1,fun block => block out⟩
  funext v
  apply propext
  rw [projection,read]
  constructor
  · rintro ⟨h,a⟩
    exact ⟨h,⟨valid d (fun _ p => .inr p) _ h,(Panel.preserved free v).mpr a⟩,
      fun _ _ _ _ _ m => .inl m⟩
  · exact fun ⟨h,⟨_,a⟩,_⟩ => ⟨h,(Panel.preserved free v).mp a⟩

private def scene (xs ys : List Int) (v : Int → Val Int) (x : Int) : Val Int :=
  (frame xs ys (fun i => i = x ∨ i ∈ ys)).fill (v x)

private theorem input (d : Shape rest xs ys bg) (v : Int → Val Int) {i : Int}
    (hi : i ∈ xs) (x : Int) : scene xs ys v x i ↔ i = x := by
  simp [scene,frame,Pin.fill,outside,hi,d.separate i hi]

private theorem unaltered {v : Int → Val Int} {i x : Int} (hx : x ∈ xs)
    (out : outside xs ys i) : scene xs ys v x i ↔ v x i := by
  have ne : i ≠ x := fun eq => out.1 (eq.symm ▸ hx)
  simp [scene,frame,Pin.fill,out,ne,out.2.1]

private theorem erase_ok {v : Val Int} (h : Replay.consistent v) (i : Int) :
    Replay.consistent (erase v i) := fun _ a b => h _ a.1 b.1

private def row (xs ys : List Int) (v : Int → Val Int) (x : Int) : Outputs.Row Int :=
  ⟨scene xs ys v x,some x⟩

/-- 清掉见证中所有私有位置及其反号，只补本行和全列。
    单撤目标列不合法，再撤本行恢复。其余行的可见条件不受影响。 -/
private theorem test (d : Shape rest xs ys bg) {v : Int → Val Int} {x y : Int}
    (hx : x ∈ xs) (hy : y ∈ ys)
    (ok : table Replay.consistent rest (v x)) (ready : contains (v x) (bg x)) :
    Outputs.Test (whole rest xs ys bg) Replay.consistent (pin xs ys) (row xs ys v x) y := by
  let m := scene xs ys v x
  have leg : Replay.consistent m := valid d (take := fun i => i = x ∨ i ∈ ys)
    (fun _ h => h.elim (fun e => .inl (e.symm ▸ hx)) Or.inr) _ ok.1
  have xy : x ≠ y := fun e => d.separate _ hx (e.symm ▸ hy)
  have all : whole rest xs ys bg m := (read _).mpr
    ⟨carry d (fun _ h => unaltered hx h) leg ok,fun _ _ _ _ _ h => .inl (.inr h)⟩
  have eq : put (erase m y) y = m := by
    funext i
    apply propext
    by_cases h : i = y
    · subst i
      exact iff_of_true (.inr rfl) (.inl (.inr hy))
    · simp [put,erase,h]
  have bad : ¬whole rest xs ys bg (erase m y) := by
    intro a
    have on : erase m y x := ⟨(input d v hx x).mpr rfl,xy⟩
    have g : contains (erase m y) (bg x) := by
      intro i hi
      have out := d.guards _ hx _ hi
      exact ⟨(unaltered hx out).mpr (ready _ hi),fun e => out.2.1 (e.symm ▸ hy)⟩
    exact ((read _).mp a |>.2 x hx on g y hy).2 rfl
  have back : whole rest xs ys bg (erase (erase m y) x) := by
    apply (read _).mpr
    refine ⟨carry d ?_ (erase_ok (erase_ok leg _) _) ok,?_⟩
    · intro i out
      have ix : i ≠ x := fun e => out.1 (e.symm ▸ hx)
      have iy : i ≠ y := fun e => out.2.1 (e.symm ▸ hy)
      have eqv := unaltered (v := v) hx out
      exact ⟨fun h => eqv.mp h.1.1,fun h => ⟨⟨eqv.mpr h,iy⟩,ix⟩⟩
    · intro i hi on
      exact (on.2 ((input d v hi x).mp on.1.1)).elim
  have off : (pin xs ys).off x := ⟨fun h => h.1 hx,d.separate _ hx⟩
  exact ⟨⟨bad,erase_ok leg _,eq.symm ▸ all,fun h => h.2 rfl⟩,back,Or.inl off⟩

theorem sufficient (d : Shape rest xs ys bg) (a : live rest xs bg) :
    Gap Replay.consistent (whole rest xs ys bg) (table Replay.consistent rest)
      (xs.length + ys.length) := by
  have pick (x : Int) : ∃ v, x ∈ xs →
      table Replay.consistent rest v ∧ contains v (bg x) := by
    by_cases h : x ∈ xs
    · obtain ⟨v,p⟩ := a _ h
      exact ⟨v,fun _ => p⟩
    · exact ⟨fun _ => False,fun yes => (h yes).elim⟩
  let v (x) := Classical.choose (pick x)
  have hv (x) (h : x ∈ xs) : table Replay.consistent rest (v x) ∧ contains (v x) (bg x) :=
    Classical.choose_spec (pick x) h
  have avoid {i j} (hi : i ∈ xs) (ne : i ≠ j) :
      Outputs.Avoid (pin xs ys) (row xs ys v i) (row xs ys v j) :=
    fun on => ne ((input d v hi j).mp on)
  have many := d.many
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by omega)
  have ev : Outputs.Evidence (whole rest xs ys bg) Replay.consistent (pin xs ys)
      (row xs ys v) xs ys (fun _ => xs) := by
    refine ⟨d.distinct,d.unique,fun _ h _ _ ne => .inl (avoid h ne),fun _ h => h,
      fun _ _ => ⟨i,hi⟩,fun _ _ => d.distinct,?_,?_⟩
    · exact fun _ hy x hx => ⟨hx,test d hx hy (hv x hx).1 (hv x hx).2⟩
    · intro _ _ x hx
      have two : 0 < (xs.erase x).length := by rw [List.length_erase_of_mem hx]; omega
      obtain ⟨j,h⟩ := List.exists_mem_of_length_pos two
      obtain ⟨ne,m⟩ := d.distinct.mem_erase_iff.mp h
      exact ⟨j,m,avoid hx ne.symm⟩
  apply discount
  · intro b rs e
    have start := (hv i hi).1
    rw [projected d] at start
    exact ⟨pin xs ys,fun _ => False,valid d (fun _ p => .inr p),⟨_,start.2⟩,
      fun _ _ _ _ h => h.elim,projected d,Outputs.full e ev d.wide⟩
  · exact fun n plan => restore n plan xs ys bg

/-- 每个预算的双向费用等式和“逐行背景有余表模型”等价。
    候选可用任意有限隐字母，允许隐环和额外的拒绝律。 -/
theorem gap_iff (d : Shape rest xs ys bg) :
    Gap Replay.consistent (whole rest xs ys bg) (table Replay.consistent rest)
      (xs.length + ys.length) ↔ live rest xs bg :=
  ⟨necessary,sufficient d⟩

end MedicalHarness.Unified.LayerCosts.Section.Rectangle
