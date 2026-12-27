import MedicalHarness.Unified.Irredundance

/-! 多层候选的支持路径。行模型和每列的反模型均取自原表。
    只用有限推导回查隐项，允许合取与环。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {A B I J : Type}

structure Block (A I : Type) where
  row : I → Val A
  col : Val A
  reject : A → Val A

def Block.near (d : Block A I) (y : A) : Val I := fun i => d.row i y

/-- 删去相邻行的列后，该赋值合法但违反原表。反模型包含所有非邻行，
    以及不同行交集里除本列以外的可见项。 -/
structure Block.Valid (d : Block A I) (old visible : Val A → Prop) : Prop where
  rows : ∀ i, old (d.row i)
  gap : ∀ y, d.col y → ∀ i, d.row i y →
    visible (erase (d.row i) y) ∧ ¬old (erase (d.row i) y)
  counter : ∀ y, d.col y → old (d.reject y) ∧ ¬d.reject y y
  outside : ∀ y, d.col y → ∀ i, ¬d.row i y → sub (d.row i) (d.reject y)
  shared : ∀ y, d.col y → ∀ i j, i ≠ j → sub (meet (erase (d.row i) y) (d.row j)) (d.reject y)

def ext (rs : List (Clause A B)) (v : Val A) := Sum.elim v (H rs v)

def Block.support (d : Block A I) (rs : List (Clause A B)) (z : A ⊕ B) : Val I :=
  fun i => ext rs (d.row i) z

def Block.start (d : Block A I) (rs : List (Clause A B)) (r : Clause A B) : Val I :=
  fun i => contains (ext rs (d.row i)) r.needs

/-- 同一对支持集只计一条严格升弧。显出口还要记录列。 -/
inductive Edge (I A : Type)
  | rise (s t : Val I)
  | out (s : Val I) (y : A)

inductive Reach (g : List (Edge I A)) (i : I) (n : Val I) : Val I → Prop
  | first : n i → Reach g i n (· = i)
  | trim {s t} : Reach g i n s → sub t s → t i → Reach g i n t
  | grow {s t} : Reach g i n s → Edge.rise s t ∈ g → sub s t → s ≠ t → sub t n → Reach g i n t

def Block.Covers (d : Block A I) (g : List (Edge I A)) :=
  ∀ y, d.col y → ∀ i, d.row i y → ∃ s, Reach g i (d.near y) s ∧ Edge.out s y ∈ g

def Block.edge (d : Block A I) (rs : List (Clause A B)) (r : Clause A B) :
    A ⊕ B → Edge I A
  | .inl y => .out (d.start rs r) y
  | .inr b => .rise (d.start rs r) (d.support rs (.inr b))

/-- 律须在挖列后的最小隐闭包上触发，且后件在该列反模型的最小扩充中缺失。 -/
def Block.Uses (d : Block A I) (rs : List (Clause A B)) (r : Clause A B) (a : Edge I A) :=
  ∃ i y z, d.col y ∧ d.row i y ∧ contains (ext rs (erase (d.row i) y)) r.needs ∧
    r.gives = some z ∧ ¬ext rs (d.reject y) z ∧ d.edge rs r z = a ∧
    match z with
    | .inl x => x = y
    | .inr b => d.start rs r ≠ d.support rs (.inr b)

variable {rs : List (Clause A B)} {d : Block A I} {r : Clause A B} {i : I} {y : A}
    {old visible : Val A → Prop} {hidden : Val B → Prop} {g : List (Edge I A)}

theorem Reach.inside {s n : Val I} (p : Reach g i n s) : s i ∧ sub s n := by
  induction p with
  | first hi => exact ⟨rfl,fun _ h => h.symm ▸ hi⟩
  | trim _ le hi ih => exact ⟨hi,fun j h => ih.2 j (le j h)⟩
  | grow _ _ le _ ok ih => exact ⟨le _ ih.1,ok⟩

theorem ext_mono (rs : List (Clause A B)) {v w : Val A} (le : sub v w) :
    sub (ext rs v) (ext rs w) := by
  rintro (x|b)
  · exact le x
  · exact h_mono rs le b

private theorem gives (e : Exact rs old visible hidden) {v : Val A}
    (ok : old v) (hr : r ∈ rs) {z : A ⊕ B} (head : r.gives = some z)
    (on : contains (ext rs v) r.needs) : ext rs v z := by
  obtain ⟨x,h,hx⟩ := e.model ok r hr on
  exact Option.some.inj (h.symm.trans head) ▸ hx

private theorem start_here (on : contains (ext rs (erase (d.row i) y)) r.needs) :
    d.start rs r i :=
  fun x h => ext_mono rs (fun _ p => p.1) x (on x h)

private theorem confined (v : d.Valid old visible) (col : d.col y) {z : A ⊕ B}
    (lost : ¬ext rs (d.reject y) z) : sub (d.support rs z) (d.near y) := by
  intro j hj
  exact Classical.byContradiction fun n => lost (ext_mono rs (v.outside y col j n) z hj)

/-- 每步至少有一项也缺于反模型。可见项只属于本行，隐项交给更短的推导。
    任意长的合取都能缩到本律的启动集，且当前行仍在其中。 -/
private theorem front (e : Exact rs old visible hidden) (v : d.Valid old visible)
    (col : d.col y) (cell : d.row i y) (hr : r ∈ rs) {z : A ⊕ B} (head : r.gives = some z)
    (on : contains (ext rs (erase (d.row i) y)) r.needs) (lost : ¬ext rs (d.reject y) z)
    (back : ∀ b, Sum.inr b ∈ r.needs → ¬H rs (d.reject y) b →
      Reach g i (d.near y) (d.support rs (.inr b))) :
    Reach g i (d.near y) (d.start rs r) := by
  have off : ¬contains (ext rs (d.reject y)) r.needs :=
    fun h => lost (gives e (v.counter y col).1 hr head h)
  obtain ⟨a,ha,miss⟩ : ∃ a ∈ r.needs, ¬ext rs (d.reject y) a := by
    simpa only [contains,Classical.not_forall,exists_prop] using off
  refine Reach.trim (s := d.support rs a) ?_ (fun _ h => h a ha) (start_here on)
  cases a with
  | inr b => exact back b ha miss
  | inl x =>
    have one : d.support rs (.inl x) = (· = i) := by
      funext j
      apply propext
      constructor
      · intro hj
        exact Classical.byContradiction fun n =>
          miss (v.shared y col i j (Ne.symm n) x ⟨on _ ha,hj⟩)
      · rintro rfl
        exact (show erase (d.row j) y x from on _ ha).1
    rw [one]
    exact .first cell

/-- 从缺列的显出口回查到单行。归纳的量是隐项的有限推导，未给层数上限。 -/
theorem paths (e : Exact rs old visible hidden) (v : d.Valid old visible)
    (keep : ∀ r ∈ rs, ∀ a, d.Uses rs r a → a ∈ g) : d.Covers g := by
  intro y col i cell
  have reach (b : B) (h : H rs (erase (d.row i) y) b) :
      ¬H rs (d.reject y) b → Reach g i (d.near y) (d.support rs (.inr b)) := by
    induction h with
    | step r b hr head f k ih =>
      intro lost
      have on := body.mpr ⟨f,k⟩
      have p := front e v col cell hr head on lost ih
      by_cases same : d.start rs r = d.support rs (.inr b)
      · exact same ▸ p
      exact .grow p (keep r hr _ ⟨i,y,_,col,cell,on,head,lost,rfl,same⟩)
        (fun j hj => gives e (v.rows j) hr head hj) same (confined v col lost)
  have restore : put (erase (d.row i) y) y = d.row i := by
    funext a
    apply propext
    constructor
    · rintro (h|rfl)
      · exact h.1
      · exact cell
    · intro h
      by_cases eq : a = y
      · exact .inr eq
      exact .inl ⟨h,eq⟩
  obtain ⟨leg,bad⟩ := v.gap y col i cell
  obtain ⟨r,hr,head,f,k⟩ := e.fire (x := y) bad leg (restore.symm ▸ v.rows i)
  have on := body.mpr ⟨f,k⟩
  have lost := (v.counter y col).2
  exact ⟨_,front e v col cell hr head on lost (fun b hb => reach b (k b hb)),
    keep r hr _ ⟨i,y,_,col,cell,on,head,lost,rfl,rfl⟩⟩

variable {a b : Edge I A}

/-- 一条律的启动集和后件支持不随所取路径改变。 -/
theorem Block.Uses.unique (u : d.Uses rs r a) (w : d.Uses rs r b) : a = b := by
  obtain ⟨_,_,z,_,_,_,h,_,rfl,_⟩ := u
  obtain ⟨_,_,z',_,_,_,h',_,rfl,_⟩ := w
  rw [Option.some.inj (h.symm.trans h')]

private theorem images {X R : Type} (rel : R → X → Prop)
    (one : ∀ r x y, rel r x → rel r y → x = y) (l : List R) :
    ∃ xs : List X, xs.Nodup ∧ ∀ x, x ∈ xs ↔ ∃ r ∈ l, rel r x := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,by simp⟩
  | cons r l ih =>
    obtain ⟨xs,nd,mem⟩ := ih
    have split (x) : (∃ t ∈ r :: l, rel t x) ↔ rel r x ∨ x ∈ xs := by
      simp [or_and_right,exists_or,mem]
    by_cases h : ∃ x, rel r x
    · obtain ⟨x,hx⟩ := h
      have eq (y) : rel r y ↔ y = x := ⟨fun hy => one r y x hy hx,fun f => f.symm ▸ hx⟩
      by_cases seen : x ∈ xs
      · refine ⟨xs,nd,fun y => ?_⟩
        rw [split,eq]
        exact ⟨Or.inr,fun z => z.elim (fun f => f.symm ▸ seen) id⟩
      exact ⟨x :: xs,List.nodup_cons.mpr ⟨seen,nd⟩,fun y => by rw [split,eq,List.mem_cons]⟩
    · exact ⟨xs,nd,fun x => by rw [split,or_iff_right (show ¬rel r x from fun t => h ⟨x,t⟩)]⟩

/-- 一块内只列不同的弧和出口，每个都有真实的产生律。 -/
structure Network (d : Block A I) (rs : List (Clause A B)) (g : List (Edge I A)) : Prop where
  distinct : g.Nodup
  covers : d.Covers g
  actual : ∀ a ∈ g, ∃ r ∈ rs, d.Uses rs r a

theorem network (e : Exact rs old visible hidden) (v : d.Valid old visible) :
    ∃ g, Network d rs g ∧ g.length ≤ rs.length := by
  obtain ⟨g,nd,mem⟩ := images (d.Uses rs) (fun _ _ _ u w => u.unique w) rs
  have all := paths e v (g := g) (fun r hr a u => (mem a).mpr ⟨r,hr,u⟩)
  have actual := fun a => (mem a).mp
  exact ⟨g,⟨nd,all,actual⟩,count nd (fun a r => d.Uses rs r a) actual
    (fun _ _ _ _ _ u w => u.unique w)⟩

/-- 若一份可见赋值已被各列反模型包含，所有在这份赋值上启动的律均不能计入。 -/
theorem Block.Uses.excludes (u : d.Uses rs r a) (e : Exact rs old visible hidden)
    (v : d.Valid old visible) (hr : r ∈ rs) {w : Val A}
    (inc : ∀ y, d.col y → sub w (d.reject y)) : ¬contains (ext rs w) r.needs := by
  obtain ⟨_,y,_,col,_,_,head,lost,_⟩ := u
  intro on
  exact lost (gives e (v.counter y col).1 hr head
    (fun z hz => ext_mono rs (inc y col) z (on z hz)))

theorem Block.Uses.not_paid (u : d.Uses rs r a) (e : Exact rs old visible hidden)
    (v : d.Valid old visible) (hr : r ∈ rs) {p : Probe A} {x : A} (add : p.insert = some x)
    (inc : ∀ y, d.col y → sub (put p.point x) (d.reject y)) : ¬p.pays rs r :=
  fun h => u.excludes e v hr inc (body.mpr ⟨fun _ hz => .inl (h.1.1 _ hz),h.2 _ add⟩)

/-- 试验点若与路径重合，其补项是本块的列，或某个指定撤项确实在行中出现。 -/
theorem Block.Uses.possible (u : d.Uses rs r a) {p : Probe A} (ok : p.good old visible)
    (pay : p.pays rs r) :
    (∃ x, p.insert = some x ∧ d.col x) ∨ ∃ x, p.remove x ∧ ∃ i, d.row i x := by
  obtain ⟨i,y,z,col,_,on,head,_,_,kind⟩ := u
  have used := pay.1.2
  rw [head] at used
  cases z with
  | inl x =>
    change x = y at kind
    obtain ⟨_,add,read⟩ := used
    obtain ⟨_,⟨z,h,_⟩|⟨z,h,_⟩⟩ := ok.2.2.1
    · exact .inl ⟨z,h,((add z h).trans kind).symm ▸ col⟩
    exact .inr ⟨z,h,i,(show erase (d.row i) y z from on _ (read z h)).1⟩
  | inr b =>
    obtain ⟨x,h,hx⟩ := used
    exact .inr ⟨x,h,i,(show erase (d.row i) y x from on _ hx).1⟩

/-- 指定撤项只在一行，补项又不在本块列内。若含这行的列至多再含固定的另一行，
    所有这样的试验点即使占了不同的隐律，也只能抵扣同一条严格升弧。 -/
theorem Block.Uses.one_rise (u : d.Uses rs r a) (v : d.Valid old visible) (hr : r ∈ rs)
    {p : Probe A} (pay : p.pays rs r) {x : A} (add : p.insert = some x) (off : ¬d.col x)
    {j k : I} (sole : ∀ b, p.remove b → ∀ i, d.row i b → i = j)
    (pair : ∀ y, d.col y → d.row j y → ∀ i, d.row i y → i = j ∨ i = k) :
    a = .rise (· = j) (fun i => i = j ∨ i = k) := by
  obtain ⟨i,y,z,col,cell,on,head,lost,rfl,kind⟩ := u
  have used := pay.1.2
  rw [head] at used
  cases z with
  | inl z =>
    change z = y at kind
    exact (off ((used.2.1 x add).trans kind |>.symm ▸ col)).elim
  | inr b =>
    obtain ⟨t,rem,read⟩ := used
    change d.start rs r ≠ d.support rs (.inr b) at kind
    have atRow (s) (hs : d.start rs r s) : s = j := sole t rem s (hs _ read)
    have ready := start_here on
    obtain rfl := atRow i ready
    have one : d.start rs r = (· = i) := by
      funext s
      exact propext ⟨atRow s,fun h => h.symm ▸ ready⟩
    have here : d.support rs (.inr b) i :=
      H.step r b hr head (body.mp ready).1 (body.mp ready).2
    have within (s) (hs : d.support rs (.inr b) s) : s = i ∨ s = k :=
      pair y col cell s (confined v col lost s hs)
    have other : d.support rs (.inr b) k := by
      apply Classical.byContradiction
      intro no
      apply kind
      rw [one]
      funext s
      exact propext ⟨fun h => h.symm ▸ here,
        fun hs => (within s hs).resolve_right (fun h => no (h ▸ hs))⟩
    have two : d.support rs (.inr b) = (fun s => s = i ∨ s = k) := by
      funext s
      exact propext ⟨within s,fun h => h.elim (fun q => q.symm ▸ here) (fun q => q.symm ▸ other)⟩
    rw [Block.edge,one,two]

/-- 先去掉指定的弧，再在剩余可用律中计数。允许多条已占律给同一条弧。 -/
theorem Network.cost (w : Network d rs g) (pool : List (Clause A B)) (waive : List (Edge I A))
    (account : ∀ r ∈ rs, ∀ a, d.Uses rs r a → r ∈ pool ∨ a ∈ waive) :
    g.length ≤ pool.length + waive.length := by
  let p := fun a => decide (a ∈ waive)
  have left : (g.filter p).length ≤ waive.length :=
    count (List.Nodup.sublist List.filter_sublist w.distinct) Eq
      (fun a ha => ⟨a,of_decide_eq_true (List.mem_filter.mp ha).2,rfl⟩)
      (fun _ _ _ _ _ u z => u.trans z.symm)
  have right : (g.filter (fun a => !p a)).length ≤ pool.length := by
    apply count (List.Nodup.sublist List.filter_sublist w.distinct) (fun a r => d.Uses rs r a)
    · intro a ha
      obtain ⟨mem,skip⟩ := List.mem_filter.mp ha
      obtain ⟨r,hr,u⟩ := w.actual a mem
      exact ⟨r,(account r hr a u).resolve_right (by simpa [p] using skip),u⟩
    exact fun _ _ _ _ _ u z => u.unique z
  have size := (List.filter_append_perm p g).length_eq
  rw [List.length_append] at size
  omega

variable {f : Block A J} {h : List (Edge J A)}

/-- 后块各列的反模型包含前块各行时，两块可以在同一份律表中合计。
    每个例外按去重后的弧或出口扣一次。 -/
theorem two_cost (e : Exact rs old visible hidden) (v : f.Valid old visible)
    (inc : ∀ i y, f.col y → sub (d.row i) (f.reject y))
    (left : Network d rs g) (right : Network f rs h)
    (pool : List (Clause A B)) (waive : List (Edge I A)) (skip : List (Edge J A))
    (first : ∀ r ∈ rs, ∀ a, d.Uses rs r a → r ∈ pool ∨ a ∈ waive)
    (second : ∀ r ∈ rs, ∀ a, f.Uses rs r a → r ∈ pool ∨ a ∈ skip) :
    g.length + h.length ≤ pool.length + waive.length + skip.length := by
  let p := fun r => decide (∃ a, d.Uses rs r a)
  have l := left.cost (pool.filter p) waive (by
    intro r hr a u
    exact (first r hr a u).imp_left (fun z => List.mem_filter.mpr
      ⟨z,decide_eq_true (show ∃ a, d.Uses rs r a from ⟨a,u⟩)⟩))
  have k := right.cost (pool.filter fun r => !p r) skip (by
    intro r hr a u
    have disjoint : ¬∃ b, d.Uses rs r b := by
      rintro ⟨_,i,_,_,_,_,on,_⟩
      exact u.excludes e v hr (inc i) (start_here on)
    exact (second r hr a u).imp_left (fun z => List.mem_filter.mpr ⟨z,by simp [p,disjoint]⟩))
  have size := (List.filter_append_perm p pool).length_eq
  rw [List.length_append] at size
  omega

end MedicalHarness.Unified.LayerCosts.SupportPath

/-! 同一邻域的列可成组，也可逐列作一组。只按实际弧与出口计数。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath
open Irredundance Irredundance.Factor
open scoped Classical

variable {A I : Type} {d : Block A I} {g : List (Edge I A)} {n : Val I} {ys : List A} {k : Nat}

/-- 仅按终点有无可能用于组外的列，区分共用弧和专属弧。 -/
def Block.other (d : Block A I) (ys : List A) (t : Val I) :=
  ∃ y, d.col y ∧ y ∉ ys ∧ sub t (d.near y)

noncomputable def Block.common (d : Block A I) (ys : List A) (g : List (Edge I A)) :=
  g.filter fun a => match a with
    | .rise _ t => decide (d.other ys t)
    | .out _ _ => false

noncomputable def Block.entries (d : Block A I) (ys : List A) (n : Val I) (g : List (Edge I A)) :=
  g.filterMap fun a => match a with
    | .rise s t => if sub t n ∧ ¬d.other ys t then some s else none
    | .out _ _ => none

noncomputable def exits (g : List (Edge I A)) (y : A) :=
  g.filterMap fun a => match a with
    | .rise _ _ => none
    | .out s x => if x = y then some s else none

/-- k 是只用共用弧和免费缩小时，覆盖全部邻行所需支持数的下界。 -/
def CoverBound (g : List (Edge I A)) (n : Val I) (k : Nat) :=
  ∀ l : List (Val I), (∀ i, n i → ∃ s ∈ l, Reach g i n s) → k ≤ l.length

private theorem cut (d : Block A I) (ys : List A) {i : I} {t : Val I}
    (path : Reach g i n t) :
    Reach (d.common ys g) i n t ∨ ∃ s ∈ d.entries ys n g, Reach (d.common ys g) i n s := by
  induction path with
  | first hi => exact .inl (.first hi)
  | trim _ subS hi ih => exact ih.imp_left (fun p => .trim p subS hi)
  | @grow s t _ arc le strict inc ih =>
    rcases ih with p|done
    · by_cases shared : d.other ys t
      · exact .inl (.grow p (List.mem_filter.mpr ⟨arc,decide_eq_true shared⟩) le strict inc)
      exact .inr ⟨s,List.mem_filterMap.mpr ⟨_,arc,if_pos ⟨inc,shared⟩⟩,p⟩
    exact .inr done

/-- 有专属弧时，整个邻域不可能包含在组外的列中。若至少需两个支持，
    初始单行也不等于整个邻域。因而只用共用弧绝不能到达整个邻域。 -/
private theorem proper (bound : CoverBound (d.common ys g) n k) (many : 1 < k)
    (localArc : (d.entries ys n g).length > 0) {i : I} {t : Val I}
    (path : Reach (d.common ys g) i n t) : t ≠ n := by
  induction path with
  | first hi =>
    intro eq
    have one : k ≤ [n].length := by
      apply bound
      intro j hj
      have h : j = i := (show (fun z => z = i) j from eq.symm ▸ hj)
      subst j
      exact ⟨_,List.mem_singleton.mpr eq,.first hi⟩
    exact (Nat.not_lt_of_ge one) many
  | @trim s t prev le _ ih =>
    intro eq
    subst t
    exact ih (funext fun j => propext ⟨prev.inside.2 j,le j⟩)
  | @grow s t _ arc _ _ _ _ =>
    intro eq
    subst t
    obtain ⟨y,col,out,inc⟩ : d.other ys n := of_decide_eq_true (List.mem_filter.mp arc).2
    have empty : d.entries ys n g = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      rintro (⟨u,w⟩|⟨_,_⟩) _
      · exact if_neg (fun h => h.2 ⟨y,col,out,fun j x => inc j (h.1 j x)⟩)
      rfl
    rw [empty] at localArc
    exact Nat.lt_irrefl _ localArc

private theorem sum_floor (ys : List A) (f : A → List (Val I)) (b : Nat)
    (each : ∀ y ∈ ys, b ≤ (f y).length) :
    ys.length * b ≤ (ys.flatMap f).length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have h := each y (by simp)
    have z := ih fun a ha => each a (by simp [ha])
    rw [List.length_cons,List.flatMap_cons,List.length_append,Nat.succ_mul]
    omega

private theorem arithmetic (ys : List A) (f : A → List (Val I)) (p k : Nat)
    (one : ∀ y ∈ ys, 1 ≤ (f y).length)
    (first : ∀ y ∈ ys, k ≤ p + (f y).length)
    (tight : 1 < k → 0 < p → ∀ y ∈ ys, (f y).length = 1 → k ≤ p) :
    min (ys.length * k) (ys.length + k) ≤ p + (ys.flatMap f).length := by
  have minL := Nat.min_le_left (ys.length * k) (ys.length + k)
  have minR := Nat.min_le_right (ys.length * k) (ys.length + k)
  have floors := sum_floor ys f 1 one
  rw [Nat.mul_one] at floors
  by_cases hk : k ≤ 1
  · have := Nat.mul_le_mul_left ys.length hk
    rw [Nat.mul_one] at this
    omega
  by_cases hp : p = 0
  · have := sum_floor ys f k (fun y hy => by simpa [hp] using first y hy)
    omega
  by_cases small : ys.length ≤ 1
  · cases ys with
    | nil => simp
    | cons y ys =>
      have nil : ys = [] := by simpa using small
      subst ys
      simpa using Nat.le_trans minL (by simpa using first y (by simp))
  by_cases pk : k ≤ p
  · omega
  by_cases close : k ≤ p + 1
  · have two := sum_floor ys f 2 (by
      intro y hy
      have h := one y hy
      have bad := tight (by omega) (by omega) y hy
      omega)
    omega
  have total := sum_floor ys f (k - p) (fun y hy => by have := first y hy; omega)
  have mul := Nat.mul_le_mul_right (k - p - 1) (show 2 ≤ ys.length by omega)
  rw [Nat.mul_sub ys.length, Nat.mul_one] at mul
  omega

/-- 取首条专属升弧的起点，或未用专属弧时的出口起点。若同列出口唯一，
    该起点等于整个邻域，专属弧非空且 k > 1 时只能在此前截断。 -/
theorem group_cost (cover : d.Covers g) (same : ∀ y ∈ ys, d.col y ∧ d.near y = n)
    (live : ∃ i, n i) (bound : CoverBound (d.common ys g) n k) :
    min (ys.length * k) (ys.length + k) ≤
      (d.entries ys n g).length + (ys.flatMap (exits g)).length := by
  have cell (y) (hy : y ∈ ys) (i) (hi : n i) : ∃ s ∈ exits g y, Reach g i n s := by
    obtain ⟨col,eq⟩ := same y hy
    obtain ⟨s,p,h⟩ := cover y col i (show d.near y i from eq.symm ▸ hi)
    exact ⟨s,List.mem_filterMap.mpr ⟨_,h,if_pos rfl⟩,eq ▸ p⟩
  obtain ⟨i,hi⟩ := live
  apply arithmetic
  · intro y hy
    obtain ⟨_,h,_⟩ := cell y hy i hi
    exact List.length_pos_of_mem h
  · intro y hy
    rw [←List.length_append]
    apply bound
    intro j hj
    obtain ⟨s,mem,p⟩ := cell y hy j hj
    rcases cut d ys p with done|⟨t,h,q⟩
    · exact ⟨s,List.mem_append.mpr (.inr mem),done⟩
    exact ⟨t,List.mem_append.mpr (.inl h),q⟩
  · intro many localArc y hy count
    obtain ⟨s,only⟩ := List.length_eq_one_iff.mp count
    have all (j) (hj : n j) : Reach g j n s := by
      obtain ⟨t,h,p⟩ := cell y hy j hj
      rw [only,List.mem_singleton] at h
      exact h ▸ p
    have full : s = n :=
      funext fun j => propext ⟨(all i hi).inside.2 j,fun hj => (all j hj).inside.1⟩
    apply bound
    intro j hj
    exact (cut d ys (all j hj)).resolve_left (fun p => proper bound many localArc p full)

/-- 一组只占专属升弧和本组的显出口。 -/
def Block.owns (d : Block A I) (ys : List A) (n : Val I) : Edge I A → Prop
  | .rise _ t => sub t n ∧ ¬d.other ys t
  | .out _ y => y ∈ ys

private theorem add_exit (g : List (Edge I A)) {s : Val I} {y : A} (nd : ys.Nodup) :
    (ys.flatMap (exits (.out s y :: g))).length =
      (ys.flatMap (exits g)).length + if y ∈ ys then 1 else 0 := by
  induction ys with
  | nil => simp
  | cons z ys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih rest]
    by_cases h : y = z
    · subst y
      simp [exits,fresh,Nat.add_comm,Nat.add_left_comm]
    simp [exits,h,Nat.add_assoc]

private theorem size (d : Block A I) (n : Val I) (g : List (Edge I A)) (nd : ys.Nodup) :
    (g.filter fun a => decide (d.owns ys n a)).length =
      (d.entries ys n g).length + (ys.flatMap (exits g)).length := by
  induction g with
  | nil =>
    have h : (ys.flatMap (exits ([] : List (Edge I A)))) = [] := by
      clear nd
      induction ys with
      | nil => rfl
      | cons z ys ih => exact ih
    simp [h,Block.entries]
  | cons a g ih =>
    cases a with
    | rise s t =>
      have eq : exits (.rise s t :: g) = exits g := rfl
      rw [eq]
      by_cases own : sub t n ∧ ¬d.other ys t
      · simp [Block.owns,Block.entries,own] at ih ⊢
        omega
      simp [Block.owns,Block.entries,own] at ih ⊢
      omega
    | out s y =>
      rw [add_exit g nd]
      by_cases own : y ∈ ys
      · simp [Block.owns,Block.entries,own] at ih ⊢
        omega
      simp [Block.owns,Block.entries,own] at ih ⊢
      omega

variable {C : Type}

private theorem partition {X : Type} (cs : List C) (l : List X) (p : C → X → Prop)
    (cost : C → Nat) (nd : cs.Nodup)
    (separate : ∀ c ∈ cs, ∀ b ∈ cs, c ≠ b → ∀ a, p c a → ¬p b a)
    (each : ∀ c ∈ cs, cost c ≤ (l.filter (fun a => decide (p c a))).length) :
    (cs.map cost).sum + (l.filter fun a => decide (∀ c ∈ cs, ¬p c a)).length ≤ l.length := by
  induction cs with
  | nil => simp; exact List.length_filter_le _ _
  | cons c cs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have smaller := ih rest
      (fun x hx y hy => separate x (by simp [hx]) y (by simp [hy]))
      (fun x hx => each x (by simp [hx]))
    let idle := l.filter fun a => decide (∀ b ∈ cs, ¬p b a)
    have split := (List.filter_append_perm (fun a => decide (p c a)) idle).length_eq
    have own : idle.filter (fun a => decide (p c a)) = l.filter (fun a => decide (p c a)) := by
      unfold idle
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases h : p c a
      · have none : ∀ b ∈ cs, ¬p b a := fun b hb =>
          separate c (by simp) b (by simp [hb]) (fun eq => fresh (eq.symm ▸ hb)) a h
        simpa [h] using none
      simp [h]
    have other : idle.filter (fun a => !decide (p c a)) =
        l.filter fun a => decide (∀ b ∈ c :: cs, ¬p b a) := by
      unfold idle
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases h : p c a <;> simp [h]
    rw [List.length_append,own,other] at split
    have first := each c (by simp)
    rw [List.map_cons,List.sum_cons]
    unfold idle at split
    omega

noncomputable def Block.remaining (d : Block A I) (cs : List C) (cols : C → List A)
    (area : C → Val I) (g : List (Edge I A)) :=
  g.filter fun a => decide (∀ c ∈ cs, ¬d.owns (cols c) (area c) a)

/-- 列组互不重复。先保留各组以外的弧，再给每组加上其费用。
    全按单列分组时，每组的费用就是相应的覆盖数下界。 -/
theorem groups_cost (cover : d.Covers g) (cs : List C) (cols : C → List A)
    (area : C → Val I) (floor : C → Nat) (nd : cs.Nodup)
    (groups : ∀ c ∈ cs, (cols c).Nodup ∧ cols c ≠ [] ∧ (∃ i, area c i) ∧
      ∀ y ∈ cols c, d.col y ∧ d.near y = area c)
    (sep : ∀ c ∈ cs, ∀ b ∈ cs, c ≠ b → ∀ y ∈ cols c, y ∉ cols b)
    (bound : ∀ c ∈ cs, CoverBound (d.remaining cs cols area g) (area c) (floor c)) :
    (cs.map fun c => min ((cols c).length * floor c) ((cols c).length + floor c)).sum +
      (d.remaining cs cols area g).length ≤ g.length := by
  have split (c) (hc : c ∈ cs) (b) (hb : b ∈ cs) (ne : c ≠ b)
      (t : Val I) (incl : sub t (area c)) : d.other (cols b) t := by
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (groups c hc).2.1
    obtain ⟨col,eq⟩ := (groups c hc).2.2.2 y hy
    exact ⟨y,col,sep c hc b hb ne y hy,eq.symm ▸ incl⟩
  apply partition cs g (fun c => d.owns (cols c) (area c)) _ nd
  · intro c hc b hb ne a own other
    cases a with
    | out s y => exact sep c hc b hb ne y own other
    | rise s t => exact other.2 (split c hc b hb ne t own.1)
  intro c hc
  obtain ⟨unique,_,live,same⟩ := groups c hc
  rw [size d _ _ unique]
  apply group_cost cover same live
  intro l all
  apply bound c hc
  intro i hi
  obtain ⟨s,hs,path⟩ := all i hi
  refine ⟨s,hs,?_⟩
  clear hs
  induction path with
  | first h => exact .first h
  | trim _ le h ih => exact .trim ih le h
  | @grow u t _ arc le strict incl ih =>
    obtain ⟨mem,shared⟩ := List.mem_filter.mp arc
    refine .grow ih (List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩) le strict incl
    intro b hb own
    by_cases eq : c = b
    · subst b
      exact own.2 (of_decide_eq_true shared)
    exact own.2 (split c hc b hb eq t incl)

end MedicalHarness.Unified.LayerCosts.SupportPath

namespace MedicalHarness.Unified.LayerCosts.SupportPath
open Irredundance

variable {A I : Type} {d : Block A I} {g : List (Edge I A)} {i j : I} {y : A}

/-- 从 i 出发的支持首次包含不同行 j 时，前一步必为在 i 行启动的严格升弧。 -/
theorem Reach.first_entry {n s : Val I} (p : Reach g i n s) (diff : i ≠ j) (last : s j) :
    ∃ u v, Edge.rise u v ∈ g ∧ u i ∧ ¬u j ∧ v j := by
  induction p with
  | first _ => exact (diff last.symm).elim
  | trim _ le _ ih => exact ih (le j last)
  | @grow u v prev arc _ _ _ ih =>
    by_cases here : u j
    · exact ih here
    exact ⟨u,v,arc,prev.inside.1,here,last⟩

/-- 先计的升弧终点均不含 j，先计出口不指向 y。新列 y 若同时含 i、j，
    至少另付两条。第二条若为隐律，必能在 i 行启动，故不能读 j 行独有的输入。 -/
theorem extra_column (cover : d.Covers g) (col : d.col y) (hi : d.row i y)
    (hj : d.row j y) (diff : i ≠ j) (old : Edge I A → Prop)
    (fresh : ∀ s, ¬old (.out s y)) (before : ∀ u v, old (.rise u v) → ¬v j) :
    ∃ a ∈ g, ∃ b ∈ g, a ≠ b ∧ ¬old a ∧ ¬old b ∧
      (∃ s, a = .out s y ∧ s i) ∧
      ((∃ t, b = .out t y ∧ t j) ∨ (∃ u v, b = .rise u v ∧ u i ∧ ¬u j ∧ v j)) := by
  obtain ⟨s,p,hs⟩ := cover y col i hi
  obtain ⟨t,q,ht⟩ := cover y col j hj
  by_cases same : s = t
  · subst t
    obtain ⟨u,v,h,a,b,c⟩ := p.first_entry diff q.inside.1
    exact ⟨_,hs,_,h,by simp,fresh s,fun o => before u v o c,⟨s,rfl,p.inside.1⟩,
      .inr ⟨u,v,rfl,a,b,c⟩⟩
  exact ⟨_,hs,_,ht,fun e => same (Edge.out.inj e).1,fresh s,fresh t,⟨s,rfl,p.inside.1⟩,
    .inl ⟨t,rfl,q.inside.1⟩⟩

end MedicalHarness.Unified.LayerCosts.SupportPath

/-! 列组交集至多两行时的支持路径下界。证书只列行、列和免计的行。
    不必枚举候选实现选用哪些隐升弧。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath
open Irredundance

namespace PairBudget

variable {A I X : Type}

structure Group (A I : Type) where
  cols : List A
  rows : List I
  free : List I := []
  deriving DecidableEq

def Group.area (c : Group A I) : Val I := (· ∈ c.rows)

/-- 单列按行数，多列按行数与列数之和计起。 -/
def Group.price (c : Group A I) :=
  if c.cols.length = 1 then c.rows.length else c.rows.length + c.cols.length

def lower (cs : List (Group A I)) : Nat :=
  (cs.map Group.price).sum - (cs.map (fun c => c.free.length)).sum / 2

section
variable [DecidableEq I]

def uses (cs : List (Group A I)) (i j : I) :=
  cs.filter (fun c => decide (i ∈ c.rows ∧ j ∈ c.rows ∧ i ∉ c.free))

/-- 有向行对至多在两组中收费。可将指定行免计，每免两次在总界扣一。 -/
def Good (cs : List (Group A I)) :=
  cs.Nodup ∧ ∀ c ∈ cs,
    c.cols.Nodup ∧ c.cols ≠ [] ∧ c.rows.Nodup ∧ c.rows ≠ [] ∧
    (c.cols.length = 1 ∨ 3 ≤ c.rows.length) ∧
    (∀ b ∈ cs, c ≠ b → (∀ y ∈ c.cols, y ∉ b.cols) ∧
      (c.rows.filter fun i => decide (i ∈ b.rows)).length ≤ 2) ∧
    ∀ i ∈ c.rows, ∀ j ∈ c.rows, i ≠ j → (uses cs i j).length ≤ 2

instance [DecidableEq A] (cs : List (Group A I)) : Decidable (Good cs) := by
  unfold Good
  infer_instance

end

open scoped Classical

private theorem size {xs ys : List X} (nd : xs.Nodup) (all : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length :=
  count nd Eq (fun x hx => ⟨x,all x hx,rfl⟩) (fun _ _ _ _ _ p q => p.trans q.symm)

private theorem single {xs : List X} (nd : xs.Nodup) {x : X} (all : ∀ y ∈ xs, y = x) :
    xs.length ≤ 1 :=
  size (ys := [x]) nd (fun y hy => List.mem_singleton.mpr (all y hy))

/-- 一项支持至多覆盖两行。若恰覆盖两行，两行都要付各自的首条升弧。 -/
private theorem packing (xs : List I) (ys : List X) (r : I → X → Prop) (paid : I → Bool)
    (nd : xs.Nodup) (all : ∀ i ∈ xs, ∃ y ∈ ys, r i y)
    (small : ∀ y, (xs.filter (fun i => decide (r i y))).length ≤ 2)
    (pair : ∀ i j y, r i y → r j y → i ≠ j → paid i) :
    2 * xs.length ≤ 2 * ys.length + (xs.filter paid).length := by
  induction ys generalizing xs with
  | nil =>
    have h : xs = [] := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨_,m,_⟩ := all i hi
      exact List.not_mem_nil m
    simp [h]
  | cons y ys ih =>
    let p := fun i => decide (r i y)
    let hit := xs.filter p
    let rest := xs.filter fun i => !p i
    have right : 2 * rest.length ≤ 2 * ys.length + (rest.filter paid).length := by
      apply ih _ (List.Nodup.sublist List.filter_sublist nd)
      · intro i hi
        obtain ⟨m,n⟩ := List.mem_filter.mp hi
        obtain ⟨z,hz,ok⟩ := all i m
        refine ⟨z, (List.mem_cons.mp hz).resolve_left ?_,ok⟩
        rintro rfl
        simp [p,ok] at n
      intro z
      exact Nat.le_trans ((List.filter_sublist (l := xs)).filter _).length_le (small z)
    have left : 2 * hit.length ≤ 2 + (hit.filter paid).length := by
      by_cases few : hit.length ≤ 1
      · omega
      have full : hit.filter paid = hit := by
        apply List.filter_eq_self.mpr
        intro i hi
        apply Classical.byContradiction
        intro no
        apply few
        apply single (List.Nodup.sublist List.filter_sublist nd) (x := i)
        intro j hj
        exact Classical.byContradiction fun ne => no (pair i j y
          (of_decide_eq_true (List.mem_filter.mp hi).2)
          (of_decide_eq_true (List.mem_filter.mp hj).2) (Ne.symm ne))
      rw [full]
      have h : hit.length ≤ 2 := small y
      omega
    have split : (hit ++ rest).Perm xs := List.filter_append_perm p xs
    have a := split.length_eq
    have b := (split.filter paid).length_eq
    rw [List.length_append] at a
    rw [List.filter_append,List.length_append] at b
    rw [List.length_cons]
    omega

variable {g : List (Edge I A)} {n s : Val I} {i : I}

/-- 从单行 i 开始的第一条严格升弧，不看同一行上另外可能使用的升弧。 -/
private def first (n : Val I) (i : I) (a : Edge I A) :=
  ∃ t, a = .rise (· = i) t ∧ sub t n ∧ ∃ j, t j ∧ i ≠ j

private theorem first_unique {a : Edge I A} {m : Val I} {j : I}
    (u : first n i a) (v : first m j a) : i = j := by
  obtain ⟨_,h,_⟩ := u
  obtain ⟨_,k,_⟩ := v
  have eq := (Edge.rise.inj (h.symm.trans k)).1
  exact (congrFun eq i).mp rfl

private theorem opened (p : Reach g i n s) :
    s = (· = i) ∨ ∃ a ∈ g, first n i a := by
  induction p with
  | first _ => exact .inl rfl
  | @trim u t _ le hi ih =>
    refine ih.imp_left fun eq => ?_
    rw [eq] at le
    exact funext fun j => propext ⟨le j,fun h => h.symm ▸ hi⟩
  | @grow u t _ mem le diff inc ih =>
    rcases ih with eq|done
    · subst u
      refine .inr ⟨_,mem,t,rfl,inc,?_⟩
      apply Classical.byContradiction
      intro no
      apply diff
      exact funext fun j => propext ⟨le j,fun h =>
        Classical.byContradiction fun ne => no ⟨j,h,Ne.symm ne⟩⟩
    exact .inr done

private noncomputable def active (n : Val I) (g : List (Edge I A)) (i : I) :=
  decide (∃ a ∈ g, first n i a)

private noncomputable def need (g : List (Edge I A)) (c : Group A I) :=
  c.rows.length - (c.rows.filter (active c.area g)).length / 2

private theorem reachable (c : Group A I) (nd : c.rows.Nodup)
    (two : ∀ u t, Edge.rise u t ∈ g → sub t c.area →
      (c.rows.filter (fun j => decide (t j))).length ≤ 2)
    (p : Reach g i c.area s) : (c.rows.filter (fun j => decide (s j))).length ≤ 2 := by
  induction p with
  | first _ =>
    exact Nat.le_trans (single (List.Nodup.sublist List.filter_sublist nd)
      (x := i) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)) (by decide)
  | trim _ le _ ih =>
    refine Nat.le_trans (size (List.Nodup.sublist List.filter_sublist nd) ?_) ih
    intro j h
    obtain ⟨m,f⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨m,decide_eq_true (le j (of_decide_eq_true f))⟩
  | grow _ mem _ _ inc _ => exact two _ _ mem inc

private theorem cover (c : Group A I) (nd : c.rows.Nodup)
    (two : ∀ u t, Edge.rise u t ∈ g → sub t c.area →
      (c.rows.filter (fun j => decide (t j))).length ≤ 2) :
    CoverBound g c.area (need g c) := by
  intro l all
  have h := packing c.rows l (fun j t => Reach g j c.area t) (active c.area g) nd all (by
    intro t
    by_cases ok : ∃ j, Reach g j c.area t
    · obtain ⟨_,p⟩ := ok
      refine Nat.le_trans (size (List.Nodup.sublist List.filter_sublist nd) ?_) (reachable c nd two p)
      intro j h
      obtain ⟨m,f⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨m,decide_eq_true
        (show Reach g j c.area t from of_decide_eq_true f).inside.1⟩
    have empty : (c.rows.filter fun j => decide (Reach g j c.area t)) = [] :=
      List.filter_eq_nil_iff.mpr (fun j _ f => ok ⟨j,of_decide_eq_true f⟩)
    rw [empty]
    exact Nat.zero_le _) (by
      intro j k t u v diff
      apply decide_eq_true
      refine (opened u).resolve_left fun eq => ?_
      rw [eq] at v
      exact diff v.inside.1.symm)
  unfold need
  omega

variable [DecidableEq I] {cs : List (Group A I)}

private noncomputable def charged (c : Group A I) (a : Edge I A) :=
  decide (∃ i ∈ c.rows, i ∉ c.free ∧ first c.area i a)

private theorem charge (c : Group A I) (nd : c.rows.Nodup) (g : List (Edge I A)) :
    (c.rows.filter (active c.area g)).length ≤ c.free.length + (g.filter (charged c)).length := by
  let xs := c.rows.filter (active c.area g)
  let p := fun i => decide (i ∈ c.free)
  have unique : xs.Nodup := List.Nodup.sublist List.filter_sublist nd
  have left : (xs.filter p).length ≤ c.free.length :=
    size (List.Nodup.sublist List.filter_sublist unique)
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have right : (xs.filter (fun i => !p i)).length ≤ (g.filter (charged c)).length := by
    apply count (List.Nodup.sublist List.filter_sublist unique) (first c.area)
    · intro i h
      obtain ⟨h,no⟩ := List.mem_filter.mp h
      obtain ⟨m,yes⟩ := List.mem_filter.mp h
      obtain ⟨a,mem,f⟩ : ∃ a ∈ g, first c.area i a := of_decide_eq_true yes
      exact ⟨a,List.mem_filter.mpr ⟨mem,decide_eq_true ⟨i,m,by simpa [p] using no,f⟩⟩,f⟩
    exact fun _ _ _ _ _ => first_unique
  have split := (List.filter_append_perm p xs).length_eq
  rw [List.length_append] at split
  change xs.length ≤ _
  omega

private theorem price (c : Group A I) (g : List (Edge I A)) (nd : c.rows.Nodup)
    (live : c.cols ≠ []) (shape : c.cols.length = 1 ∨ 3 ≤ c.rows.length) :
    2 * c.price ≤ 2 * min (c.cols.length * need g c) (c.cols.length + need g c) +
      c.free.length + (g.filter (charged c)).length := by
  have budget := charge c nd g
  have cap := List.length_filter_le (active c.area g) c.rows
  by_cases one : c.cols.length = 1
  · simp only [Group.price,one,if_true,Nat.one_mul,need]
    omega
  have rows := shape.resolve_left one
  have cols := List.length_pos_iff.mpr live
  have big : 2 ≤ need g c := by unfold need; omega
  have enough : c.cols.length + need g c ≤ c.cols.length * need g c := by
    have mul := Nat.mul_le_mul_right (need g c - 1) (show 2 ≤ c.cols.length by omega)
    rw [Nat.mul_sub c.cols.length,Nat.mul_one] at mul
    omega
  rw [Nat.min_eq_right enough,Group.price,if_neg one]
  unfold need
  omega

/-- 在同一条弧上，起行与任取的另一终行都固定。只须核查这一行对的出现次数。 -/
private theorem at_most_two (ok : Good cs) (a : Edge I A) :
    (cs.filter (fun c => charged c a)).length ≤ 2 := by
  by_cases hit : ∃ c ∈ cs, charged c a
  · obtain ⟨c,hc,seen⟩ := hit
    obtain ⟨i,hi,_,drive⟩ : ∃ i ∈ c.rows, i ∉ c.free ∧ first c.area i a :=
      of_decide_eq_true seen
    obtain ⟨t,eq,inc,j,hj,ne⟩ := drive
    have quota := (ok.2 c hc).2.2.2.2.2.2 i hi j (inc j hj) ne
    refine Nat.le_trans (size (List.Nodup.sublist List.filter_sublist ok.1) ?_) quota
    intro b hb
    obtain ⟨m,x⟩ := List.mem_filter.mp hb
    obtain ⟨k,hk,paid,v⟩ : ∃ k ∈ b.rows, k ∉ b.free ∧ first b.area k a :=
      of_decide_eq_true x
    have id : i = k := first_unique (n := c.area) ⟨t,eq,inc,j,hj,ne⟩ v
    subst k
    obtain ⟨u,f,le,_⟩ := v
    obtain rfl := (Edge.rise.inj (eq.symm.trans f)).2
    exact List.mem_filter.mpr ⟨m,decide_eq_true ⟨hk,le j hj,paid⟩⟩
  have empty : cs.filter (fun c => charged c a) = [] :=
    List.filter_eq_nil_iff.mpr (fun c h u => hit ⟨c,h,u⟩)
  rw [empty]
  exact Nat.zero_le _

private theorem total (ok : Good cs) (g : List (Edge I A)) :
    (cs.map fun c => (g.filter (charged c)).length).sum ≤ 2 * g.length := by
  induction g with
  | nil =>
    have z (l : List (Group A I)) : (l.map fun _ => (0 : Nat)).sum = 0 := by
      induction l <;> simp_all only [List.map_cons,List.sum_cons,Nat.zero_add,List.map_nil,List.sum_nil]
    simp [z]
  | cons a g ih =>
    have add (l : List (Group A I)) :
        (l.map fun c => ((a :: g).filter (charged c)).length).sum =
        (l.map fun c => (g.filter (charged c)).length).sum +
          (l.filter (fun c => charged c a)).length := by
      induction l with
      | nil => rfl
      | cons c cs prev =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,prev]
        by_cases h : charged c a <;> simp [h] <;> omega
    have bound := at_most_two ok a
    rw [add,List.length_cons]
    omega

private theorem sum_price (ok : Good cs) (g : List (Edge I A)) :
    2 * (cs.map Group.price).sum ≤
    2 * (cs.map fun c => min (c.cols.length * need g c) (c.cols.length + need g c)).sum +
      (cs.map fun c => c.free.length).sum + 2 * g.length := by
  have add (l : List (Group A I)) (inside : ∀ c ∈ l, c ∈ cs) :
      2 * (l.map Group.price).sum ≤
      2 * (l.map fun c => min (c.cols.length * need g c) (c.cols.length + need g c)).sum +
        (l.map fun c => c.free.length).sum + (l.map fun c => (g.filter (charged c)).length).sum := by
    induction l with
    | nil => simp
    | cons c l ih =>
      obtain ⟨_,live,nd,_,shape,_⟩ := ok.2 c (inside c List.mem_cons_self)
      have h := price c g nd live shape
      have t := ih fun x hx => inside x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons,List.sum_cons]
      omega
  have h := add cs (fun _ m => m)
  have t := total ok g
  omega

variable {d : Block A I}

/-- 原表实际取出的列组可只占整块的一部分。只需核各行集和证书一致；
    任何能覆盖这些邻格的图都满足下界。 -/
theorem bound (ok : Good cs) (paths : d.Covers g)
    (matchRows : ∀ c ∈ cs, ∀ y ∈ c.cols, d.col y ∧ d.near y = c.area) :
    lower cs ≤ g.length := by
  let b : Block A I := {d with col := fun y => ∃ c ∈ cs, y ∈ c.cols}
  have covers : b.Covers g := by
    rintro y ⟨c,hc,hy⟩
    exact paths y (matchRows c hc y hy).1
  let shared := b.remaining cs Group.cols Group.area g
  have base : (cs.map fun c => min (c.cols.length * need shared c)
      (c.cols.length + need shared c)).sum + shared.length ≤ g.length := by
    apply groups_cost covers cs Group.cols Group.area (need shared) ok.1
    · intro c hc
      obtain ⟨cols,live,_,present,_⟩ := ok.2 c hc
      exact ⟨cols,live,List.exists_mem_of_ne_nil _ present,
        fun y hy => ⟨⟨c,hc,hy⟩,(matchRows c hc y hy).2⟩⟩
    · intro c hc e he ne
      exact ((ok.2 c hc).2.2.2.2.2.1 e he ne).1
    · intro c hc
      obtain ⟨_,_,nd,_,_,apart,_⟩ := ok.2 c hc
      apply cover c nd
      intro u t arc le
      have pooled : b.other c.cols t := by
        apply Classical.byContradiction
        intro no
        have notUsed : ∀ e ∈ cs, ¬b.owns e.cols e.area (.rise u t) :=
          of_decide_eq_true (List.mem_filter.mp arc).2
        exact notUsed c hc ⟨le,no⟩
      obtain ⟨y,⟨e,he,hy⟩,out,inc⟩ := pooled
      have ne : c ≠ e := fun h => out (h.symm ▸ hy)
      have small := (apart e he ne).2
      have eq : b.near y = e.area := (matchRows e he y hy).2
      rw [eq] at inc
      refine Nat.le_trans (size (List.Nodup.sublist List.filter_sublist nd) ?_) small
      intro j h
      obtain ⟨m,x⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨m,decide_eq_true (inc j (of_decide_eq_true x))⟩
  have priceAll := sum_price ok shared
  unfold lower
  omega

/-! 证书中的行名是实际输入，列名是原表的有号后件。首块与较早余表
    仅有两组的列数不同。在第一组免计 33830、33831 两行，消去行对的第三次收费。 -/
def nine (earlier : Bool) : List (Group Int Int) := [
  ⟨[-33834,-33833,33825],[33827,33830,33831,33832],[33830,33831]⟩,
  ⟨[35219,35221],[33830,33831,34973,35028],[]⟩,
  ⟨[38032,38034] ++ (if earlier then [38035] else []),[33831,34973,38033],[]⟩,
  ⟨[38719,38722] ++ (if earlier then [38723] else []),[33830,33831,38720,38721],[]⟩]

def ten : List (Group Int Int) := [
  ⟨[35745],[6434,-2971,6917,36489,-24082,56795],[]⟩,
  ⟨[36518],[6434,-2971],[]⟩, ⟨[36519],[-2971,6917],[]⟩,
  ⟨[36523],[36524,-24082],[]⟩, ⟨[36526],[6917,36489],[]⟩,
  ⟨[39199],[6917,36524,-24082,39200],[]⟩,
  ⟨[56796],[56795,56800],[]⟩, ⟨[56797],[56795,56800],[]⟩,
  ⟨[58215],[39200,35505],[]⟩, ⟨[58217],[39200,35505],[]⟩]

/-- 各块共用同一判据。六行四列只计前三列，末列另按首次进入第六行的升弧与出口计费。
    三行六列在三行共用的列组内免计三次，整数总界只扣一条。 -/
def panels : List (List (Group Int Int) × Nat) := [
  (nine false,23), (ten,26), (nine true,25),
  ([⟨[57604,57606],[49219,49490,49491,49492,49496],[]⟩,
    ⟨[62141],[49219,49490],[]⟩],9),
  ([⟨[33966],[34973,35505,31900],[]⟩, ⟨[38416],[34973,35505],[]⟩,
    ⟨[38417],[34973,35505],[34973,35505]⟩, ⟨[38419],[34973,35505],[34973,35505]⟩],7),
  ([⟨[36130],[36131,35215],[]⟩, ⟨[36135],[36131,35215],[]⟩,
    ⟨[36032],[35215,36008],[]⟩, ⟨[36033],[35215,36008],[]⟩,
    ⟨[38278,38602],[36131,35215,36008],[36131,35215,36008]⟩],12),
  ([⟨[12628],[12552,12640,12651,12499],[]⟩, ⟨[12630],[12552,12499],[12552,12499]⟩,
    ⟨[12637],[12574,12476],[12574,12476]⟩, ⟨[12638],[12574,12654],[]⟩,
    ⟨[12641],[12640,12651],[]⟩, ⟨[12646],[12595,12654],[]⟩,
    ⟨[13047,13048],[12519,12476,12595],[]⟩, ⟨[13054],[12519,12595,12574],[]⟩,
    ⟨[13271],[12499,12552],[]⟩, ⟨[13491],[12476,12595,12574],[]⟩,
    ⟨[13492],[12476,12574],[]⟩, ⟨[13718],[12595,12552],[]⟩],29)]

set_option maxRecDepth 4096 in
theorem checked : ∀ p ∈ panels, Good p.1 ∧ lower p.1 = p.2 := by
  decide +kernel

theorem certified {d : Block Int Int} {g : List (Edge Int Int)}
    {p : List (Group Int Int) × Nat} (entry : p ∈ panels) (paths : d.Covers g)
    (matchRows : ∀ c ∈ p.1, ∀ y ∈ c.cols, d.col y ∧ d.near y = c.area) :
    p.2 ≤ g.length := by
  obtain ⟨ok,eq⟩ := checked p entry
  rw [←eq]
  exact bound ok paths matchRows

end PairBudget
end MedicalHarness.Unified.LayerCosts.SupportPath
