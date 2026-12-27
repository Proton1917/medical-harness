import MedicalHarness.Unified.Irredundance

/-! 固定可见项时的删律和独立块接回。任意有限隐项，正反不能同取，允许均未取。
    隐项的有限推导已由 Factor.H 给出。不按层号限制规则，也不由环自行补值。 -/
namespace MedicalHarness.Unified.LayerCosts.Section
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {A B C : Type}

/-- 有号隐项的有限表。互反关系是无不动点的对合。 -/
structure Alphabet where
  sym : Type
  neg : sym → sym
  flip : ∀ a, neg (neg a) = a
  different : ∀ a, neg a ≠ a
  names : List sym
  full : ∀ a, a ∈ names

def Alphabet.legal (b : Alphabet) (w : Val b.sym) := ∀ z, w z → ¬w (b.neg z)

structure Pin (A : Type) where
  yes : Val A
  no : Val A

def Pin.off (f : Pin A) (x : A) := f.no x ∧ ¬f.yes x
def Pin.fill (f : Pin A) (v : Val A) : Val A := fun x => f.yes x ∨ (v x ∧ ¬f.no x)
def Pin.both (f : Pin A) (k : Pin B) : Pin (A ⊕ B) :=
  ⟨Sum.elim f.yes k.yes, Sum.elim f.no k.no⟩

/-- 只在后件已真或有前件已关时删除。关闭后件但前件未关，须保留拒绝律。 -/
def Pin.drop (f : Pin A) (r : Law A) :=
  (∃ x, r.gives = some x ∧ f.yes x) ∨ (∃ x ∈ r.needs, f.off x)

noncomputable def Pin.reduce (f : Pin A) (r : Law A) : Law A :=
  ⟨r.needs.filter (fun x => decide (¬f.yes x)), r.gives.filter (fun x => decide (¬f.off x))⟩

noncomputable def Pin.rest (f : Pin A) (rs : List (Law A)) :=
  (rs.filter (fun r => !decide (f.drop r))).map f.reduce

noncomputable def Pin.gone (f : Pin A) (rs : List (Law A)) :=
  rs.filter (fun r => decide (f.drop r))

private theorem cut_law (f : Pin A) (r : Law A) (v : Val A) (keep : ¬f.drop r) :
    obey v (f.reduce r) ↔ obey (f.fill v) r := by
  have ready : contains v (f.reduce r).needs ↔ contains (f.fill v) r.needs := by
    constructor
    · intro ok x hx
      by_cases y : f.yes x
      · exact .inl y
      exact .inr ⟨ok x (List.mem_filter.mpr ⟨hx,decide_eq_true y⟩),
        fun n => keep (.inr ⟨x,hx,n,y⟩)⟩
    · intro ok x hx
      obtain ⟨mem,n⟩ := List.mem_filter.mp hx
      exact ((ok x mem).resolve_left (of_decide_eq_true n)).1
  unfold obey
  rw [ready]
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨x,h,hx⟩
    obtain ⟨eq,a⟩ := Option.filter_eq_some_iff.mp h
    exact ⟨x,eq,.inr ⟨hx,fun n =>
      of_decide_eq_true a ⟨n,fun y => keep (.inl ⟨x,eq,y⟩)⟩⟩⟩
  · rintro ⟨x,h,yes|⟨hx,no⟩⟩
    · exact (keep (.inl ⟨x,h,yes⟩)).elim
    exact ⟨x,Option.filter_eq_some_iff.mpr ⟨h,decide_eq_true (show ¬f.off x from
      fun k => no k.1)⟩,hx⟩

private theorem cut_all (f : Pin A) (rs : List (Law A)) (v : Val A) :
    (∀ r ∈ f.rest rs, obey v r) ↔ ∀ r ∈ rs, obey (f.fill v) r := by
  constructor
  · intro ok r hr
    by_cases d : f.drop r
    · intro a
      rcases d with ⟨x,h,y⟩|⟨x,h,n,p⟩
      · exact ⟨x,h,.inl y⟩
      exact (((a x h).resolve_left p).2 n).elim
    apply (cut_law f r v d).mp
    exact ok _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [d]⟩,rfl⟩)
  · intro ok r h
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,n⟩ := List.mem_filter.mp m
    exact (cut_law f q v (by simpa using n)).mpr (ok q m)

private theorem cut_size (f : Pin A) (rs : List (Law A)) :
    (f.gone rs).length + (f.rest rs).length = rs.length := by
  simpa [Pin.gone,Pin.rest] using (List.filter_append_perm (fun r => decide (f.drop r)) rs).length_eq

variable {b : Alphabet} {rs : List (Clause A b.sym)} {old visible : Val A → Prop}

/-- 任意固定项都会产生 H(yes)。另关的隐项必须在截面上每个合法模型的
    最小隐闭包中都不可达。默认为不关任何额外项。 -/
def hiddenPin (b : Alphabet) (rs : List (Clause A b.sym)) (f : Pin A) (deny : Val b.sym) :
    Pin b.sym := ⟨H rs f.yes,fun x => H rs f.yes (b.neg x) ∨ deny x⟩

def projection (visible old : Val A → Prop) (f : Pin A) (v : Val A) :=
  visible v ∧ old (f.fill v)

private theorem least_ok (e : Exact rs old visible b.legal) {v} (m : old v) :
    b.legal (H rs v) := by
  obtain ⟨_,w,h,ok⟩ := (e.iff v).mp m
  exact e.down _ w h (h_sound ok)

/-- 不改隐字母及其相斥背景。把必取的隐闭包直接代入，逐可见赋值双向恢复。 -/
theorem restrict (e : Exact rs old visible b.legal) (f : Pin A) (deny : Val b.sym)
    (valid : ∀ v, visible v → visible (f.fill v))
    (live : ∃ v, old (f.fill v))
    (never : ∀ v, visible v → old (f.fill v) → ∀ x, deny x → ¬H rs (f.fill v) x) :
    let p := f.both (hiddenPin b rs f deny)
    Exact (p.rest rs) (projection visible old f) visible b.legal ∧
      (p.gone rs).length + (p.rest rs).length = rs.length := by
  let k := hiddenPin b rs f deny
  have incl (v : Val A) : sub k.yes (H rs (f.fill v)) :=
    h_mono rs (fun _ h => .inl h)
  obtain ⟨sample,m⟩ := live
  have consistent : b.legal k.yes := e.down _ _ (least_ok e m) (incl sample)
  have fill_ok (w) (hw : b.legal w) : b.legal (k.fill w) := by
    rintro x (hx|⟨xw,nx⟩) (hn|⟨nw,nn⟩)
    · exact consistent x hx hn
    · exact nn (.inl (by rw [b.flip]; exact hx))
    · exact nx (.inl hn)
    · exact hw x xw nw
  have exact_fill (v w) : Sum.elim (f.fill v) (k.fill w) =
      (f.both k).fill (Sum.elim v w) := by funext x; cases x <;> rfl
  refine ⟨⟨e.down,?_⟩,cut_size _ _⟩
  intro v
  constructor
  · rintro ⟨hv,model⟩
    have leg := least_ok e model
    refine ⟨hv,H rs (f.fill v),leg,?_⟩
    have fixed : k.fill (H rs (f.fill v)) = H rs (f.fill v) := by
      funext z
      apply propext
      constructor
      · exact fun h => h.elim (incl v z) And.left
      · exact fun h => .inr ⟨h,fun n =>
          n.elim (fun other => leg z h (incl v _ other)) (fun bad => never v hv model z bad h)⟩
    apply (cut_all (f.both k) rs (Sum.elim v (H rs (f.fill v)))).mpr
    rw [←exact_fill,fixed]
    exact e.model model
  · rintro ⟨hv,w,hw,all⟩
    refine ⟨hv,(e.iff _).mpr ⟨valid v hv,k.fill w,fill_ok w hw,?_⟩⟩
    unfold Models
    rw [exact_fill]
    exact (cut_all _ _ _).mp all

/-- 一份实现只需不超过给定费用。量化任意有限隐字母表，不固定标记数和解释。 -/
def Cost (visible old : Val A → Prop) (n : Nat) :=
  ∃ b : Alphabet, ∃ rs : List (Clause A b.sym), Exact rs old visible b.legal ∧ rs.length ≤ n

/-- 同一截面内须能指明至少 k 个互不重用的删除位置。截面及另关隐项
    可以随待比较实现改变，截面上的可见关系 small 必须事先固定。 -/
def Removal (visible old small : Val A → Prop) (k : Nat) :=
  ∀ (b : Alphabet) (rs : List (Clause A b.sym)), Exact rs old visible b.legal →
    ∃ (f : Pin A) (deny : Val b.sym),
    (∀ v, visible v → visible (f.fill v)) ∧ (∃ v, old (f.fill v)) ∧
    (∀ v, visible v → old (f.fill v) → ∀ x, deny x → ¬H rs (f.fill v) x) ∧
    small = projection visible old f ∧ k ≤ ((f.both (hiddenPin b rs f deny)).gone rs).length

def Gap (visible old small : Val A → Prop) (k : Nat) :=
  ∀ n, Cost visible old n ↔ k ≤ n ∧ Cost visible small (n-k)

variable {small part last : Val A → Prop} {k l : Nat}

/-- 删律给出一个方向，反向须有一套对任意余表实现都适用的接回构造。 -/
theorem discount (cut : Removal visible old small k)
    (restore : ∀ m, Cost visible small m → Cost visible old (m+k)) :
    Gap visible old small k := by
  intro n
  constructor
  · rintro ⟨b,rs,e,size⟩
    obtain ⟨f,d,valid,live,never,eq,nk⟩ := cut b rs e
    obtain ⟨next,split⟩ := restrict e f d valid live never
    rw [eq]
    refine ⟨by omega,b,_,next,?_⟩
    omega
  · rintro ⟨le,plan⟩
    simpa only [Nat.sub_add_cancel le] using restore _ plan

private def join (b c : Alphabet) : Alphabet where
  sym := b.sym ⊕ c.sym
  neg := Sum.map b.neg c.neg
  flip := by rintro (x|x) <;> simp [Sum.map, b.flip, c.flip]
  different := by rintro (x|x) <;> simp [Sum.map,b.different,c.different]
  names := b.names.map Sum.inl ++ c.names.map Sum.inr
  full := by rintro (x|x) <;> simp [b.full,c.full]

private def rename (f : B → C) (r : Clause A B) : Clause A C :=
  ⟨r.needs.map (Sum.map id f),r.gives.map (Sum.map id f)⟩

private theorem renamed (f : B → C) (r : Clause A B) (v : Val A) (w : Val C) :
    obey (Sum.elim v w) (rename f r) ↔ obey (Sum.elim v (w ∘ f)) r := by
  have e (x : A ⊕ B) : Sum.elim v w (Sum.map id f x) = Sum.elim v (w ∘ f) x := by
    cases x <;> rfl
  have need : contains (Sum.elim v w) (rename f r).needs ↔
      contains (Sum.elim v (w ∘ f)) r.needs := by
    constructor
    · exact fun h x hx => e x ▸ h _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    · intro h x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact (e z).symm ▸ h z hz
  unfold obey
  rw [need]
  apply imp_congr_right
  intro _
  simp only [rename,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,ok⟩
    exact ⟨x,h,e x ▸ ok⟩
  · rintro ⟨x,h,ok⟩
    exact ⟨_,⟨x,h,rfl⟩,(e x).symm ▸ ok⟩

/-- 给一个块另取隐名即可接回。两边的可见项可以共用，重名的隐项必须隔开。 -/
theorem attach (split : ∀ v, old v ↔ small v ∧ part v)
    (p : Cost visible small k) (q : Cost visible part l) : Cost visible old (k+l) := by
  obtain ⟨b,r,e,s⟩ := p
  obtain ⟨c,t,d,u⟩ := q
  let a := join b c
  let rules : List (Clause A a.sym) := r.map (rename Sum.inl) ++ t.map (rename Sum.inr)
  have models (v : Val A) (w : Val (b.sym ⊕ c.sym)) :
      Models rules v w ↔ Models r v (w ∘ Sum.inl) ∧ Models t v (w ∘ Sum.inr) := by
    simp only [Models,rules,List.forall_mem_append,List.forall_mem_map,renamed]
  refine ⟨a,rules,⟨fun _ _ h le x hx hy => h x (le _ hx) (le _ hy),?_⟩,?_⟩
  · intro v
    rw [split,e.iff,d.iff]
    constructor
    · rintro ⟨⟨hv,w,h,n⟩,_,z,k,m⟩
      refine ⟨hv,Sum.elim w z,?_,(models v _).mpr ⟨n,m⟩⟩
      rintro (x|x)
      · exact h x
      · exact k x
    · rintro ⟨hv,w,h,f⟩
      obtain ⟨n,m⟩ := (models v w).mp f
      exact ⟨⟨hv,_,fun x => h (.inl x),n⟩,hv,_,fun x => h (.inr x),m⟩
  · simpa [rules] using Nat.add_le_add s u

/-- 连续截面直接相加，费用按各步减少量计，不依赖某份上界实现。 -/
theorem Gap.trans (a : Gap visible old small k) (b : Gap visible small last l) :
    Gap visible old last (k+l) := by
  intro n
  rw [a n,b (n-k),Nat.sub_sub]
  exact ⟨fun ⟨p,q,r⟩ => ⟨by omega,r⟩,fun ⟨p,q⟩ => ⟨by omega,by omega,q⟩⟩

section Steps
variable {xs : List (Clause A B)} {hidden : Val B → Prop}
    {w p d : Val A} {y : A}

/-- 撤项后首次失去的推导。该律直接读了所撤的某个显项。
    只撤一个显项时，这一项唯一。出口试验与双析取的每次逐撤均可用。 -/
theorem first_read (e : Exact xs old visible hidden)
    (bad : ¬old w) (leg : visible w) (cap : old (put w y))
    (base : old d) (miss : ¬d y) :
    ∃ r ∈ xs, vis r w ∧ hid r (H xs w) ∧ ¬vis r d ∧
      (r.gives = some (.inl y) ∨
       ∃ z, r.gives = some (.inr z) ∧ H xs w z ∧ ¬H xs d z) := by
  apply Classical.byContradiction
  intro no
  have transfer : sub (H xs w) (H xs d) := by
    intro z m
    induction m with
    | step r z hr g a b ih =>
      apply Classical.byContradiction
      intro absent
      have read : vis r d := Classical.byContradiction fun n =>
        no ⟨r,hr,a,b,n,.inr ⟨z,g,h_closed r hr z g a b,absent⟩⟩
      exact absent (h_closed r hr z g read ih)
  obtain ⟨r,hr,g,a,b⟩ := e.fire bad leg cap
  have read : vis r d := Classical.byContradiction fun n => no ⟨r,hr,a,b,n,.inl g⟩
  obtain ⟨x,h,on⟩ := e.model base r hr
    (body.mpr ⟨read,fun z hz => transfer z (b z hz)⟩)
  rw [Option.some.inj (h.symm.trans g)] at on
  exact miss on

/-- 从外部返回固定闭包的一步。交集模型给出缺项见证。该律在固定顶上
    不会触发，故与在顶内使用的每一条律分开。 -/
theorem returning (e : Exact xs old visible hidden)
    (bad : ¬old w) (leg : visible w) (cap : old (put w y))
    (base : old (meet w p)) (miss : ¬w y) :
    ∃ r ∈ xs, vis r w ∧ hid r (H xs w) ∧ ¬(vis r p ∧ hid r (H xs p)) ∧
      (r.gives = some (.inl y) ∨
       ∃ z, r.gives = some (.inr z) ∧ H xs p z ∧ ¬H xs (meet w p) z) := by
  apply Classical.byContradiction
  intro no
  have transfer (z) (on : H xs w z) (other : H xs p z) : H xs (meet w p) z := by
    induction on with
    | step r z hr g a b ih =>
      apply Classical.byContradiction
      intro absent
      have hit : vis r p ∧ hid r (H xs p) := Classical.byContradiction fun n =>
        no ⟨r,hr,a,b,n,.inr ⟨z,g,other,absent⟩⟩
      exact absent (h_closed r hr z g (fun x hx => ⟨a x hx,hit.1 x hx⟩)
        fun u hu => ih u hu (hit.2 u hu))
  obtain ⟨r,hr,g,a,b⟩ := e.fire bad leg cap
  have hit : vis r p ∧ hid r (H xs p) := Classical.byContradiction fun n =>
    no ⟨r,hr,a,b,n,.inl g⟩
  obtain ⟨x,h,on⟩ := e.model base r hr (body.mpr
    ⟨fun t ht => ⟨a t ht,hit.1 t ht⟩,
     fun u hu => transfer u (b u hu) (hit.2 u hu)⟩)
  rw [Option.some.inj (h.symm.trans g)] at on
  exact miss (show meet w p y from on).1

end Steps

/-- 出口可单独撤去，或有可见模型只添关闭项便失效。两者只查原表。 -/
def Sensitive (f : Pin A) (old visible : Val A → Prop) :=
  (∃ v x, ¬old v ∧ visible v ∧ old (put v x) ∧ f.yes x) ∨
  (∃ v x, old v ∧ visible (put v x) ∧ ¬old (put v x) ∧ f.off x)

private theorem witness (e : Exact rs old visible b.legal) (f : Pin A)
    (test : Sensitive f old visible) (g : Pin b.sym) :
    ∃ r ∈ rs, (f.both g).drop r := by
  rcases test with ⟨v,x,bad,leg,cap,yes⟩|⟨v,x,ok,leg,bad,off⟩
  · obtain ⟨r,m,h,_⟩ := e.fire bad leg cap
    exact ⟨r,m,.inl ⟨.inl x,h,yes⟩⟩
  · apply Classical.byContradiction
    intro no
    apply bad
    refine (e.iff _).mpr ⟨leg,_,least_ok e ok,?_⟩
    intro r m h
    have read : vis r v := by
      intro y hy
      have a : put v x y := h (.inl y) hy
      exact a.resolve_right fun eq => no ⟨r,m,.inr ⟨.inl y,hy,eq.symm ▸ off⟩⟩
    obtain ⟨z,q,a⟩ := e.model ok r m (body.mpr ⟨read,(body.mp h).2⟩)
    cases z with
    | inl y => exact ⟨_,q,.inl a⟩
    | inr z => exact ⟨_,q,a⟩

/-- 唯一出口或单现输入的精确删价。只要一条原律接回，且其余原律
    在固定显项下原样保留，即使未知实现另有循环，最少费用也恰减一条。 -/
theorem single (f : Pin A) (r : Law A)
    (valid : ∀ v, visible v → visible (f.fill v))
    (live : ∃ v, old (f.fill v))
    (test : Sensitive f old visible)
    (eq : small = projection visible old f)
    (split : ∀ v, old v ↔ small v ∧ obey v r) :
    Gap visible old small 1 := by
  apply discount
  · intro b rs e
    let off : Val b.sym := fun _ => False
    let z := f.both (hiddenPin b rs f off)
    refine ⟨f,off,valid,live,fun _ _ _ _ h => h.elim,eq,?_⟩
    obtain ⟨q,m,d⟩ := witness e f test (hiddenPin b rs f off)
    have mem : q ∈ z.gone rs := List.mem_filter.mpr ⟨m,decide_eq_true d⟩
    exact List.length_pos_of_mem mem
  · rintro n ⟨b,rs,e,size⟩
    let q : Clause A b.sym := ⟨r.needs.map Sum.inl,r.gives.map Sum.inl⟩
    have read (v : Val A) (w : Val b.sym) : obey (Sum.elim v w) q ↔ obey v r := by
      simp only [obey,q,contains,List.forall_mem_map,Option.map_eq_some_iff]
      constructor
      · intro h ready
        obtain ⟨_,⟨x,eq,rfl⟩,on⟩ := h ready
        exact ⟨x,eq,on⟩
      · intro h ready
        obtain ⟨x,eq,on⟩ := h ready
        exact ⟨_,⟨x,eq,rfl⟩,on⟩
    refine ⟨b,q :: rs,⟨e.down,?_⟩,by simpa using Nat.succ_le_succ size⟩
    intro v
    rw [split,e.iff]
    simp only [Models,List.forall_mem_cons,read]
    constructor
    · rintro ⟨⟨hv,w,leg,all⟩,a⟩
      exact ⟨hv,w,leg,a,all⟩
    · rintro ⟨hv,w,leg,a,all⟩
      exact ⟨⟨hv,w,leg,all⟩,a⟩

section Panels

/-- bad 本身不合原表，补回指定出口后合格。 -/
def Hole (old visible : Val A → Prop) (bad : Val A) (y : A) :=
  ¬old bad ∧ visible bad ∧ old (put bad y) ∧ ¬bad y

/-- 两路分别需要同一个出口，挖去该项的两份赋值取交后却是原模型。
    第一路位于固定项内。pool 容纳两路，在另计跨界一步时取固定项本身。 -/
def PairAt (visible old : Val A → Prop) (f : Pin A) (pool : Val A) (y : A) :=
  f.yes y ∧ ∃ p q, sub p f.yes ∧ sub p pool ∧ sub q pool ∧
    Hole old visible p y ∧ Hole old visible q y ∧ old (meet q p)

private def Internal (b : Alphabet) (rs : List (Clause A b.sym))
    (f : Pin A) (pool : Val A) (r : Clause A b.sym) :=
  r ∈ rs ∧ vis r pool ∧ hid r (H rs pool) ∧
  ∃ a, r.gives = some a ∧ Sum.elim f.yes (H rs f.yes) a

private def Twice (s : Clause A B → Prop) (a : A ⊕ B) :=
  ∃ r q, s r ∧ s q ∧ r.gives = some a ∧ q.gives = some a ∧ r ≠ q

private theorem two_routes (e : Exact rs old visible b.legal)
    {f : Pin A} {pool : Val A} {y : A} (pair : PairAt visible old f pool y) :
    let s := Internal b rs f pool
    (∃ r, s r ∧ r.gives = some (.inl y)) ∧
      (Twice s (.inl y) ∨ ∃ z, Twice s (.inr z)) := by
  obtain ⟨hy,p,q,a,lp,lq,⟨n,h,v,_⟩,⟨n',h',v',absent⟩,base⟩ := pair
  obtain ⟨r,m,g,u,w⟩ := e.fire n h v
  have first : Internal b rs f pool r :=
    ⟨m,fun x k => lp x (u x k),fun x k => h_mono rs lp x (w x k),_,g,hy⟩
  refine ⟨⟨r,first,g⟩,?_⟩
  obtain ⟨t,mt,ut,wt,away,out⟩ := returning e n' h' v' base absent
  have second {x} (gx : t.gives = some x) (yes : Sum.elim f.yes (H rs f.yes) x) :
      Internal b rs f pool t :=
    ⟨mt,fun i k => lq i (ut i k),fun i k => h_mono rs lq i (wt i k),_,gx,yes⟩
  rcases out with gt | ⟨z,gt,on,_⟩
  · exact .inl ⟨r,t,first,second gt hy,g,gt,fun eq => away (eq ▸ And.intro u w)⟩
  · have hit := h_mono rs a z on
    cases on with
    | step s _ m' g' u' w' =>
      have si : Internal b rs f pool s :=
        ⟨m',fun i k => lp i (u' i k),fun i k => h_mono rs lp i (w' i k),_,g',hit⟩
      exact .inr ⟨z,s,t,si,second gt hit,g',gt,fun eq => away (eq ▸ And.intro u' w')⟩

private theorem four {s : Clause A B → Prop} {y z : A} (different : y ≠ z)
    (a : (∃ r, s r ∧ r.gives = some (.inl y)) ∧ (Twice s (.inl y) ∨ ∃ b, Twice s (.inr b)))
    (c : (∃ r, s r ∧ r.gives = some (.inl z)) ∧ (Twice s (.inl z) ∨ ∃ b, Twice s (.inr b))) :
    ∃ ls : List (Clause A B), ls.Nodup ∧ ls.length = 4 ∧ ∀ r ∈ ls, s r := by
  obtain ⟨⟨u,su,gu⟩,a⟩ := a
  obtain ⟨⟨v,sv,gv⟩,c⟩ := c
  have make (i j k l : Clause A B) (hi : s i) (hj : s j) (hk : s k) (hl : s l)
      (nd : [i,j,k,l].Nodup) :
      ∃ ls : List (Clause A B), ls.Nodup ∧ ls.length = 4 ∧ ∀ r ∈ ls, s r :=
    ⟨[i,j,k,l],nd,rfl,by simp [hi,hj,hk,hl]⟩
  by_cases aux : ∃ b, Twice s (.inr b)
  · obtain ⟨_,i,j,hi,hj,gi,gj,d⟩ := aux
    exact make u v i j su sv hi hj (by simp; grind)
  · obtain ⟨i,j,hi,hj,gi,gj,d⟩ := a.resolve_right aux
    obtain ⟨k,l,hk,hl,gk,gl,d'⟩ := c.resolve_right aux
    exact make i j k l hi hj hk hl (by simp; grind)

/-- 剩下的一条可由两种不同的可见反例给出。前一类是在固定模型上
    加入关闭项，后一类则须从固定模型之外返回，且前四条均在其内启动。 -/
def Extra (visible old : Val A → Prop) (f : Pin A) (pool : Val A) :=
  (old f.yes ∧ ∃ x, f.off x ∧ visible (put f.yes x) ∧ ¬old (put f.yes x)) ∨
    (pool = f.yes ∧ ∃ w y, f.yes y ∧ Hole old visible w y ∧ old (meet w f.yes))

private theorem fifth (e : Exact rs old visible b.legal) {f : Pin A} {pool : Val A}
    (more : Extra visible old f pool) (deny : Val b.sym) :
    ∃ r ∈ rs, (f.both (hiddenPin b rs f deny)).drop r ∧ ¬Internal b rs f pool r := by
  rcases more with ⟨base,x,hx,leg,bad⟩ | ⟨rfl',w,y,hy,⟨n,l,v,miss⟩,base⟩
  · have lost : ¬Models rs (put f.yes x) (H rs f.yes) :=
      fun all => bad ((e.iff _).mpr ⟨leg,_,least_ok e base,all⟩)
    obtain ⟨r,m,fail⟩ : ∃ r ∈ rs, ¬obey (Sum.elim (put f.yes x) (H rs f.yes)) r := by
      simpa only [Models,Classical.not_forall,exists_prop] using lost
    obtain ⟨on,off⟩ := Irredundance.miss fail
    have need : Sum.inl x ∈ r.needs := by
      apply Classical.byContradiction
      intro no
      have read : vis r f.yes := fun y h =>
        (show put f.yes x y from on _ h).resolve_right fun eq => no (eq ▸ h)
      obtain ⟨z,g,h⟩ := e.model base r m (body.mpr ⟨read,(body.mp on).2⟩)
      cases z with
      | inl y => exact off _ g (.inl h)
      | inr y => exact off _ g h
    refine ⟨r,m,.inr ⟨.inl x,need,hx⟩,?_⟩
    rintro ⟨_,_,_,a,g,h⟩
    cases a with
    | inl y => exact off _ g (.inl h)
    | inr y => exact off _ g h
  · subst pool
    obtain ⟨r,m,_,_,away,out⟩ := returning e n l v base miss
    refine ⟨r,m,.inl ?_,fun h => away ⟨h.2.1,h.2.2.1⟩⟩
    rcases out with eq|⟨z,eq,hz,_⟩
    · exact ⟨_,eq,hy⟩
    · exact ⟨_,eq,hz⟩

/-- 两个不同出口各见两路，至少删除四条。有额外关闭或跨界见证时
    同一截面至少删除五条。这里不要求所有隐项只有一条产生律。 -/
theorem paired (e : Exact rs old visible b.legal) (deny : Val b.sym)
    {f : Pin A} {pool : Val A} {y z : A} (diff : y ≠ z)
    (a : PairAt visible old f pool y) (c : PairAt visible old f pool z) :
    let n := ((f.both (hiddenPin b rs f deny)).gone rs).length
    4 ≤ n ∧ (Extra visible old f pool → 5 ≤ n) := by
  let left := (f.both (hiddenPin b rs f deny)).gone rs
  have size (t : List (Clause A b.sym)) (nd : t.Nodup) (le : ∀ r ∈ t, r ∈ left) :
      t.length ≤ left.length :=
    count nd (fun x y => x = y) (fun x h => ⟨x,le _ h,rfl⟩) (fun _ _ _ _ _ h k => h.trans k.symm)
  obtain ⟨ls,nd,len,inside⟩ := four diff (two_routes e a) (two_routes e c)
  have subset (r) (m : r ∈ ls) : r ∈ left := by
    obtain ⟨m,_,_,yes⟩ := inside r m
    exact List.mem_filter.mpr ⟨m,decide_eq_true (.inl yes)⟩
  constructor
  · exact len ▸ size ls nd subset
  · intro more
    obtain ⟨r,m,gap,no⟩ := fifth e more deny
    have fresh : r ∉ ls := fun h => no (inside _ h)
    have five := size (r::ls) (List.nodup_cons.mpr ⟨fresh,nd⟩)
      (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|mem
        · exact List.mem_filter.mpr ⟨m,decide_eq_true gap⟩
        · exact subset _ mem)
    simpa only [List.length_cons,len] using five

end Panels

/-- 只需原表上的配对试验与接回块的具体实现，就可把四条或五条的
    下界提升为任意实现的精确差额。接回块的构造无需与余表事先约定隐名。 -/
theorem pair_gap (f : Pin A) (pool : Val A) {y z : A} (diff : y ≠ z)
    (a : PairAt visible old f pool y) (c : PairAt visible old f pool z)
    (price : k = 4 ∨ (k = 5 ∧ Extra visible old f pool))
    (valid : ∀ v, visible v → visible (f.fill v)) (live : old f.yes)
    (eq : small = projection visible old f)
    (split : ∀ v, old v ↔ small v ∧ part v)
    (block : Cost visible part k) : Gap visible old small k := by
  apply discount _ (fun _ plan => attach split plan block)
  intro b rs e
  let off : Val b.sym := fun _ => False
  have empty : f.fill (fun _ => False) = f.yes := by
    funext x
    simp [Pin.fill]
  refine ⟨f,off,valid,⟨_,empty.symm ▸ live⟩,fun _ _ _ _ h => h.elim,eq,?_⟩
  have pay := paired e off diff a c
  rcases price with rfl|⟨rfl,more⟩
  · exact pay.1
  · exact pay.2 more

end MedicalHarness.Unified.LayerCosts.Section

/-! 逐项撤证与从外部返回的计数。只用可见赋值给出试验，再从任意等价实现
    中找到同时可删的律。每行可以供好几个出口使用。 -/
namespace MedicalHarness.Unified.LayerCosts.Section
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

namespace Outputs
variable {A B I : Type} {b : Alphabet} {rs : List (Clause A b.sym)}
    {old visible : Val A → Prop} {f : Pin A}

structure Row (A : Type) where
  model : Val A
  input : Option A

/-- 行内给指定输入，或从固定模型之外返回。后者记作 none。 -/
def Test (old visible : Val A → Prop) (f : Pin A) (s : Row A) (y : A) :=
  let w := erase s.model y
  Hole old visible w y ∧
  match s.input with
  | some x => old (erase w x) ∧ (f.off x ∨ (sub s.model f.yes ∧ f.yes y))
  | none => old (meet w f.yes) ∧ f.yes y

/-- 一行的指定输入在另一行缺失，或这行要求从外部返回而另一行全在内部。 -/
def Avoid (f : Pin A) (s t : Row A) :=
  match s.input with
  | some x => ¬t.model x
  | none => sub t.model f.yes

def On (rules : List (Clause A B)) (v : Val A) (r : Clause A B) :=
  vis r v ∧ hid r (H rules v)

def Uses (rules : List (Clause A B)) (f : Pin A) (s : Row A) (r : Clause A B) :=
  On rules s.model r ∧
  match s.input with
  | some x => Sum.inl x ∈ r.needs
  | none => ¬On rules f.yes r

private theorem on_mono {rules : List (Clause A B)} {r : Clause A B} {u v : Val A}
    (le : sub u v) (h : On rules u r) : On rules v r :=
  ⟨fun x hx => le x (h.1 x hx),fun x hx => h_mono rules le x (h.2 x hx)⟩

private theorem apart {s t : Row A} {r : Clause A b.sym}
    (u : Uses rs f s r) (gap : Avoid f s t) (on : On rs t.model r) : False := by
  have step := u.2
  unfold Avoid at gap
  cases e : s.input with
  | some x =>
    rw [e] at step gap
    exact gap (on.1 x step)
  | none =>
    rw [e] at step gap
    exact step (on_mono gap on)

noncomputable def removed (b : Alphabet) (rs : List (Clause A b.sym)) (f : Pin A) :=
  (f.both (hiddenPin b rs f (fun _ => False))).gone rs

private theorem marked {r : Clause A b.sym} (m : r ∈ rs)
    (g : (f.both (hiddenPin b rs f (fun _ => False))).drop r) :
    r ∈ removed b rs f :=
  List.mem_filter.mpr ⟨m,decide_eq_true g⟩

def Hidden (r : Clause A B) := ∃ z, r.gives = some (.inr z)

/-- 撤去 x 后恢复，首次分歧的律必读 x。返回试验改取不在内部触发的一步。
    前者若涉及关闭项就按前件删，否则这两类均可按固定的后件删。 -/
theorem step (e : Exact rs old visible b.legal) {s : Row A} {y : A}
    (test : Test old visible f s y) :
    ∃ r ∈ removed b rs f, Uses rs f s r ∧ (Hidden r ∨ r.gives = some (.inl y)) := by
  let w := erase s.model y
  have incl : sub w s.model := fun _ h => h.1
  obtain ⟨⟨bad,leg,cap,miss⟩,extra⟩ := test
  cases eq : s.input with
  | some x =>
    rw [eq] at extra
    obtain ⟨base,how⟩ := extra
    obtain ⟨r,m,p,q,n,out⟩ := first_read e bad leg cap base (fun h => miss h.1)
    have read : Sum.inl x ∈ r.needs := by
      apply Classical.byContradiction
      intro no
      exact n fun a ha => ⟨p _ ha,fun same => no (same ▸ ha)⟩
    refine ⟨r,marked m ?_,⟨on_mono incl ⟨p,q⟩,by simpa [eq] using read⟩,?_⟩
    · rcases how with off | ⟨subAll,yes⟩
      · exact .inr ⟨.inl x,read,off⟩
      · left
        rcases out with g|⟨z,g,on,_⟩
        · exact ⟨_,g,yes⟩
        · exact ⟨_,g,h_mono rs (fun a h => subAll a (incl a h)) z on⟩
    · exact out.elim Or.inr fun ⟨z,g,_⟩ => .inl ⟨z,g⟩
  | none =>
    rw [eq] at extra
    obtain ⟨base,yes⟩ := extra
    obtain ⟨r,m,p,q,n,out⟩ := returning e bad leg cap base miss
    refine ⟨r,marked m (.inl ?_),⟨on_mono incl ⟨p,q⟩,by simpa [eq,On] using n⟩,?_⟩
    · rcases out with g|⟨z,g,on,_⟩
      · exact ⟨_,g,yes⟩
      · exact ⟨_,g,on⟩
    · exact out.elim Or.inr fun ⟨z,g,_⟩ => .inl ⟨z,g⟩

private theorem exit_at (e : Exact rs old visible b.legal) {s : Row A} {y : A}
    (yes : f.yes y) (test : Test old visible f s y) :
    ∃ r ∈ removed b rs f, On rs s.model r ∧ r.gives = some (.inl y) := by
  obtain ⟨⟨bad,leg,cap,_⟩,_⟩ := test
  obtain ⟨r,m,g,p,q⟩ := e.fire bad leg cap
  have le : sub (erase s.model y) s.model := fun _ h => h.1
  exact ⟨r,marked m (.inl ⟨_,g,yes⟩),on_mono le ⟨p,q⟩,g⟩

/-- 同一试验点可问多个出口。menu 只列该列所需的行。
    sep 允许一个输入出现在几行中，但每一对行至少有一个方向可辨。 -/
structure Evidence (old visible : Val A → Prop) (f : Pin A) (s : I → Row A)
    (rows : List I) (cols : List A) (menu : A → List I) : Prop where
  distinct : rows.Nodup
  unique : cols.Nodup
  sep : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → Avoid f (s i) (s j) ∨ Avoid f (s j) (s i)
  fixed : ∀ y ∈ cols, f.yes y
  live : ∀ y ∈ cols, ∃ i, i ∈ menu y
  once : ∀ y ∈ cols, (menu y).Nodup
  check : ∀ y ∈ cols, ∀ i ∈ menu y, i ∈ rows ∧ Test old visible f (s i) y
  miss : ∀ y ∈ cols, ∀ i ∈ menu y, ∃ j ∈ menu y, Avoid f (s i) (s j)

variable {s : I → Row A} {rows : List I} {cols : List A} {menu : A → List I}

private theorem no_reuse (sep : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j →
    Avoid f (s i) (s j) ∨ Avoid f (s j) (s i))
    {i j : I} (hi : i ∈ rows) (hj : j ∈ rows) {r : Clause A b.sym}
    (a : Uses rs f (s i) r) (c : Uses rs f (s j) r) : i = j := by
  apply Classical.byContradiction
  intro diff
  exact (sep i hi j hj diff).elim (fun e => apart a e c.1) (fun e => apart c e a.1)

/-- 每行只取一个所问后件时，允许正反两种后件都被关闭。 -/
theorem row_count (e : Exact rs old visible b.legal)
    (distinct : rows.Nodup)
    (sep : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j →
      Avoid f (s i) (s j) ∨ Avoid f (s j) (s i))
    (check : ∀ i ∈ rows, ∃ y, Test old visible f (s i) y) :
    rows.length ≤ (removed b rs f).length := by
  apply count distinct (fun i r => Uses rs f (s i) r)
  · intro i hi
    obtain ⟨_,test⟩ := check i hi
    obtain ⟨r,m,u,_⟩ := step e test
    exact ⟨r,m,u⟩
  · exact fun _ hi _ hj _ a c => no_reuse sep hi hj a c

private noncomputable def segment {G T : Type} (g : T → G) (ls : List T) (k : G) :=
  ls.filter (fun t => decide (g t = k))

private theorem total {G T : Type} (g : T → G) (price : G → Nat) (ks : List G) (ls : List T)
    (distinct : ks.Nodup)
    (fit : ∀ k ∈ ks, price k ≤ (segment g ls k).length) :
    (ks.map price).sum ≤ ls.length := by
  unfold segment at fit
  induction ks generalizing ls with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp distinct
    let sameKey (x : T) := decide (g x = k)
    have split := (List.filter_append_perm sameKey ls).length_eq
    rw [List.length_append] at split
    have left : price k ≤ (ls.filter sameKey).length := fit k (.head _)
    have right := ih (ls.filter (fun x => !sameKey x)) nd (by
      intro j mem
      have ne : j ≠ k := fun eq => notin (eq ▸ mem)
      rw [List.filter_filter]
      have same : (fun x => decide (g x = j) && !sameKey x) =
          (fun x => decide (g x = j)) := by
        funext x
        by_cases p : g x = j
        · simp [sameKey,p,ne]
        · simp [p]
      rw [same]
      exact fit j (.tail _ mem))
    rw [List.map_cons,List.sum_cons]
    omega

private def owner (r : Clause A B) : Option A :=
  match r.gives with
  | some (.inl y) => some y
  | _ => none

def exits (n : Nat) := if n = 0 then 1 else max 2 n
def bill (rows : List I) (cols : List A) (menu : A → List I) (paid : I → Bool) :=
  (rows.filter paid).length +
    (cols.map fun y => exits ((menu y).filter fun i => !paid i).length).sum

private theorem two {T : Type} {ls : List T} {u v : T} (hu : u ∈ ls) (hv : v ∈ ls)
    (ne : u ≠ v) : 2 ≤ ls.length :=
  count (xs := [u,v]) (by simp [ne]) (fun x y => x = y)
    (by intro x h; exact ⟨x,by simp at h; rcases h with rfl|rfl <;> assumption,rfl⟩)
    (fun _ _ _ _ _ a b => a.trans b.symm)

/-- 为实际实现选出有隐律承担的行。余下每行在所问各列都要单独的显出口。
    有任何一行如此，则该列至少需两个出口，因为另有试验点不能用这一步。 -/
theorem account (e : Exact rs old visible b.legal)
    (d : Evidence old visible f s rows cols menu) :
    ∃ paid : I → Bool, bill rows cols menu paid ≤ (removed b rs f).length ∧
      ∀ i, paid i → ∃ r ∈ removed b rs f, Uses rs f (s i) r ∧ Hidden r := by
  let ls := removed b rs f
  let claim (i : I) := ∃ r ∈ ls, Uses rs f (s i) r ∧ Hidden r
  let paid (i : I) := decide (claim i)
  let direct (y : A) := (menu y).filter (fun i => !paid i)
  let price : Option A → Nat
    | none => (rows.filter paid).length
    | some y => exits (direct y).length
  have bound : ((none :: cols.map some).map price).sum ≤ ls.length := by
    apply total owner
    · have once := d.unique
      exact List.nodup_cons.mpr ⟨by simp, List.Pairwise.map some
        (fun _ _ ne e => ne (Option.some.inj e)) once⟩
    rintro (_|y) mem
    · apply count (List.Pairwise.filter paid d.distinct) (fun i r => Uses rs f (s i) r)
      · intro i hi
        obtain ⟨r,m,u,z,h⟩ := of_decide_eq_true (List.mem_filter.mp hi).2
          (p := claim i)
        exact ⟨r,List.mem_filter.mpr ⟨m,by simp [owner,h]⟩,u⟩
      · exact fun _ hi _ hj _ a c => no_reuse d.sep (List.mem_filter.mp hi).1
          (List.mem_filter.mp hj).1 a c
    have hy : y ∈ cols := by simpa using mem
    let bucket := segment owner ls (some y)
    have member (i) (m : i ∈ direct y) : i ∈ menu y := (List.mem_filter.mp m).1
    have lift (i) (m : i ∈ direct y) : ∃ r ∈ bucket, Uses rs f (s i) r := by
      obtain ⟨r,hr,u,h|h⟩ := step e (d.check y hy i (member i m)).2
      · have no : ¬claim i := by simpa [paid] using (List.mem_filter.mp m).2
        exact (no ⟨r,hr,u,h⟩).elim
      · exact ⟨r,List.mem_filter.mpr ⟨hr,by simp [owner,h]⟩,u⟩
    have read (i) (m : i ∈ menu y) : ∃ r ∈ bucket, On rs (s i).model r := by
      obtain ⟨r,hr,u,h⟩ := exit_at e (d.fixed y hy) (d.check y hy i m).2
      exact ⟨r,List.mem_filter.mpr ⟨hr,by simp [owner,h]⟩,u⟩
    change exits (direct y).length ≤ bucket.length
    unfold exits
    split
    · obtain ⟨i,m⟩ := d.live y hy
      obtain ⟨_,hr,_⟩ := read i m
      exact List.length_pos_of_mem hr
    · next nonempty =>
      apply Nat.max_le.mpr
      constructor
      · obtain ⟨i,m⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero nonempty)
        obtain ⟨j,n,miss⟩ := d.miss y hy i (member i m)
        obtain ⟨r,hr,a⟩ := lift i m
        obtain ⟨t,ht,c⟩ := read j n
        exact two hr ht (fun eq => apart a miss (eq.symm ▸ c))
      · apply count (List.Pairwise.filter _ (d.once y hy)) (fun i r => Uses rs f (s i) r) lift
        exact fun i hi j hj _ a c => no_reuse d.sep
          (d.check y hy i (member i hi)).1 (d.check y hy j (member j hj)).1 a c
  refine ⟨paid,?_,fun i h => of_decide_eq_true h⟩
  simpa only [List.map_cons,List.map_map,List.sum_cons,Function.comp_def,price,bill,direct,ls] using bound

private theorem same_sum (ys : List A) (n : Nat) :
    (ys.map (fun _ => n)).sum = ys.length * n := by
  induction ys with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

/-- 各行都供每一列提问时，至少删除行数加列数条。
    只要列数不小于二。入口可以重叠，逐对可辨即可。 -/
theorem full (e : Exact rs old visible b.legal)
    (d : Evidence old visible f s rows cols (fun _ => rows))
    (many : 2 ≤ cols.length) :
    rows.length + cols.length ≤ (removed b rs f).length := by
  obtain ⟨paid,le,_⟩ := account e d
  apply Nat.le_trans _ le
  unfold bill
  rw [same_sum]
  let m := (rows.filter fun x => !paid x).length
  have split : (rows.filter paid).length + m = rows.length := by
    simpa only [List.length_append] using (List.filter_append_perm paid rows).length_eq
  have aux : m + cols.length ≤ cols.length * exits m := by
    unfold exits
    split
    · simp_all only [Nat.mul_one,Nat.zero_add,Nat.le_refl]
    · have h := Nat.mul_le_mul_right (max 2 m - 1) many
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at h
      omega
  change _ ≤ _ + cols.length * exits m
  omega

/-- 末块的三列。甲、丙供 p，乙、丙、返供 q 和 r。
    同一个隐步若同时为多列服务，在四个编号中只计一次。 -/
theorem seven (e : Exact rs old visible b.legal) (a c d back : I) (p q r : A)
    (ev : Evidence old visible f s [a,c,d,back] [p,q,r] menu)
    (one : menu p = [a,d]) (two : menu q = [c,d,back]) (three : menu r = [c,d,back]) :
    7 ≤ (removed b rs f).length := by
  obtain ⟨paid,h,_⟩ := account e ev
  apply Nat.le_trans _ h
  simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one,two,three]
  cases ha : paid a <;> cases hc : paid c <;> cases hd : paid d <;> cases he : paid back <;>
    simp [ha,hc,hd,he,exits]

section Shared

/-- 三行每行供三列，若本截面只删六条，三行都须有读本行的隐律。
    避免证明每个隐项的具体含义。 -/
private theorem tight (e : Exact rs old visible b.legal)
    {u v w : Row A} {p q r : A} (nd : [u,v,w].Nodup) (uniq : [p,q,r].Nodup)
    (yes : ∀ y ∈ [p,q,r], f.yes y)
    (cert : ∀ y ∈ [p,q,r], Test old visible f u y ∧ Test old visible f v y ∧ Test old visible f w y)
    (uv : Avoid f u v) (uw : Avoid f u w) (vu : Avoid f v u) (wv : Avoid f w v)
    (small : (removed b rs f).length ≤ 6) :
    ∀ t ∈ [u,v,w], ∃ a ∈ removed b rs f, Uses rs f t a ∧ Hidden a := by
  have data : Evidence old visible f id [u,v,w] [p,q,r] (fun _ => [u,v,w]) := by
    refine ⟨nd,uniq,?_,yes,fun _ _ => ⟨u,.head _⟩,fun _ _ => nd,?_,?_⟩
    · simp only [id,List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) ne <;> first
        | exact .inl uv | exact .inr uv | exact .inl uw | exact .inr uw
        | exact .inl wv | exact .inr wv | exact (ne rfl).elim
    · intro y hy i mem
      refine ⟨mem,?_⟩
      obtain ⟨a,c,d⟩ := cert y hy
      simp at mem
      rcases mem with rfl|rfl|rfl <;> assumption
    · intro _ _ i mem
      simp at mem
      rcases mem with rfl|rfl|rfl
      · exact ⟨_,by simp,uv⟩
      · exact ⟨_,by simp,vu⟩
      · exact ⟨_,by simp,wv⟩
  obtain ⟨paid,le,h⟩ := account e data
  have price := Nat.le_trans le small
  have all : ∀ i ∈ [u,v,w], paid i = true := by
    cases a : paid u <;> cases c : paid v <;> cases d : paid w <;>
      simp [bill,exits,a,c,d] at price ⊢
  exact fun t ht => h t (all t ht)

/-- 三个在内部触发的出口和另四条律。另四条或者给隐项，或者
    在内部不触发。下界只对这一个截面计数。 -/
private theorem seven_count {f : Pin A} {p q r : A} {u : Val A}
    (unique : [p,q,r].Nodup)
    (out : ∀ y ∈ [p,q,r], ∃ t ∈ removed b rs f, On rs u t ∧ t.gives = some (.inl y))
    (ls : List (Clause A b.sym)) (len : ls.length = 4) (nd : ls.Nodup)
    (other : ∀ t ∈ ls, t ∈ removed b rs f ∧ (Hidden t ∨ ¬On rs u t)) :
    7 ≤ (removed b rs f).length := by
  obtain ⟨i,mi,ai,gi⟩ := out p (by simp)
  obtain ⟨j,mj,aj,gj⟩ := out q (by simp)
  obtain ⟨k,mk,ak,gk⟩ := out r (by simp)
  have never (t : Clause A b.sym) (x : A) (g : t.gives = some (.inl x))
      (on : On rs u t) : t ∉ ls := by
    intro mem
    obtain ⟨z,h⟩ := (other t mem).2.resolve_right (fun no => no on)
    simp [g] at h
  have disj : (i::j::k::ls).Nodup := by
    have hi := never i p gi ai
    have hj := never j q gj aj
    have hk := never k r gk ak
    simp at unique
    simp [hi,hj,hk,nd]
    grind
  have all := count (ys := removed b rs f) disj (fun x y => x = y)
    (by
      intro a ha
      refine ⟨a,?_,rfl⟩
      simp at ha
      rcases ha with rfl|rfl|rfl|h
      · exact mi
      · exact mj
      · exact mk
      · exact (other _ h).1)
    (fun _ _ _ _ _ a c => a.trans c.symm)
  simpa only [List.length_cons,len] using all

private theorem different {u v : Row A} {r t : Clause A b.sym}
    (a : Uses rs f u r) (c : Uses rs f v t) (miss : Avoid f u v) : r ≠ t :=
  fun eq => apart a miss (eq.symm ▸ c.1)

/-- 双析取的第四项在块外仍有用途。a、b 为第一对入口，d 为第二对中私有的一项。
    u、v 是分别给 a、b 且给 d 时的模型，s、t 分别给 a、b 而换用外部入口。
    f 关闭三个私有入口，g 固定两份内部模型的并作正项。两个截面只取其一。 -/
theorem shared (e : Exact rs old visible b.legal)
    (f g : Pin A) (a b' d : A) (u v s t : Val A) (p q r : A)
    (keys : [a,b',d].Nodup) (names : [p,q,r].Nodup)
    (absent : ¬v a ∧ ¬u b' ∧ ¬s b' ∧ ¬t a ∧ ¬s d ∧ ¬t d)
    (inside : sub u g.yes ∧ sub v g.yes)
    (fixed : ∀ y ∈ [p,q,r], f.yes y ∧ g.yes y)
    (facts : ∀ y ∈ [p,q,r],
      Test old visible f ⟨u,some a⟩ y ∧ Test old visible f ⟨t,some b'⟩ y ∧
      Test old visible f ⟨v,some d⟩ y ∧ Test old visible f ⟨v,some b'⟩ y ∧
      Test old visible f ⟨s,some a⟩ y ∧ Test old visible f ⟨u,some d⟩ y)
    (external : old (meet (erase s p) g.yes)) :
    7 ≤ (removed b rs f).length ∨ 7 ≤ (removed b rs g).length := by
  by_cases enough : 7 ≤ (removed b rs f).length
  · exact .inl enough
  right
  have small : (removed b rs f).length ≤ 6 := by omega
  have exits (z : Pin A) (on : ∀ y ∈ [p,q,r], z.yes y) :
      ∀ y ∈ [p,q,r], ∃ a ∈ removed b rs z, On rs g.yes a ∧ a.gives = some (.inl y) := by
    intro y hy
    obtain ⟨m,hm,h,go⟩ := exit_at e (fixed _ hy).1 (facts _ hy).1
    exact ⟨m,marked (List.mem_filter.mp hm).1 (.inl ⟨_,go,on _ hy⟩),on_mono inside.1 h,go⟩
  obtain ⟨va,ub,sb,ta,sd,td⟩ := absent
  have yes := fun y hy => (fixed y hy).1
  have first := tight (u := ⟨u,some a⟩) (v := ⟨t,some b'⟩) (w := ⟨v,some d⟩) e
    (by simp at keys; simp; grind) names yes
    (fun y hy => ⟨(facts y hy).1,(facts y hy).2.1,(facts y hy).2.2.1⟩)
    ta va ub td small
  have second := tight (u := ⟨v,some b'⟩) (v := ⟨s,some a⟩) (w := ⟨u,some d⟩) e
    (by simp at keys; simp; grind) names yes
    (fun y hy => ⟨(facts y hy).2.2.2.1,(facts y hy).2.2.2.2.1,(facts y hy).2.2.2.2.2⟩)
    sb ub va sd small
  obtain ⟨ia,ma,ua,ha⟩ := first ⟨u,some a⟩ (by simp)
  obtain ⟨ib,mb,vb,hb⟩ := second ⟨v,some b'⟩ (by simp)
  obtain ⟨ed,md,vd,hd⟩ := first ⟨v,some d⟩ (by simp)
  obtain ⟨ed',md',ud,hd'⟩ := second ⟨u,some d⟩ (by simp)
  -- 两条外部行的律必不读 d。若读 d 的两条隐律不同，第一截面已可删七条。
  have same : ed = ed' := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨ea,me,sa,he⟩ := second ⟨s,some a⟩ (by simp)
    obtain ⟨eb,mf,tb,hf⟩ := first ⟨t,some b'⟩ (by simp)
    apply enough
    apply seven_count names (exits f yes) [ed,ed',ea,eb] rfl
    · simp [ne,different vd sa sd,different vd tb td,different ud sa sd,
        different ud tb td,different sa tb ta]
    · intro y hy
      simp at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact ⟨md,.inl hd⟩
      · exact ⟨md',.inl hd'⟩
      · exact ⟨me,.inl he⟩
      · exact ⟨mf,.inl hf⟩
  -- 三条隐律都在内部启动，第四条从外部返回，只会在内部以外启动。
  have save {m : Clause A b.sym} (hm : m ∈ removed b rs f) (h : Hidden m)
      (on : On rs g.yes m) : m ∈ removed b rs g := by
    obtain ⟨z,gz⟩ := h
    have inList : m ∈ rs := (List.mem_filter.mp hm).1
    exact marked inList (.inl ⟨_,gz,h_closed _ inList z gz on.1 on.2⟩)
  have ou := on_mono inside.1 ua.1
  have ov := on_mono inside.2 vb.1
  have od := on_mono inside.2 vd.1
  obtain ⟨⟨bad,leg,cap,miss⟩,_⟩ := (facts p (by simp)).2.2.2.2.1
  obtain ⟨ret,m,_,_,notHere,out⟩ := returning e bad leg cap external miss
  have late : ret ∈ removed b rs g := by
    apply marked m
    left
    rcases out with g'|⟨_,g',v',_⟩
    · exact ⟨_,g',(fixed p (by simp)).2⟩
    · exact ⟨_,g',v'⟩
  have back (a) (on : On rs g.yes a) : ret ≠ a := fun eq => notHere (eq.symm ▸ on)
  have diff : ib ≠ ed := same.symm ▸ different vb ud ub
  apply seven_count names (exits g (fun y h => (fixed y h).2)) [ret,ia,ib,ed] rfl
  · simp [back _ ou,back _ ov,back _ od,different ua vb va,different ua vd va,diff]
  · intro y hy
    simp at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact ⟨late,.inr notHere⟩
    · exact ⟨save ma ha ou,.inl ha⟩
    · exact ⟨save mb hb ov,.inl hb⟩
    · exact ⟨save md hd od,.inl hd⟩

end Shared

section Guard

private theorem lost {v : Val A} {w : Val b.sym} (e : Exact rs old visible b.legal)
    (leg : visible v) (bad : ¬old v) (safe : b.legal w) :
    ∃ r ∈ rs, ¬obey (Sum.elim v w) r := by
  have none : ¬Models rs v w := fun all => bad ((e.iff _).mpr ⟨leg,_,safe,all⟩)
  simpa only [Models,Classical.not_forall,exists_prop] using none

private theorem legal_min (e : Exact rs old visible b.legal) {v}
    (m : old v) : b.legal (H rs v) := by
  obtain ⟨_,w,h,ok⟩ := (e.iff _).mp m
  exact e.down _ _ h (h_sound ok)

private theorem add_failure (e : Exact rs old visible b.legal)
    {v} {x : A} (ok : old v) (leg : visible (put v x)) (bad : ¬old (put v x)) :
    ∃ r ∈ rs, Sum.inl x ∈ r.needs ∧ ¬obey (Sum.elim (put v x) (H rs v)) r := by
  obtain ⟨r,m,n⟩ := lost e leg bad (legal_min e ok)
  refine ⟨r,m,?_,n⟩
  apply Classical.byContradiction
  intro no
  have need := (body.mp (miss n).1)
  have back : vis r v := fun y h => (need.1 y h).resolve_right fun eq => no (eq ▸ h)
  obtain ⟨a,g,on⟩ := e.model ok r m (body.mpr ⟨back,need.2⟩)
  cases a with
  | inl y => exact (miss n).2 _ g (.inl on)
  | inr z => exact (miss n).2 _ g on

private theorem three {T : Type} {ls : List T} {u v w : T}
    (a : u ∈ ls) (c : v ∈ ls) (d : w ∈ ls) (ac : u ≠ v) (ad : u ≠ w) (cd : v ≠ w) :
    3 ≤ ls.length :=
  count (xs := [u,v,w]) (by simp [ac,ad,cd]) (fun x y => x = y)
    (by
      intro x h
      refine ⟨x,?_,rfl⟩
      simp at h
      rcases h with rfl|rfl|rfl <;> assumption)
    (fun _ _ _ _ _ x y => x.trans y.symm)

def base : Val A := fun _ => False

/-- 输入 x 要求私有出口 y 及外部后件 z，另有 y 与 d 的拒绝。
    仅使用可见试验。若只有一条律读 x，证明其隐后件在此截面上可以关闭。 -/
theorem guarded (e : Exact rs old visible b.legal) (f : Pin A)
    (x y z d : A) (blank : f.yes = base) (offx : f.off x) (offy : f.off y) (xy : x ≠ y) (dx : d ≠ x)
    (empty : old base) (full : old (put (put (put base x) y) z))
    (probe : ∀ v ∈ [base, put base y, put base z],
      old v ∧ visible (put v x) ∧ ¬old (put v x))
    (denial : old (put base d) ∧ visible (put (put base d) y) ∧ ¬old (put (put base d) y))
    (absent : ∀ v, visible v → old (f.fill v) →
      visible (put (f.fill v) x) ∧ ¬old (put (f.fill v) x)) :
    ∃ deny, (∀ v, visible v → old (f.fill v) → ∀ a, deny a → ¬H rs (f.fill v) a) ∧
      3 ≤ ((f.both (hiddenPin b rs f deny)).gone rs).length := by
  obtain ⟨_,leg,bad⟩ := probe _ (List.Mem.head _)
  obtain ⟨r,m,rx,fail⟩ := add_failure e empty leg bad
  obtain ⟨s,n,sy,ban⟩ := add_failure e denial.1 denial.2.1 denial.2.2
  have sn : Sum.inl x ∉ s.needs := by
    intro h
    have f : put (put base d) y x := (miss ban).1 _ h
    simp [put,base,xy,Ne.symm dx] at f
  let gone (deny) := (f.both (hiddenPin b rs f deny)).gone rs
  have delX (deny) {a} (am : a ∈ rs) (read : Sum.inl x ∈ a.needs) : a ∈ gone deny :=
    List.mem_filter.mpr ⟨am,decide_eq_true (.inr ⟨.inl x,read,offx⟩)⟩
  have delY (deny) : s ∈ gone deny :=
    List.mem_filter.mpr ⟨n,decide_eq_true (.inr ⟨.inl y,sy,offy⟩)⟩
  have diff : r ≠ s := fun eq => sn (eq ▸ rx)
  by_cases more : ∃ a ∈ rs, Sum.inl x ∈ a.needs ∧ a ≠ r
  · obtain ⟨a,am,read,ne⟩ := more
    exact ⟨base,fun _ _ _ _ h => h.elim,
      three (delX base m rx) (delY base) (delX base am read) diff ne.symm
        (fun eq => sn (eq.symm ▸ read))⟩
  have unique {a} (am : a ∈ rs) (read : Sum.inl x ∈ a.needs) : a = r :=
    Classical.byContradiction fun ne => more ⟨a,am,read,ne⟩
  have must {v} (ok : old v) (l : visible (put v x)) (b : ¬old (put v x)) :
      ∀ a, r.gives = some a → ¬Sum.elim (put v x) (H rs v) a := by
    obtain ⟨a,am,read,h⟩ := add_failure e ok l b
    obtain rfl := unique am read
    exact (miss h).2
  let top := put (put (put base x) y) z
  have small : sub (put base x) top := fun _ h => .inl (.inl h)
  have init : sub (H rs base) (H rs top) := h_mono _ (fun _ h => h.elim)
  obtain ⟨front,back⟩ := body.mp (miss fail).1
  obtain ⟨a,g,on⟩ := e.model full r m (body.mpr
    ⟨fun i h => small i (front i h),fun i h => init i (back i h)⟩)
  cases a with
  | inl a =>
    have ha : top a := on
    rcases ha with h|h
    · rcases h with h|h
      · exact ((miss fail).2 _ g h).elim
      · obtain ⟨o,l,u⟩ := probe (put base y) (by simp)
        exact (must o l u _ g (.inl (.inr h))).elim
    · obtain ⟨o,l,u⟩ := probe (put base z) (by simp)
      exact (must o l u _ g (.inl (.inr h))).elim
  | inr a =>
    let deny : Val _ := (· = a)
    have never (v) (hv : visible v) (ov : old (f.fill v)) : ¬H rs (f.fill v) a :=
      must ov (absent _ hv ov).1 (absent _ hv ov).2 _ g
    refine ⟨deny,?_,?_⟩
    · intro v hv ov u du
      change u = a at du
      rw [du]
      exact never v hv ov
    have na : ¬H rs f.yes a := by
      rw [blank]
      exact (miss fail).2 _ g
    have legal : b.legal (put (H rs base) a) :=
      e.down _ _ (legal_min e full) (fun _ h => h.elim (init _) fun eq => eq.symm ▸ on)
    obtain ⟨t,tm,h⟩ := lost e leg bad legal
    have tn : t ≠ r := by
      rintro rfl
      exact (miss h).2 _ g (.inr rfl)
    have ts : t ≠ s := by
      intro eq
      have f : put base x y := (miss h).1 (.inl y) (eq.symm ▸ sy)
      simp [put,base,Ne.symm xy] at f
    have read : Sum.inr a ∈ t.needs := by
      apply Classical.byContradiction
      intro no
      have active := body.mp (miss h).1
      have p : vis t base := fun i hi => (active.1 i hi).resolve_right fun eq =>
        tn (unique tm (eq ▸ hi))
      have q : hid t (H rs base) := fun i hi => (active.2 i hi).resolve_right fun eq =>
        no (eq ▸ hi)
      obtain ⟨z,gz,yes⟩ := e.model empty t tm (body.mpr ⟨p,q⟩)
      cases z with
      | inl y => exact (show base y from yes).elim
      | inr b => exact (miss h).2 _ gz (.inl yes)
    have delT : t ∈ gone deny := List.mem_filter.mpr
      ⟨tm,decide_eq_true (.inr ⟨.inr a,read,.inr rfl,na⟩)⟩
    exact three (delX deny m rx) (delY deny) delT diff tn.symm ts.symm

end Guard

end Outputs
end MedicalHarness.Unified.LayerCosts.Section
