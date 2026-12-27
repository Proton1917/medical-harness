import MedicalHarness.Unified.LayerCosts.Strong

/-! 用触发模型、允许的显前件和后件、必读项、缺项模型及带条件的后果分开收费。
    可见字母可自带正反号。后件类别中的 none 表示任意隐后件，拒绝律没有后件。 -/
namespace MedicalHarness.Unified.LayerCosts.Scope
open Global Global.Joint Irredundance Irredundance.Factor SupportPath
open scoped Classical

variable {A B I : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
  {rs : List (Clause A B)} {r : Clause A B}

structure Range (A : Type) where
  model : Val A
  allowed : Val A
  gives : Option A → Prop
  reads : List (Val A) := []
  absent : List (Val A) := []
  forces : List (Val A × Val A) := []

def kind (z : A ⊕ B) : Option A := Sum.elim some (fun _ => none) z

/-- 计入本范围的实际律。每一个附加后果只在给足所列背景、且该律确实启动时使用。 -/
structure Pays (old : Val A → Prop) (rs : List (Clause A B)) (s : Range A)
    (r : Clause A B) : Prop where
  mem : r ∈ rs
  valid : old s.model
  on : contains (ext rs s.model) r.needs
  inputs : vis r s.allowed
  output : ∃ z, r.gives = some z ∧ s.gives (kind z) ∧ ∀ d ∈ s.absent, ¬ext rs d z
  required : ∀ q ∈ s.reads, ∃ x, q x ∧ Sum.inl x ∈ r.needs
  entails : ∀ p ∈ s.forces, ∀ u, old u → sub p.1 u →
    contains (ext rs u) r.needs → sub p.2 u

/-- 全部条件仅涉及原表可见值。不能合给的两组条件不可用作缺结论的模型。 -/
def Against (old : Val A → Prop) (s t : Range A) :=
  (∃ q ∈ s.reads, ¬∃ x, q x ∧ s.allowed x ∧ t.allowed x) ∨
  (∃ d ∈ s.absent, sub t.model d) ∨
  ∃ p ∈ s.forces, ∃ u, old u ∧ sub t.model u ∧ sub p.1 u ∧ ¬sub p.2 u

def Excludes (old : Val A → Prop) (s t : Range A) :=
  (¬∃ z, s.gives z ∧ t.gives z) ∨ Against old s t ∨ Against old t s

variable {s t : Range A}

private theorem against (e : Exact rs old visible hidden) (a : Pays old rs s r)
    (b : Pays old rs t r) : ¬Against old s t := by
  rintro (⟨q,hq,no⟩ | ⟨d,hd,le⟩ | ⟨p,hp,u,ok,le,base,no⟩)
  · obtain ⟨x,hx,read⟩ := a.required q hq
    exact no ⟨x,hx,a.inputs x read,b.inputs x read⟩
  · obtain ⟨z,h,_,off⟩ := a.output
    obtain ⟨y,g,on⟩ := e.model b.valid r b.mem b.on
    exact off d hd (ext_mono rs le z (Option.some.inj (g.symm.trans h) ▸ on))
  · exact no (a.entails p hp u ok base fun z hz => ext_mono rs le z (b.on z hz))

/-- 任一方向有分离见证，就不能让两个范围占用同一条单后件律。 -/
theorem separate (e : Exact rs old visible hidden) (test : Excludes old s t)
    (a : Pays old rs s r) {q : Clause A B} (b : Pays old rs t q) : r ≠ q := by
  rintro rfl
  rcases test with no|p|p
  · obtain ⟨x,g,u,_⟩ := a.output
    obtain ⟨y,h,v,_⟩ := b.output
    obtain rfl := Option.some.inj (g.symm.trans h)
    exact no ⟨_,u,v⟩
  · exact against e a b p
  · exact against e b a p

/-- 支持路径上的实际产生律，缺列反模型正是其后件不能出现的地方。 -/
def pathRange (d : Block A I) (i : I) (y : A) : Range A where
  model := d.row i
  allowed := erase (d.row i) y
  gives := fun h => h = none ∨ h = some y
  absent := [d.reject y]

theorem of_path {d : Block A I} {a : Edge I A} (v : d.Valid old visible)
    (mem : r ∈ rs) (u : d.Uses rs r a) :
    ∃ i y, d.col y ∧ d.row i y ∧ Pays old rs (pathRange d i y) r := by
  obtain ⟨i,y,z,col,cell,on,out,off,_,k⟩ := u
  refine ⟨i,y,col,cell,mem,v.rows i,?_,(body.mp on).1,⟨z,out,?_,?_⟩,?_,?_⟩
  · exact fun x h => ext_mono rs (fun _ hx => hx.1) x (on x h)
  · cases z with
    | inl x => exact Or.inr (congrArg some (show x = y from k))
    | inr _ => exact Or.inl rfl
  · rintro _ h
    obtain rfl := List.mem_singleton.mp h
    exact off
  · simp [pathRange]
  · simp [pathRange]

/-- 两结论的强项可以在前件出现，也可以是本步产生的后件。 -/
theorem force_step (e : Exact rs old visible hidden) (mem : r ∈ rs)
    {d : List A} {h k : A} {z : A ⊕ B} (strong : Strong.forces rs old hidden d h k z)
    (atStep : z ∈ r.needs ∨ r.gives = some z) {u : Val A}
    (ok : old u) (base : contains u d) (on : contains (ext rs u) r.needs) :
    u h ∧ u k := by
  obtain ⟨_,w,good,m⟩ := (e.iff u).mp ok
  apply strong u (H rs u) ok base (e.down _ _ good (h_sound m)) (e.model ok)
  rcases atStep with read|out
  · exact on z read
  obtain ⟨x,g,yes⟩ := e.model ok r mem on
  exact Option.some.inj (g.symm.trans out) ▸ yes

def strongRange (d : List A) (h k : A) (v : Val A) : Range A where
  model := v
  allowed := v
  gives := fun q => match q with
    | none => True
    | some a => v a ∧ a ∉ d
  forces := [(fun x => x ∈ d, fun x => x = h ∨ x = k)]

/-- 只记正推中首次得到的项，因而显后件不在本次给定的背景内。 -/
theorem of_strong (e : Exact rs old visible hidden) (down : ∀ s t, visible t → sub s t → visible s)
    {d : List A} {a h k : A} {v : Val A} (row : Strong.Row old d a h k v)
    (used : Strong.paid rs old hidden d a h k r)
    (fresh : ∀ x, r.gives = some (.inl x) → x ∉ d) :
    Pays old rs (strongRange d h k v) r := by
  obtain ⟨mem,use,z,read,strong⟩ := used
  have on : contains (ext rs v) r.needs :=
    fun x hx => (Strong.closed e row down).2.2 x (use x hx)
  obtain ⟨y,g,yes⟩ := e.model row.model r mem on
  refine ⟨mem,row.model,on,(body.mp on).1,⟨y,g,?_,by simp [strongRange]⟩,by simp [strongRange],?_⟩
  · cases y with
    | inl x => exact ⟨yes,fresh x g⟩
    | inr _ => trivial
  · intro p hp u ok b trigger
    obtain rfl := List.mem_singleton.mp hp
    have both := force_step e mem strong (.inl read) ok b trigger
    rintro x (rfl|rfl)
    · exact both.1
    · exact both.2

/-- 可补试验点。若还指定可撤前件，则可选的隐步或显出口都必须读到其中一项。 -/
noncomputable def probeRange (p : Probe A) (a : A) : Range A where
  model := put p.point a
  allowed := p.point
  gives := fun k => k = some a ∨ (k = none ∧ ∃ x, p.remove x)
  reads := if ∃ x, p.remove x then [p.remove] else []

theorem of_probe {p : Probe A} {a : A} (good : p.good old visible) (fix : p.insert = some a)
    (mem : r ∈ rs) (use : p.pays rs r) (e : Exact rs old visible hidden) :
    Pays old rs (probeRange p a) r := by
  have ok := good.2.2.2 (put p.point a) (.inl ⟨a,fix,rfl⟩)
  have ready : contains (ext rs (put p.point a)) r.needs :=
    body.mpr ⟨fun x hx => .inl (use.1.1 x hx), use.2 _ fix⟩
  obtain ⟨z,h,_⟩ := e.model ok r mem ready
  have shape := use.1.2
  rw [h] at shape
  refine ⟨mem,ok,ready,use.1.1,⟨z,h,?_,by simp [probeRange]⟩,?_,by simp [probeRange]⟩
  · cases z with
    | inl x => exact .inl (congrArg some (shape.2.1 a fix).symm)
    | inr y =>
      obtain ⟨x,hx,_⟩ := shape
      exact .inr ⟨rfl,x,hx⟩
  · intro q hq
    change q ∈ (if ∃ x, p.remove x then [p.remove] else []) at hq
    split at hq
    · rename_i existsKey
      obtain rfl := List.mem_singleton.mp hq
      cases z with
      | inl x =>
        obtain ⟨t,ht⟩ := existsKey
        exact ⟨t,ht,shape.2.2 t ht⟩
      | inr y => exact shape
    · contradiction

/-- 对不可补的拒绝点只用显项约束。原模型的可扩充性不能套到这种点上。 -/
theorem dead_probe {p : Probe A} (dead : p.insert = none) (good : p.good old visible) (use : p.uses r)
    (charge : Pays old rs s r) :
    (∃ x, p.remove x ∧ s.allowed x) ∧
    (∀ q ∈ s.reads, ∃ x, q x ∧ p.point x) ∧
    (s.gives none ∨ ∃ x, s.gives (some x) ∧ ¬p.point x) := by
  obtain ⟨z,h,g,_⟩ := charge.output
  have shape := use.2
  rw [h] at shape
  have read : ∃ x, p.remove x ∧ Sum.inl x ∈ r.needs := by
    cases z with
    | inl x =>
      obtain ⟨_,⟨_,eq,_⟩|⟨a,ha,_⟩⟩ := good.2.2.1
      · simp [dead] at eq
      · exact ⟨a,ha,shape.2.2 a ha⟩
    | inr y => exact shape
  obtain ⟨x,hx,mem⟩ := read
  refine ⟨⟨x,hx,charge.inputs x mem⟩,?_,?_⟩
  · intro q hq
    obtain ⟨a,ha,m⟩ := charge.required q hq
    exact ⟨a,ha,use.1 a m⟩
  · cases z with
    | inl x => exact .inr ⟨x,g,shape.1⟩
    | inr y => exact .inl g

/-- 同一候选中实际选用的律，允许重合的旧位置名单和本组净下界。
    每组选取的具体律及其数量都可随候选变化。 -/
structure Group (A B : Type) where
  ranges : List (Range A)
  actual : List (Clause A B)
  credit : List (Clause A B)
  price : Nat

def Apart (old : Val A → Prop) (a b : Group A B) :=
  ∀ s ∈ a.ranges, ∀ t ∈ b.ranges, Excludes old s t

structure Certified (old : Val A → Prop) (rs kept : List (Clause A B)) (g : Group A B) : Prop where
  distinct : g.actual.Nodup
  covered : ∀ r ∈ g.actual, ∃ s ∈ g.ranges, Pays old rs s r
  overlap : ∀ r ∈ g.actual, r ∈ kept → r ∈ g.credit
  enough : g.price + g.credit.length ≤ g.actual.length

variable {kept : List (Clause A B)} {gs : List (Group A B)}

private theorem subset_size {X : Type} {xs ys : List X} (nd : xs.Nodup)
    (inc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length :=
  count nd Eq (fun x hx => ⟨x,inc x hx,rfl⟩) (fun _ _ _ _ _ u v => u.trans v.symm)

/-- 组内只需各自的不同性。跨组不同性由原模型上的检验推出。 -/
theorem independent (e : Exact rs old visible hidden)
    (ok : ∀ g ∈ gs, Certified old rs kept g) (tests : gs.Pairwise (Apart old)) :
    (gs.flatMap Group.actual).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun g hg => (ok g hg).distinct, tests.imp_of_mem ?_⟩
  intro g j hg hj sep x hx y hy
  obtain ⟨s,hs,a⟩ := (ok g hg).covered x hx
  obtain ⟨t,ht,b⟩ := (ok j hj).covered y hy
  exact separate e (sep s hs t ht) a b

private theorem split_bound {X : Type} (xs ys : List X) :
    (xs.filter (fun x => decide (x ∈ ys))).length +
      (xs.filter (fun x => !decide (x ∈ ys))).length = xs.length := by
  simpa only [List.length_append] using
    (List.filter_append_perm (fun x => decide (x ∈ ys)) xs).length_eq

noncomputable def fresh (kept : List (Clause A B)) (g : Group A B) :=
  g.actual.filter fun r => !decide (r ∈ kept)

private theorem after_credit (ok : ∀ g ∈ gs, Certified old rs kept g) :
    (gs.map Group.price).sum ≤ (gs.flatMap (fresh kept)).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have h := ok g (.head _)
    have debit : (g.actual.filter fun r => decide (r ∈ kept)).length ≤ g.credit.length := by
      apply subset_size (h.distinct.sublist List.filter_sublist)
      intro r hr
      obtain ⟨mem,taken⟩ := List.mem_filter.mp hr
      exact h.overlap r mem (of_decide_eq_true taken)
    have one : g.price ≤ (fresh kept g).length := by
      have eq := split_bound g.actual kept
      have := h.enough
      unfold fresh
      omega
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add one (ih fun i hi => ok i (.tail _ hi))

/-- 保留的旧律与各组净增可以在同一份实现上相加，不用假定它们预先分层。 -/
theorem joint (e : Exact rs old visible hidden)
    (nd : kept.Nodup) (before : ∀ r ∈ kept, r ∈ rs)
    (ok : ∀ g ∈ gs, Certified old rs kept g) (tests : gs.Pairwise (Apart old)) :
    kept.length + (gs.map Group.price).sum ≤ rs.length := by
  refine Nat.le_trans (Nat.add_le_add_left (after_credit ok) _) ?_
  rw [←List.length_append]
  have dis : (gs.flatMap (fresh kept)).Nodup := by
    have sublist : (gs.flatMap (fresh kept)).Sublist (gs.flatMap Group.actual) := by
      clear tests ok
      induction gs with
      | nil => exact .slnil
      | cons _ gs ih =>
        rw [List.flatMap_cons,List.flatMap_cons]
        exact List.Sublist.append List.filter_sublist ih
    exact (independent e ok tests).sublist sublist
  apply subset_size (List.nodup_append.mpr ⟨nd,dis,?_⟩)
  · intro r hr
    rcases List.mem_append.mp hr with left | right
    · exact before r left
    obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp right
    obtain ⟨_,_,p⟩ := (ok g hg).covered r (List.mem_filter.mp h).1
    exact p.mem
  · rintro r hr _ ha rfl
    obtain ⟨g,_,h⟩ := List.mem_flatMap.mp ha
    have off := (List.mem_filter.mp h).2
    simp [hr] at off

/-- 以新的推导替换旧位置，先从保留名单中撤去它们。撤项名单有重复时仍是安全下界。 -/
theorem replace (e : Exact rs old visible hidden) (prior retired : List (Clause A B))
    (nd : prior.Nodup) (before : ∀ r ∈ prior, r ∈ rs)
    (ok : ∀ g ∈ gs, Certified old rs (prior.filter fun r => !decide (r ∈ retired)) g)
    (tests : gs.Pairwise (Apart old)) :
    prior.length + (gs.map Group.price).sum ≤ rs.length + retired.length := by
  have paid := joint e (nd.sublist List.filter_sublist)
    (fun r hr => before r (List.mem_filter.mp hr).1) ok tests
  have gone : (prior.filter fun r => decide (r ∈ retired)).length ≤ retired.length :=
    subset_size (nd.sublist List.filter_sublist)
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have split := split_bound prior retired
  omega

end MedicalHarness.Unified.LayerCosts.Scope

/-! 将原表的有号模型和各组触发范围读为有限列表。只在合法模型中检验强制关系的反例。 -/
namespace MedicalHarness.Unified.LayerCosts.Scope.Finite
open Global Global.Joint Irredundance Irredundance.Factor

abbrev Terms := List Int

def val (xs : Terms) : Val Int := (· ∈ xs)
def subset (xs ys : Terms) : Bool := xs.all ys.contains

private theorem covered {xs ys : Terms} : subset xs ys = true ↔ sub (val xs) (val ys) := by
  simp only [subset,List.all_eq_true,List.contains_iff_mem]
  rfl

def checkLaw (v : Terms) (r : Law Int) : Bool :=
  !(subset r.needs v) || r.gives.any v.contains

def model (t : List (Law Int)) (v : Terms) : Bool :=
  v.all (fun x => !v.contains (-x)) && t.all (checkLaw v)

theorem model_ok {t : List (Law Int)} {v : Terms} (h : model t v) :
    table Replay.consistent t (val v) := by
  obtain ⟨valid,all⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro x hx nx
    have no := List.all_eq_true.mp valid x hx
    simp at no
    exact no nx
  · intro r hr ready
    have ok := List.all_eq_true.mp all r hr
    have uses : subset r.needs v := covered.mpr ready
    cases eq : r.gives with
    | none => simp [checkLaw,uses,eq] at ok
    | some x =>
      refine ⟨x,rfl,?_⟩
      simpa [checkLaw,uses,eq,val] using ok

structure Arm where
  model : Terms
  allowed : Terms
  gives : List (Option Int)
  reads : List Terms
  absent : List Terms
  forces : List (Terms × Terms)

def Arm.range (a : Arm) : Range Int where
  model := val a.model
  allowed := val a.allowed
  gives := (· ∈ a.gives)
  reads := a.reads.map val
  absent := a.absent.map val
  forces := a.forces.map fun p => (val p.1,val p.2)

def side (ms : List Terms) (a b : Arm) : Bool :=
  a.reads.any (fun q => !q.any fun x => a.allowed.contains x && b.allowed.contains x) ||
  a.absent.any (subset b.model) ||
  a.forces.any (fun p => ms.any fun u =>
    subset b.model u && subset p.1 u && !(subset p.2 u))

def check (ms : List Terms) (a b : Arm) : Bool :=
  !(a.gives.any b.gives.contains) || side ms a b || side ms b a

variable {old : Val Int → Prop} {ms : List Terms} {a b : Arm}

private theorem side_ok (ok : ∀ u ∈ ms, old (val u)) (test : side ms a b) :
    Against old a.range b.range := by
  simp only [side,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at test
  rcases test with (⟨q,h,no⟩|⟨d,h,le⟩)|⟨p,h,u,m,⟨incl,base⟩,miss⟩
  · refine Or.inl ⟨val q,List.mem_map.mpr ⟨_,h,rfl⟩,?_⟩
    rintro ⟨x,hx,left,right⟩
    simp at no
    exact no x hx left right
  · exact .inr (.inl ⟨val d,List.mem_map.mpr ⟨_,h,rfl⟩,covered.mp le⟩)
  · refine .inr (.inr ⟨(val p.1,val p.2),List.mem_map.mpr ⟨_,h,rfl⟩,val u,ok u m,
      covered.mp incl,covered.mp base,?_⟩)
    intro yes
    simp [covered.mpr (show sub (val p.2) (val u) from yes)] at miss

theorem check_ok (ok : ∀ u ∈ ms, old (val u)) (test : check ms a b) :
    Excludes old a.range b.range := by
  simp only [check,Bool.or_eq_true] at test
  rcases test with (no|h)|h
  · apply Or.inl
    rintro ⟨x,left,right⟩
    have yes := (List.any_eq_true (l:=a.gives) (p:=b.gives.contains)).mpr
      ⟨x,left,List.contains_iff_mem.mpr right⟩
    simp [yes] at no
  · exact .inr (.inl (side_ok ok h))
  · exact .inr (.inr (side_ok ok h))

/-- 只取不同组的笛卡尔积。组内各律的不同性由该组的局部计数证明。 -/
def verify (ms : List Terms) : List (List Arm) → Bool
  | [] => true
  | g :: gs => (gs.all fun h => g.all fun p => h.all (check ms p)) && verify ms gs

def comparisons : List (List Arm) → Nat
  | [] => 0
  | g :: gs => g.length * (gs.map List.length).sum + comparisons gs

def ApartLists (old : Val Int → Prop) (l r : List (Range Int)) :=
  ∀ x ∈ l, ∀ y ∈ r, Excludes old x y

theorem verify_ok (ok : ∀ u ∈ ms, old (val u)) {ls : List (List Arm)}
    (test : verify ms ls) : (ls.map (List.map Arm.range)).Pairwise (ApartLists old) := by
  induction ls with
  | nil => exact .nil
  | cons g gs ih =>
    obtain ⟨pairs,rest⟩ := Bool.and_eq_true_iff.mp test
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest⟩
    intro h hh x hx y hy
    obtain ⟨other,mem,rfl⟩ := List.mem_map.mp hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact check_ok ok (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp pairs other mem) p hp) q hq)

end MedicalHarness.Unified.LayerCosts.Scope.Finite
