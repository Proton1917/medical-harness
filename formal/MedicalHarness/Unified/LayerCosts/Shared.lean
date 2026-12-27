import MedicalHarness.Unified.LayerCosts.Scope

/-! 两对缺项点分别共用一个显出口时，唯一的隐入口必须在另一点重现。
    用第三份缺项点检验这种重现能否和另一列的给值相容。 -/
namespace MedicalHarness.Unified.LayerCosts.DualRoutes
open Global Global.Joint Irredundance Irredundance.Factor
open Section.Outputs SupportPath

variable {A B : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
  {rs : List (Clause A B)} {r : Clause A B}

/-- 每个点都能单独补回目标，两个点共有的可见前件仍不足以给出它。 -/
structure Pair (A : Type) where
  left : Val A
  right : Val A
  base : List A
  goal : A

def Pair.bg (p : Pair A) : Val A := (· ∈ p.base)
def Pair.side (p : Pair A) (v : Val A) := v = p.left ∨ v = p.right

structure Valid (old visible : Val A → Prop) (p : Pair A) : Prop where
  left : Section.Hole old visible p.left p.goal
  right : Section.Hole old visible p.right p.goal
  shared : sub (meet p.left p.right) p.bg
  legal : old p.bg
  omitGoal : ¬p.bg p.goal

def Exit (rs : List (Clause A B)) (p : Pair A) (r : Clause A B) :=
  r ∈ rs ∧ r.gives = some (.inl p.goal) ∧ (On rs p.left r ∨ On rs p.right r)

abbrev StrongAt (rs : List (Clause A B)) (old : Val A → Prop)
    (hidden : Val B → Prop) (p : Pair A) (z : B) :=
  Strong.forces rs old hidden p.base p.goal p.goal (.inr z)

/-- 充分的隐项可以是所读的一项，也可以在本步首次产生。 -/
def Signal (rs : List (Clause A B)) (old : Val A → Prop)
    (hidden : Val B → Prop) (p : Pair A) (r : Clause A B) :=
  ∃ z, StrongAt rs old hidden p z ∧ (Sum.inr z ∈ r.needs ∨ r.gives = some (.inr z))

def Gate (rs : List (Clause A B)) (old : Val A → Prop)
    (hidden : Val B → Prop) (p : Pair A) (r : Clause A B) :=
  r ∈ rs ∧ On rs p.left r ∧ Hidden r ∧ (¬vis r p.bg ∨ Signal rs old hidden p r)

def Other (rs : List (Clause A B)) (old : Val A → Prop)
    (hidden : Val B → Prop) (p : Pair A) (r : Clause A B) :=
  r ∈ rs ∧ On rs p.right r ∧ Hidden r ∧ Signal rs old hidden p r

/-- 固定可见赋值，只重放隐推导。读到背景外显项的那几步由另一份扩充补足。
    这里不允许把待补的显后件先放回再取得隐项。 -/
theorem replay {v u : Val A} {w : Val B} (model : Models rs u w)
    (supply : ∀ t ∈ rs, On rs v t → ¬vis t u →
      ∀ b, t.gives = some (.inr b) → w b) :
    sub (H rs v) w := by
  intro y hy
  induction hy with
  | step t b mem out seen inputs ih =>
    by_cases inside : vis t u
    · obtain ⟨x,g,on⟩ := model t mem (body.mpr ⟨inside,ih⟩)
      rw [Option.some.inj (g.symm.trans out)] at on
      exact on
    · exact supply t mem ⟨seen,inputs⟩ inside b out

variable {p q : Pair A}

/-- 只有一个直接入口时，其隐后件在共同背景上足以恢复出口。 -/
theorem sufficient {b : B} (g : r.gives = some (.inr b))
    (sole : ∀ t ∈ rs, On rs p.left t → Hidden t → ¬vis t p.bg → t = r)
    {out : Clause A B} (mem : out ∈ rs) (goal : out.gives = some (.inl p.goal))
    (common : vis out p.bg) (needs : hid out (H rs p.left)) :
    StrongAt rs old hidden p b := by
  intro u w _ base _ model on
  have supply : sub (H rs p.left) w := by
    apply replay model
    intro t m use away z gives
    have off : ¬vis t p.bg := fun v => away fun a ha => base a (v a ha)
    obtain rfl := sole t m use ⟨z,gives⟩ off
    have same : b = z := Sum.inr.inj (Option.some.inj (g.symm.trans gives))
    exact same ▸ (show w b from on)
  obtain ⟨x,e,h⟩ := model out mem (body.mpr
    ⟨fun a ha => base a (common a ha), fun z hz => supply z (needs z hz)⟩)
  rw [Option.some.inj (e.symm.trans goal)] at h
  exact ⟨h,h⟩

/-- 入口唯一，并无其他隐律能读到它的充分后件时，背景外至多再见这一项。 -/
theorem first_only {b : B} (g : r.gives = some (.inr b))
    (strong : StrongAt rs old hidden p b)
    (one : ∀ t, Gate rs old hidden p t → t = r) :
    sub (H rs p.left) (put (H rs p.bg) b) := by
  intro z hz
  induction hz with
  | step t y mem out seen inputs ih =>
    by_cases same : t = r
    · subst t
      exact Or.inr (Sum.inr.inj (Option.some.inj (out.symm.trans g)))
    have skip := fun extra => same (one t ⟨mem,⟨seen,inputs⟩,⟨y,out⟩,extra⟩)
    have base : vis t p.bg := Classical.byContradiction fun no => skip (.inl no)
    left
    apply h_closed t mem y out base
    intro x hx
    rcases ih x hx with haveX|eq
    · exact haveX
    · subst x
      exact (skip (.inr ⟨b,strong,.inl hx⟩)).elim

/-- 同一出口和同一隐步各只能用一次时，另一点也得推出这条隐步的后件。
    入口可以要求背景外的多个显项，未预设候选标记的名字或取值函数。 -/
theorem shared_signal (e : Exact rs old visible hidden) (v : Valid old visible p)
    (oneOut : ∀ r s, Exit rs p r → Exit rs p s → r = s)
    (oneGate : ∀ r s, Gate rs old hidden p r → Gate rs old hidden p s → r = s) :
    ∃ t b, Gate rs old hidden p t ∧ t.gives = some (.inr b) ∧
      StrongAt rs old hidden p b ∧ H rs p.right b := by
  obtain ⟨bad,leg,cap,_⟩ := v.left
  obtain ⟨bad',leg',cap',_⟩ := v.right
  obtain ⟨out,mem,goal,visL,hidL⟩ := e.fire bad leg cap
  obtain ⟨other,m,g,visR,hidR⟩ := e.fire bad' leg' cap'
  have use : Exit rs p out := ⟨mem,goal,.inl ⟨visL,hidL⟩⟩
  obtain rfl := oneOut out other use ⟨m,g,.inr ⟨visR,hidR⟩⟩
  have both : vis out p.bg := fun x hx => v.shared x ⟨visL x hx,visR x hx⟩
  obtain ⟨t,mt,x,y,off,head⟩ := Section.first_read e bad leg cap v.legal v.omitGoal
  rcases head with direct|⟨b,outB,_,_⟩
  · exact (off (oneOut out t use ⟨mt,direct,.inl ⟨x,y⟩⟩ ▸ both)).elim
  have gate : Gate rs old hidden p t := ⟨mt,⟨x,y⟩,⟨b,outB⟩,.inl off⟩
  have unique : ∀ s, Gate rs old hidden p s → s = t := fun s a => oneGate s t a gate
  have strong : StrongAt rs old hidden p b :=
    sufficient outB (fun s ms hit kind outside => unique s ⟨ms,hit,kind,.inl outside⟩)
      mem goal both hidL
  refine ⟨t,b,gate,outB,strong,?_⟩
  apply Classical.byContradiction
  intro no
  have small := first_only outB strong unique
  have inside : hid out (H rs p.bg) := by
    intro z hz
    exact (small z (hidL z hz)).resolve_right fun eq => no (eq ▸ hidR z hz)
  obtain ⟨a,eq,on⟩ := e.model v.legal out mem (body.mpr ⟨both,inside⟩)
  rw [Option.some.inj (eq.symm.trans goal)] at on
  exact v.omitGoal on

/-- 另一列，扣去一个可见条件后可用第二对的右点补入，却仍缺本列结论。 -/
structure Trial (A : Type) where
  point : Val A
  goal : A
  counter : Val A

structure Trial.Valid (old visible : Val A → Prop) (p : Pair A) (v : Trial A) : Prop where
  issue : Section.Hole old visible v.point v.goal
  model : old v.counter
  incl : sub p.right v.counter
  missing : ¬v.counter v.goal

def Trial.read (rs : List (Clause A B)) (v : Trial A) (r : Clause A B) :=
  r ∈ rs ∧ On rs v.point r ∧ ¬vis r v.counter ∧
    (r.gives = some (.inl v.goal) ∨ Hidden r)

def First (rs : List (Clause A B)) (old : Val A → Prop)
    (hidden : Val B → Prop) (p : Pair A) (r : Clause A B) :=
  Exit rs p r ∨ Gate rs old hidden p r ∨ Other rs old hidden p r

def Second (rs : List (Clause A B)) (old : Val A → Prop)
    (hidden : Val B → Prop) (p : Pair A) (v : Trial A) (r : Clause A B) :=
  Exit rs p r ∨ Gate rs old hidden p r ∨ v.read rs r

/-- 已占的律在指定用途下至多一条。此处只限制旧分配，候选仍可另添任意多条。 -/
def Single (paid role : Clause A B → Prop) :=
  ∀ r s, role r → role s → paid r → paid s → r = s

variable {paid : Clause A B → Prop} {v : Trial A}

theorem first_charge (e : Exact rs old visible hidden) (ok : Valid old visible p)
    (out : Single paid (Exit rs p)) (gate : Single paid (Gate rs old hidden p))
    (avoid : ∀ t, Other rs old hidden p t → ¬paid t) :
    ∃ t, First rs old hidden p t ∧ ¬paid t := by
  apply Classical.byContradiction
  intro no
  have all (t) (a : First rs old hidden p t) : paid t :=
    Classical.byContradiction fun off => no ⟨t,a,off⟩
  obtain ⟨_,b,_,_,strong,proof⟩ := shared_signal e ok
    (fun r s x y => out r s x y (all _ (.inl x)) (all _ (.inl y)))
    (fun r s x y => gate r s x y (all _ (.inr (.inl x))) (all _ (.inr (.inl y))))
  cases proof with
  | step t _ mem g seen needs =>
    have a : Other rs old hidden p t :=
      ⟨mem,⟨seen,needs⟩,⟨_,g⟩,_,strong,.inr g⟩
    exact avoid t a (all t (.inr (.inr a)))

/-- 若另一列也只能读同一入口，则它所缺的隐项已经由右点补足。
    用合法反模型排除这种重用。 -/
theorem second_charge (e : Exact rs old visible hidden) (ok : Valid old visible q)
    (test : v.Valid old visible q)
    (out : Single paid (Exit rs q))
    (gate : Single paid (fun r => Gate rs old hidden q r ∨ v.read rs r)) :
    ∃ t, Second rs old hidden q v t ∧ ¬paid t := by
  apply Classical.byContradiction
  intro no
  have all (t) (a : Second rs old hidden q v t) : paid t :=
    Classical.byContradiction fun off => no ⟨t,a,off⟩
  obtain ⟨r,b,entry,g,_,right⟩ := shared_signal e ok
    (fun r s x y => out r s x y (all _ (.inl x)) (all _ (.inl y)))
    (fun r s x y => gate r s (.inl x) (.inl y) (all _ (.inr (.inl x))) (all _ (.inr (.inl y))))
  obtain ⟨bad,leg,cap,_⟩ := test.issue
  obtain ⟨s,mem,seen,needs,off,gives⟩ := Section.first_read e bad leg cap test.model test.missing
  have used : v.read rs s :=
    ⟨mem,⟨seen,needs⟩,off,gives.imp_right (fun ⟨z,h,_⟩ => ⟨z,h⟩)⟩
  obtain rfl := gate r s (.inl entry) (.inr used)
    (all r (.inr (.inl entry))) (all s (.inr (.inr used)))
  rcases gives with direct|⟨z,other,_,absent⟩
  · cases Option.some.inj (g.symm.trans direct)
  · obtain rfl := Sum.inr.inj (Option.some.inj (g.symm.trans other))
    exact absent (h_mono rs test.incl b right)

/-- 第一对能启动的律既无法直接读第二对的专用前件，也不能保证第二对的目标。 -/
structure Apart (old : Val A → Prop) (p q : Pair A) (v : Trial A) : Prop where
  different : p.goal ≠ q.goal
  common : ∀ w, p.side w → sub (meet w q.left) q.bg
  outside : ∀ w, p.side w → sub (meet w v.point) v.counter
  witness : ∀ w, p.side w → ∃ m, old m ∧ sub w m ∧ contains m q.base ∧ ¬m q.goal

theorem separate (e : Exact rs old visible hidden) (test : Apart old p q v)
    (f : First rs old hidden p r) {s : Clause A B} (g : Second rs old hidden q v s) :
    r ≠ s := by
  rintro rfl
  have notOut : r.gives ≠ some (.inl q.goal) := by
    intro out
    rcases f with ⟨_,direct,_⟩|⟨_,_,⟨_,d⟩,_⟩|⟨_,_,⟨_,d⟩,_⟩
    · exact test.different (Sum.inl.inj (Option.some.inj (direct.symm.trans out)))
    · cases Option.some.inj (d.symm.trans out)
    · cases Option.some.inj (d.symm.trans out)
  have fired : ∃ w, p.side w ∧ On rs w r := by
    rcases f with ⟨_,_,l|r'⟩|⟨_,l,_⟩|⟨_,r',_⟩
    · exact ⟨_,.inl rfl,l⟩
    · exact ⟨_,.inr rfl,r'⟩
    · exact ⟨_,.inl rfl,l⟩
    · exact ⟨_,.inr rfl,r'⟩
  obtain ⟨w,side,hit⟩ := fired
  rcases g with ⟨_,out,_⟩|⟨mem,used,_,kind⟩|⟨_,read,off,_⟩
  · exact notOut out
  · rcases kind with off|⟨b,strong,how⟩
    · exact off fun a ha => test.common w side a ⟨hit.1 a ha,used.1 a ha⟩
    obtain ⟨m,ok,incl,base,miss⟩ := test.witness w side
    obtain ⟨_,z,leg,model⟩ := (e.iff m).mp ok
    have ready : contains (ext rs m) r.needs :=
      fun x hx => ext_mono rs incl x (body.mpr hit x hx)
    apply miss
    apply And.left (b := m q.goal)
    apply strong m (H rs m) ok base (e.down _ _ leg (h_sound model)) (e.model ok)
    rcases how with read|out
    · exact ready _ read
    obtain ⟨x,eq,on⟩ := e.model ok r mem ready
    rw [Option.some.inj (eq.symm.trans out)] at on
    exact on
  · exact off fun a ha => test.outside w side a ⟨hit.1 a ha,read.1 a ha⟩

/-- 按两组各自的触发范围取出新律，不改变原先保留的选择。 -/
theorem two_charges (e : Exact rs old visible hidden)
    (a : Valid old visible p) (b : Valid old visible q)
    (test : v.Valid old visible q) (sep : Apart old p q v)
    (outP : Single paid (Exit rs p)) (gateP : Single paid (Gate rs old hidden p))
    (otherP : ∀ t, Other rs old hidden p t → ¬paid t)
    (outQ : Single paid (Exit rs q))
    (gateQ : Single paid (fun r => Gate rs old hidden q r ∨ v.read rs r)) :
    ∃ r s, First rs old hidden p r ∧ Second rs old hidden q v s ∧
      ¬paid r ∧ ¬paid s ∧ r ≠ s := by
  obtain ⟨r,hr,nr⟩ := first_charge e a outP gateP otherP
  obtain ⟨s,hs,ns⟩ := second_charge e b test outQ gateQ
  exact ⟨r,s,hr,hs,nr,ns,separate e sep hr hs⟩

end MedicalHarness.Unified.LayerCosts.DualRoutes

/-! 五个缺项点的计费范围。触发模型取补回后的原赋值，允许读的可见量仍限于缺项点。 -/
namespace MedicalHarness.Unified.LayerCosts.DualRoutes
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Section.Outputs
open scoped Classical

variable {A B : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
  {rs kept : List (Clause A B)} {r : Clause A B} {p q : Pair A} {v : Trial A}
  {w d : Val A} {y : A}

def exitAt (w : Val A) (y : A) : Scope.Range A where
  model := put w y
  allowed := w
  gives := (· = some y)

def readsAt (w : Val A) (y : A) (d : Val A) (allow : Bool) : Scope.Range A where
  model := put w y
  allowed := w
  gives := fun z => z = none ∨ (allow = true ∧ z = some y)
  reads := [fun x => w x ∧ ¬d x]

def signalAt (w : Val A) (p : Pair A) : Scope.Range A where
  model := put w p.goal
  allowed := w
  gives := (· = none)
  forces := [(p.bg, (· = p.goal))]

def commonRanges (p : Pair A) :=
  [exitAt p.left p.goal, exitAt p.right p.goal, readsAt p.left p.goal p.bg false,
   signalAt p.left p]

def firstRanges (p : Pair A) := commonRanges p ++ [signalAt p.right p]
def secondRanges (q : Pair A) (v : Trial A) :=
  commonRanges q ++ [readsAt v.point v.goal v.counter true]

private theorem cap_on (on : On rs w r) :
    contains (ext rs (put w y)) r.needs :=
  fun a ha => ext_mono rs (fun _ hx => .inl hx) a (body.mpr on a ha)

private theorem exit_pays (m : old (put w y)) (mem : r ∈ rs)
    (on : On rs w r) (g : r.gives = some (.inl y)) :
    Scope.Pays old rs (exitAt w y) r :=
  ⟨mem,m,cap_on on,on.1,⟨_,g,rfl,by simp [exitAt]⟩,by simp [exitAt],by simp [exitAt]⟩

private theorem read_pays {allow : Bool} (m : old (put w y)) (mem : r ∈ rs)
    (on : On rs w r) (outside : ¬vis r d)
    (output : Hidden r ∨ (allow = true ∧ r.gives = some (.inl y))) :
    Scope.Pays old rs (readsAt w y d allow) r := by
  refine ⟨mem,m,cap_on on,on.1,?_,?_,by simp [readsAt]⟩
  · rcases output with ⟨b,g⟩|⟨yes,g⟩
    · exact ⟨_,g,.inl rfl,by simp [readsAt]⟩
    · exact ⟨_,g,.inr ⟨yes,rfl⟩,by simp [readsAt]⟩
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    obtain ⟨a,ha,n⟩ : ∃ a, Sum.inl a ∈ r.needs ∧ ¬d a := by
      exact Classical.byContradiction fun no => outside fun a ha =>
        Classical.byContradiction fun off => no ⟨a,ha,off⟩
    exact ⟨a,⟨on.1 a ha,n⟩,ha⟩

private theorem signal_pays (e : Exact rs old visible hidden)
    (m : old (put w p.goal)) (mem : r ∈ rs) (on : On rs w r)
    (kind : Hidden r) (signal : Signal rs old hidden p r) :
    Scope.Pays old rs (signalAt w p) r := by
  obtain ⟨b,g⟩ := kind
  refine ⟨mem,m,cap_on on,on.1,⟨_,g,rfl,by simp [signalAt]⟩,by simp [signalAt],?_⟩
  intro a ha u ok base hit
  obtain rfl := List.mem_singleton.mp ha
  obtain ⟨z,strong,use⟩ := signal
  have forced := Scope.force_step e mem strong use ok base hit
  rintro x rfl
  exact forced.1

theorem common_pays (e : Exact rs old visible hidden) (a : Valid old visible p)
    (used : Exit rs p r ∨ Gate rs old hidden p r) :
    ∃ s ∈ commonRanges p, Scope.Pays old rs s r := by
  rcases used with ⟨mem,g,on|on⟩|⟨mem,on,kind,off|strong⟩
  · exact ⟨_,.head _,exit_pays a.left.2.2.1 mem on g⟩
  · exact ⟨_,.tail _ (.head _),exit_pays a.right.2.2.1 mem on g⟩
  · exact ⟨_,.tail _ (.tail _ (.head _)),read_pays a.left.2.2.1 mem on off (.inl kind)⟩
  · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),
      signal_pays e a.left.2.2.1 mem on kind strong⟩

theorem first_pays (e : Exact rs old visible hidden) (a : Valid old visible p)
    (used : First rs old hidden p r) :
    ∃ s ∈ firstRanges p, Scope.Pays old rs s r := by
  rcases or_assoc.symm.mp used with pos | ⟨mem,on,kind,signal⟩
  · obtain ⟨s,hs,paid⟩ := common_pays e a pos
    exact ⟨s,List.mem_append.mpr (.inl hs),paid⟩
  · exact ⟨_,List.mem_append.mpr (.inr (.head _)),signal_pays e a.right.2.2.1 mem on kind signal⟩

theorem second_pays (e : Exact rs old visible hidden) (b : Valid old visible q)
    (test : v.Valid old visible q) (used : Second rs old hidden q v r) :
    ∃ s ∈ secondRanges q v, Scope.Pays old rs s r := by
  rcases or_assoc.symm.mp used with pos | ⟨mem,on,off,output⟩
  · obtain ⟨s,hs,paid⟩ := common_pays e b pos
    exact ⟨s,List.mem_append.mpr (.inl hs),paid⟩
  · refine ⟨_,List.mem_append.mpr (.inr (.head _)),read_pays test.issue.2.2.1 mem on off ?_⟩
    exact output.elim (fun h => .inr ⟨rfl,h⟩) Or.inl

def group (p q : Pair A) (v : Trial A) (r s : Clause A B) : Scope.Group A B where
  ranges := firstRanges p ++ secondRanges q v
  actual := [r,s]
  credit := []
  price := 2

/-- 每个已有位置按可读项、可给后件及触发模型核实。曾计而拟撤下的位置不在 kept 中。 -/
structure Slots (rs : List (Clause A B)) (old : Val A → Prop) (hidden : Val B → Prop)
    (p q : Pair A) (v : Trial A) (kept : List (Clause A B)) : Prop where
  exitP : Single (· ∈ kept) (Exit rs p)
  gateP : Single (· ∈ kept) (Gate rs old hidden p)
  otherP : ∀ t, Other rs old hidden p t → t ∉ kept
  exitQ : Single (· ∈ kept) (Exit rs q)
  gateQ : Single (· ∈ kept) (fun r => Gate rs old hidden q r ∨ v.read rs r)

theorem certified (e : Exact rs old visible hidden)
    (a : Valid old visible p) (b : Valid old visible q)
    (test : v.Valid old visible q) (sep : Apart old p q v)
    (slots : Slots rs old hidden p q v kept) :
    ∃ r s, Scope.Certified old rs kept (group p q v r s) := by
  obtain ⟨r,s,h,k,nr,ns,ne⟩ := two_charges e a b test sep slots.exitP slots.gateP
    slots.otherP slots.exitQ slots.gateQ
  obtain ⟨x,hx,u⟩ := first_pays e a h
  obtain ⟨y,hy,w⟩ := second_pays e b test k
  refine ⟨r,s,by simp [group,ne],?_,?_,by simp [group]⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|tail
    · exact ⟨x,List.mem_append.mpr (.inl hx),u⟩
    obtain rfl := List.mem_singleton.mp tail
    exact ⟨y,List.mem_append.mpr (.inr hy),w⟩
  · intro z hz taken
    rcases List.mem_cons.mp hz with rfl|tail
    · exact (nr taken).elim
    obtain rfl := List.mem_singleton.mp tail
    exact (ns taken).elim

noncomputable def release (prior : List (Clause A B)) (t : Clause A B) :=
  prior.filter fun r => !decide (r ∈ [t])

/-- 原先一条的计数先撤下。两条新律按同一个实现取出，故下界净增一条。 -/
theorem replace_one (e : Exact rs old visible hidden)
    (a : Valid old visible p) (b : Valid old visible q)
    (test : v.Valid old visible q) (sep : Apart old p q v)
    (prior : List (Clause A B)) (t : Clause A B) (nd : prior.Nodup)
    (before : ∀ r ∈ prior, r ∈ rs)
    (slots : Slots rs old hidden p q v (release prior t)) :
    prior.length + 1 ≤ rs.length := by
  obtain ⟨r,s,ok⟩ := certified e a b test sep slots
  have joined := Scope.replace (gs := [group p q v r s]) e prior [t] nd before
    (fun _ h => (List.mem_singleton.mp h).symm ▸ ok) (by simp)
  simp [group] at joined
  omega

end MedicalHarness.Unified.LayerCosts.DualRoutes

namespace MedicalHarness.Unified.LayerCosts.TwoInputs
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope
open scoped Classical

variable {A B : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
  {rs : List (Clause A B)} {d : List A} {a j h : A} {v : Val A}

/-- 在 v 补回 h 的推导中读到一个强项。需要时另指定直接读取的可见输入。
    三处推导始终共用同一背景 d 和目标 j。 -/
def through (d : List A) (j : A) (v : Val A) (h : A) (x : Option A) : Range A where
  model := put v h
  allowed := v
  gives := fun p => p = none ∨ p = some h
  reads := x.toList.map fun y => (· = y)
  forces := [(fun y => y ∈ d, fun y => y = j)]

def outlet (v : Val A) (h : A) : Range A where
  model := put v h
  allowed := v
  gives := (· = some h)

/-- 从 v 的最小隐闭包到缺少的可见后件，只用隐步及最后一个显步。
    若另一模型已能给出 v 中全部未屏蔽项，却少了目标 h，
    则至少有一次从屏蔽项走向该模型缺失的非屏蔽项。 -/
private theorem leave (e : Exact rs old visible hidden) (gap : Section.Hole old visible v h)
    (s : Val (A ⊕ B)) (weak : ¬s (.inl h))
    {u : Val A} {w : Val B} (model : Models rs u w) (miss : ¬u h)
    (base : ∀ x, v x → ¬s (.inl x) → u x) :
    ∃ r ∈ rs, Section.Outputs.On rs v r ∧ (∃ y ∈ r.needs, s y) ∧
      ∃ z, r.gives = some z ∧ (kind z = none ∨ kind z = some h) ∧ ¬s z ∧ ¬Sum.elim u w z := by
  apply Classical.byContradiction
  intro no
  have pass (r : Clause A B) (mem : r ∈ rs) (on : Section.Outputs.On rs v r)
      (z) (out : r.gives = some z) (target : kind z = none ∨ kind z = some h)
      (ns : ¬s z) (ih : ∀ x, Sum.inr x ∈ r.needs → ¬s (.inr x) → w x) :
      Sum.elim u w z := by
    apply Classical.byContradiction
    intro lost
    have nr (y) (m : y ∈ r.needs) : ¬s y :=
      fun sy => no ⟨r,mem,on,⟨y,m,sy⟩,z,out,target,ns,lost⟩
    obtain ⟨x,g,p⟩ := model r mem (body.mpr
      ⟨fun x m => base x (on.1 x m) (nr _ m), fun x m => ih x m (nr _ m)⟩)
    exact lost (Option.some.inj (g.symm.trans out) ▸ p)
  have move (x) (hx : H rs v x) : ¬s (.inr x) → w x := by
    induction hx with
    | step r z mem out use hide ih =>
      exact fun ns => pass r mem ⟨use,hide⟩ _ out (.inl rfl) ns ih
  obtain ⟨r,mem,out,use,hide⟩ := e.fire gap.1 gap.2.1 gap.2.2.1
  exact miss (pass r mem ⟨use,hide⟩ _ out (.inr rfl) weak (fun x m => move x (hide x m)))

private theorem price (e : Exact rs old visible hidden) (gap : Section.Hole old visible v h)
    {r : Clause A B} (mem : r ∈ rs) (on : Section.Outputs.On rs v r)
    {z} (out : r.gives = some z) (target : kind z = none ∨ kind z = some h)
    {y} (read : y ∈ r.needs) (strong : Strong.forces rs old hidden d j j y)
    {x : Option A} (direct : ∀ a, x = some a → Sum.inl a ∈ r.needs) :
    Pays old rs (through d j v h x) r := by
  refine ⟨mem,gap.2.2.1,?_,on.1,⟨z,out,target,by simp [through]⟩,?_,?_⟩
  · exact fun a m => ext_mono rs (fun _ p => Or.inl p : sub v (put v h)) a (body.mpr on a m)
  · intro f m
    cases x with
    | none => simp [through] at m
    | some a =>
      obtain rfl := List.mem_singleton.mp m
      exact ⟨a,rfl,direct _ rfl⟩
  · intro p hp u ok given active
    obtain rfl := List.mem_singleton.mp hp
    rintro x rfl
    exact (force_step e mem strong (.inl read) ok given active).1

/-- 强入口引出另一非强结论时，必有一条可计费的律给非强项。 -/
private theorem weak_head (e : Exact rs old visible hidden) (gap : Section.Hole old visible v h)
    (rest : old (erase v a)) (src : Strong.forces rs old hidden d j j (.inl a))
    (weak : ¬Strong.forces rs old hidden d j j (.inl h)) :
    ∃ r, Pays old rs (through d j v h none) r ∧
      ∃ z, r.gives = some z ∧ ¬Strong.forces rs old hidden d j j z := by
  obtain ⟨r,mem,on,⟨y,read,hit⟩,z,out,target,ns,_⟩ :=
    leave e gap _ weak (e.model rest) (fun hv => gap.2.2.2 hv.1)
      (fun x hx nx => ⟨hx,fun eq => nx (eq.symm ▸ src)⟩)
  exact ⟨r,price e gap mem on out target read hit (by simp),z,out,ns⟩

/-- 已知 r 的后件不强。在余项全含于 d 的一路上，
    若撤入口就不能得 j，必有另一条律直接读取这个入口。 -/
private theorem other_read (e : Exact rs old visible hidden) (gap : Section.Hole old visible v j)
    (rest : sub (erase v a) (· ∈ d)) (input : v a)
    (src : Strong.forces rs old hidden d j j (.inl a))
    {r : Clause A B} {z} (g : r.gives = some z) (weak : ¬Strong.forces rs old hidden d j j z) :
    ∃ t, Pays old rs (through d j v j (some a)) t ∧ t ≠ r := by
  unfold Strong.forces at weak
  obtain ⟨u,n⟩ := Classical.not_forall.mp weak
  obtain ⟨w,n⟩ := Classical.not_forall.mp n
  simp only [Classical.not_imp] at n
  obtain ⟨_,given,_,m,p,no⟩ := n
  have diff : j ≠ a := fun eq => gap.2.2.2 (eq.symm ▸ input)
  obtain ⟨t,mem,on,⟨y,read,rfl⟩,x,out,target,_,off⟩ :=
    leave e gap (· = .inl a) (fun eq => diff (Sum.inl.inj eq)) m (fun h => no ⟨h,h⟩)
      (fun b hb nb => given b (rest b ⟨hb,fun eq => nb (congrArg Sum.inl eq)⟩))
  refine ⟨t,price e gap mem on out target read src ?_,?_⟩
  · intro b eq
    exact Option.some.inj eq ▸ read
  · rintro rfl
    exact off (Option.some.inj (g.symm.trans out) ▸ p)

private theorem last_step (e : Exact rs old visible hidden) (gap : Section.Hole old visible v h) :
    ∃ r, Pays old rs (outlet v h) r := by
  obtain ⟨r,mem,out,use,hide⟩ := e.fire gap.1 gap.2.1 gap.2.2.1
  refine ⟨r,mem,gap.2.2.1,?_,use,⟨_,out,rfl,by simp [outlet]⟩,by simp [outlet],by simp [outlet]⟩
  exact fun x m => ext_mono rs (fun _ p => Or.inl p : sub v (put v h)) x (body.mpr ⟨use,hide⟩ x m)

private theorem reads {r : Clause A B} (pay : Pays old rs (through d j v h (some a)) r) :
    Sum.inl a ∈ r.needs := by
  obtain ⟨x,eq,m⟩ := pay.required (· = a) (by simp [through])
  exact eq ▸ m

/-- 依次取第一路的旁支、第一路的直接入口和出口、第二路的旁支与直接入口。
    每个可见域参数给的是补回目标前的取值。 -/
def ranges (d : List A) (j b x q h : A) (u v w z : Val A) : List (Range A) :=
  [through d j u q none, through d j v j (some b), outlet v j,
    through d j w h none, through d j z j (some x)]

/-- 两路 b、x 在同一背景 d 下都强制 j，另可分别引出非强的 q、h。
    五个范围中可复用的旧律若仅有给定四个位置，就必有一步需另行计费。
    前提中的缺项、撤项、强与非强见证都在原模型上检查。 -/
theorem additional (e : Exact rs old visible hidden)
    {b x q : A} {u w z : Val A}
    (uq : Section.Hole old visible u q) (vj : Section.Hole old visible v j)
    (wh : Section.Hole old visible w h) (zj : Section.Hole old visible z j)
    (remove_b : old (erase u b)) (remove_x : old (erase w x))
    (rest_b : sub (erase v b) (· ∈ d)) (rest_x : sub (erase z x) (· ∈ d))
    (has_b : v b) (has_x : z x) (off_x : ¬v x) (off_b : ¬w b)
    (force : ∀ a, old a → contains a d → (a b ∨ a x) → a j)
    (witness : ∃ a, old a ∧ contains a d ∧ a q ∧ a h ∧ ¬a j)
    (used : Clause A B → Prop) (r s t p : Clause A B)
    (branch_b : ∀ c, used c → Pays old rs (through d j u q none) c → c = r)
    (direct_b : ∀ c, used c → Pays old rs (through d j v j (some b)) c → c = r ∨ c = s)
    (exit_b : ∀ c, used c → Pays old rs (outlet v j) c → c = t)
    (branch_x : ∀ c, used c → Pays old rs (through d j w h none) c → c = p ∨ c = s)
    (direct_x : ∀ c, used c → Pays old rs (through d j z j (some x)) c → c = p ∨ c = t) :
    ∃ f ∈ ranges d j b x q h u v w z, ∃ c, Pays old rs f c ∧ ¬used c := by
  have sb : Strong.forces rs old hidden d j j (.inl b) := by
    intro m _ ok bg _ _ a
    exact ⟨force _ ok bg (.inl a),force _ ok bg (.inl a)⟩
  have sx : Strong.forces rs old hidden d j j (.inl x) := by
    intro m _ ok bg _ _ a
    exact ⟨force _ ok bg (.inr a),force _ ok bg (.inr a)⟩
  obtain ⟨l,ok,base,yesQ,yesH,miss⟩ := witness
  obtain ⟨_,f,leg,models⟩ := (e.iff _).mp ok
  have nq : ¬Strong.forces rs old hidden d j j (.inl q) :=
    fun a => miss (a l f ok base leg models yesQ).1
  have nh : ¬Strong.forces rs old hidden d j j (.inl h) :=
    fun a => miss (a l f ok base leg models yesH).1
  apply Classical.byContradiction
  intro no
  have charged {s : Range A} {c : Clause A B} (pay : Pays old rs s c)
      (item : s ∈ ranges d j b x q h u v w z) : used c :=
    Classical.byContradiction fun fresh => no ⟨s,item,c,pay,fresh⟩
  obtain ⟨r',payR,k,outR,nk⟩ := weak_head e uq remove_b sb nq
  have er := branch_b _ (charged payR (by simp [ranges])) payR
  obtain ⟨s',payS,neR⟩ := other_read e vj rest_b has_b sb outR nk
  have es := (direct_b _ (charged payS (by simp [ranges])) payS).resolve_left
    (fun eq => neR (eq.trans er.symm))
  obtain ⟨t',payT⟩ := last_step e vj
  have et := exit_b _ (charged payT (by simp [ranges])) payT
  obtain ⟨p',payP,i,outP,ni⟩ := weak_head e wh remove_x sx nh
  have ep := (branch_x _ (charged payP (by simp [ranges])) payP).resolve_right (by
    intro eq
    have read := reads payS
    rw [es,←eq] at read
    exact off_b (payP.inputs _ read))
  obtain ⟨c,payC,neP⟩ := other_read e zj rest_x has_x sx outP ni
  have ec := (direct_x _ (charged payC (by simp [ranges])) payC).resolve_left
    (fun eq => neP (eq.trans ep.symm))
  have read := reads payC
  rw [ec,←et] at read
  exact off_x (payT.inputs _ read)

end MedicalHarness.Unified.LayerCosts.TwoInputs
