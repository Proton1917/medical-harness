import MedicalHarness.Unified.Classification
import MedicalHarness.Unified.WarmCourse
import MedicalHarness.Unified.Defence
import MedicalHarness.Unified.Epidemic
import MedicalHarness.Unified.TongueScope
import MedicalHarness.Studies.SH15
/-! 一次外感温疫内，把分类、病位、分层、疫论和下法接回同一条病程。
    序号为先后，日差另取。明否与未记分开，跨文对应只在给定范围内使用。 -/
namespace MedicalHarness.Unified.WarmSynthesis

open MedicalHarness.Global MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Studies MedicalHarness.Studies.WBCore WarmCourse

/-! 先解带有明否和未治记录的任意长病程。中焦不能等到下焦已经出现才选，
    它本身可以给日后下焦事件提供严格前驱。 -/
structure Slots where
  upper : Times := fun _ => False
  middle : Times := fun _ => False
  lower : Times := fun _ => False
  wei : Times := fun _ => False
  qi : Times := fun _ => False
  ying : Times := fun _ => False
  blood : Times := fun _ => False

structure Meets (s : Slots) (w : Positions) (y : Layers) : Prop where
  upper : Included s.upper w.upper
  middle : Included s.middle w.middle
  lower : Included s.lower w.lower
  wei : Included s.wei y.wei
  qi : Included s.qi y.qi
  ying : Included s.ying y.ying
  blood : Included s.blood y.blood

structure Avoids (s : Slots) (w : Positions) (y : Layers) : Prop where
  upper : Disjoint w.upper s.upper
  middle : Disjoint w.middle s.middle
  lower : Disjoint w.lower s.lower
  wei : Disjoint y.wei s.wei
  qi : Disjoint y.qi s.qi
  ying : Disjoint y.ying s.ying
  blood : Disjoint y.blood s.blood

section Maximal
variable (c : Conditions) (n : Slots)

/-- 下部有两条可选来路，至少留一条。这里还未检查前驱。 -/
def roomBelow (t : Nat) := ¬n.lower t ∧ (¬n.qi t ∨ ¬n.blood t)

def canMiddle (t : Nat) :=
  0 < t ∧ ¬n.middle t ∧ ¬n.qi t ∧ (c.middleUntreated t → Later (roomBelow n) t)

def roomAbove (t : Nat) := ¬n.upper t ∧ (c.upperUntreated t → Later (canMiddle c n) t)

def ceiling : Process where
  lung t := roomAbove c n t ∧ (t = 0 ∨ ¬n.qi t)
  stomach := canMiddle c n
  sac t := roomAbove c n t ∧ 0 < t ∧ ¬n.ying t
  damp t := Earlier (canMiddle c n) t ∧ ¬n.lower t ∧ ¬n.qi t
  stasis t := Earlier (canMiddle c n) t ∧ ¬n.lower t ∧ ¬n.blood t
  conditions := c

structure Capacity : Prop where
  start : roomAbove c n 0
  initial : ¬n.wei 0
  urgent : ∀ t, c.urgent t → (places (ceiling c n)).upper t ∧ canMiddle c n t
  reverse : ∀ t, c.reverse t → Later (ceiling c n).sac t

theorem ceiling_ok (k : Capacity c n) :
    Common (ceiling c n) ∧ Avoids n (places (ceiling c n)) (layers (ceiling c n)) := by
  refine ⟨⟨⟨k.start,.inl rfl⟩,fun _ m => m.1,fun _ s => s.2.1,
    fun _ e => e.elim And.left And.left,⟨?_,?_,k.urgent,k.reverse⟩⟩,
    ⟨fun _ u => u.elim (fun f => f.1.1) (fun s => s.1.1),fun _ m => m.2.1,
      fun _ l => l.elim (fun d => d.2.1) (fun b => b.2.1),?_,?_,
      fun _ s => s.2.2,fun _ b => b.2.2⟩⟩
  · exact fun _ u => u.elim (fun f => f.1.2) (fun s => s.1.2)
  · intro t h a
    obtain ⟨v,lt,f,d|b⟩ := h.2.2.2 a
    · exact ⟨v,lt,.inl ⟨⟨t,lt,h⟩,f,d⟩⟩
    · exact ⟨v,lt,.inr ⟨⟨t,lt,h⟩,f,b⟩⟩
  · rintro t ⟨rfl,_⟩
    exact k.initial
  · rintro t (⟨a,f⟩|m|d)
    · exact f.2.resolve_left (Nat.ne_of_gt a)
    · exact m.2.2.1
    · exact d.2.2

structure Contained (p b : Process) : Prop where
  lung : Included p.lung b.lung
  stomach : Included p.stomach b.stomach
  sac : Included p.sac b.sac
  damp : Included p.damp b.damp
  stasis : Included p.stasis b.stasis

theorem Contained.transfer {p b : Process} (h : Contained p b) {s : Slots}
    (k : Meets s (places p) (layers p)) : Meets s (places b) (layers b) :=
  ⟨fun t a => (k.upper t a).imp (h.lung t) (h.sac t),fun t a => h.stomach t (k.middle t a),
    fun t a => (k.lower t a).imp (h.damp t) (h.stasis t),
    fun t a => ⟨(k.wei t a).1,h.lung t (k.wei t a).2⟩,
    fun t a => (k.qi t a).imp (fun u => ⟨u.1,h.lung t u.2⟩)
      (Or.imp (h.stomach t) (h.damp t)),fun t a => h.sac t (k.ying t a),
    fun t a => h.stasis t (k.blood t a)⟩

theorem greatest {p : Process} (h : Common p) (eq : p.conditions = c)
    (a : Avoids n (places p) (layers p)) :
    Capacity c n ∧ Contained p (ceiling c n) := by
  subst c
  have m : Included p.stomach (canMiddle p.conditions n) := by
    intro t g
    refine ⟨h.entry t g,a.middle t g,a.qi t (.inr (.inl g)),fun u => ?_⟩
    obtain ⟨v,lt,l⟩ := h.moves.middle t g u
    exact ⟨v,lt,a.lower v l,l.imp (fun d => a.qi _ (.inr (.inr d))) (a.blood _)⟩
  have u : Included (places p).upper (roomAbove p.conditions n) := by
    intro t b
    refine ⟨a.upper t b,fun k => ?_⟩
    obtain ⟨v,lt,g⟩ := h.moves.upper t b k
    exact ⟨v,lt,m v g⟩
  have prior (t : Nat) (l : (places p).lower t) : Earlier (canMiddle p.conditions n) t := by
    obtain ⟨v,lt,g⟩ := h.via t l
    exact ⟨v,lt,m v g⟩
  have bound : Contained p (ceiling p.conditions n) :=
    ⟨fun t f => ⟨u t (.inl f),(Nat.eq_zero_or_pos t).imp id
        (fun z => a.qi t (.inl ⟨z,f⟩))⟩,m,
      fun t s => ⟨u t (.inr s),h.inward t s,a.ying t s⟩,
      fun t d => ⟨prior t (.inl d),a.lower t (.inl d),a.qi t (.inr (.inr d))⟩,
      fun t b => ⟨prior t (.inr b),a.lower t (.inr b),a.blood t b⟩⟩
  refine ⟨⟨u 0 (.inl h.onset),a.wei 0 ⟨rfl,h.onset⟩,?_,?_⟩,bound⟩
  · intro t k
    have z := h.moves.urgent t k
    exact ⟨z.1.imp (bound.lung t) (bound.sac t),m t z.2⟩
  · intro t k
    obtain ⟨v,lt,s⟩ := h.moves.reverse t k
    exact ⟨v,lt,bound.sac v s⟩

theorem window_iff (s : Slots) :
    (∃ p, Common p ∧ p.conditions = c ∧ Avoids n (places p) (layers p) ∧
      Meets s (places p) (layers p)) ↔
    Capacity c n ∧ Meets s (places (ceiling c n)) (layers (ceiling c n)) := by
  constructor
  · rintro ⟨p,h,e,a,b⟩
    obtain ⟨k,j⟩ := greatest c n h e a
    exact ⟨k,j.transfer b⟩
  · rintro ⟨k,b⟩
    exact ⟨_,(ceiling_ok c n k).1,rfl,(ceiling_ok c n k).2,b⟩

end Maximal


/-! 一张病历。早、后、复诊都可有多次。taken i j 专指 i 诊后确曾施下且 j
    为其下后诊。未说明时不由许可或方名生成。复诊的深度、力候只在 deep 时读。 -/
structure Chart where
  episode : Episode
  day : Nat → Nat
  exam : Nat → Classification.Exam
  plague : Epidemic.File := fun _ => {}
  tongue : Nat → Defence.Exam := fun _ => {}
  align : Nat → Defence.Query → Prop := fun _ _ => False
  conditions : Conditions := {}
  present : Slots := {}
  absent : Slots := {}
  knownW : Times := fun _ => False
  first : Nat → Option Bool := fun _ => none
  floating : Times := fun _ => False
  inside : Times := fun _ => False
  taken : Nat → Nat → Prop := fun _ _ => False
  noSweat : Times := fun _ => False
  deep : Times := fun _ => False
  depth : Nat → TongueScope.Return := fun _ => ⟨false,false⟩
  symptomsBack : Times := fun _ => False
  fifteenth : Times := fun _ => False

/-- 解释参数须固定。first 中的复合脉候包括该行的附加证据。 -/
structure Reading where
  outbreak : Epidemic.Choice := {}
  defence : Defence.Reading := {}
  yellow : Prop := True
  settleYellow : Prop := False
  settleDeep : Prop := True
  banScope : Prop := False
  rapid : Prop := True
  literal : Bool := false
  namedReturn : Prop := False
  settleFifteen : Prop := False

abbrev Diagnoses := Nat → Classification.Answer
abbrev Measures := Nat → Region Bool

def event (x : Chart) (t : Nat) : Event := ⟨x.episode,t⟩

/-- 背景九候和范围只由同诊检查供给。覆写旧接口中两个重叠的字段。
    仅在全齐时才将脉候送入首条的三行试验。 -/
def source (x : Chart) (t : Nat) : Epidemic.Note :=
  { x.plague t with
    worseLate := (x.exam t).lateWorse
    wu := if Classification.wu (x.exam t) then TongueScope.first (x.first t) else [] }

theorem source_iff (x : Chart) (t : Nat) :
    Epidemic.yangming (source x t) = Classification.wu (x.exam t) := by
  simp only [Epidemic.yangming, source]
  cases Classification.wu (x.exam t) <;> rcases x.first t with _|(_|_) <;> decide

def current (x : Chart) (i j k : Nat) :=
  x.taken i j ∧ i < j ∧ j < k ∧ x.day i ≤ x.day j ∧
    (x.day j + 2 = x.day k ∨ x.day j + 3 = x.day k)

def returned (x : Chart) (f : Times) (k : Nat) :=
  ∃ i j, current x i j k ∧ x.inside i ∧ x.first i = some true ∧
    f j ∧ x.noSweat j ∧ x.deep k

theorem history_iff (x : Chart) (f : Times) (k : Nat) :
    returned x f k ↔ ∃ i j, x.taken i j ∧ i < j ∧ j < k ∧
    TongueScope.History (fun e => x.day e.occurrence) (event x i) (event x j) (event x k)
      (fun e => x.inside e.occurrence) (fun e => x.first e.occurrence = some true)
      (fun e => f e.occurrence) (fun e => x.noSweat e.occurrence)
      (fun e => x.deep e.occurrence) := by
  constructor
  · rintro ⟨i,j,⟨a,b,c,d,g⟩,u,v,w,l,z⟩
    exact ⟨i,j,a,b,c,d,rfl,fun e => Nat.ne_of_lt b (congrArg Event.occurrence e),
      ⟨u,v,w,l,g.imp (fun h => ⟨rfl,h⟩) (fun h => ⟨rfl,h⟩)⟩,z⟩
  · rintro ⟨i,j,a,b,c,d,_,_,⟨u,v,w,l,g⟩,z⟩
    exact ⟨i,j,⟨a,b,c,d,g.imp And.right And.right⟩,u,v,w,l,z⟩

def sixteenth (x : Chart) (a : Diagnoses) (k : Nat) :=
  a k .w ∧ x.deep k ∧ x.symptomsBack k ∧ ∃ i j, current x i j k

def firstRule (r : Reading) := TongueScope.three r.yellow r.settleYellow
  r.settleDeep r.banScope r.rapid

/-- 当且仅当下列直接依据成立时要求保留相应许可或禁令。
    不在此表的未定判断仍可由模型补全。 -/
structure Request where
  anyDown : Prop
  cheng : Prop
  noCheng : Prop
  noDown : Prop

def request (r : Reading) (x : Chart) (a : Diagnoses) (f : Times) (t : Nat) : Request where
  anyDown := (Classification.wu (x.exam t) ∧ (firstRule r).positive (x.first t)) ∨
    returned x f t
  cheng := (Classification.wu (x.exam t) ∧ r.settleDeep ∧ x.first t = some true) ∨
    (x.fifteenth t ∧ r.settleFifteen ∧ x.deep t ∧ (x.depth t).strong) ∨
    (returned x f t ∧ r.namedReturn)
  noCheng := sixteenth x a t ∧ TongueScope.ban r.literal (x.depth t)
  noDown := Classification.wu (x.exam t) ∧ (firstRule r).negative (x.first t)

def Request.Fits (s : Request) (m : Region Bool) :=
  TongueScope.Realizes s.anyDown s.cheng s.noCheng m ∧ (s.noDown → ∀ i, ¬ m i)

def Request.Clear (s : Request) :=
  ¬(s.cheng ∧ s.noCheng) ∧ ¬((s.anyDown ∨ s.cheng) ∧ s.noDown)

def Request.pick (s : Request) (i : Bool) := if i then s.cheng else s.anyDown

theorem request_iff (s : Request) :
    Possible s.Fits ↔ s.Clear := by
  constructor
  · rintro ⟨m,⟨u,y,n⟩,z⟩
    exact ⟨fun h => n h.2 (y h.1),fun h => h.1.elim
      (fun k => let ⟨i,v⟩ := u k; z h.2 i v) (fun k => z h.2 true (y k))⟩
  · rintro ⟨a,b⟩
    refine ⟨s.pick,⟨fun h => ⟨false,h⟩,id,fun n y => a ⟨y,n⟩⟩,?_⟩
    rintro k (_|_) h
    · exact b ⟨.inl h,k⟩
    · exact b ⟨.inr h,k⟩

/-- 单独回到第16条的原问题。即使已有阳明温病的归属，也不能倒推首条诸候。 -/
theorem return_projection {r : Reading} {x : Chart} {a : Diagnoses} {f : Times} {t : Nat}
    (old : ¬Classification.wu (x.exam t)) (now : sixteenth x a t) (m : Region Bool) :
    (request r x a f t).Fits m ↔
    TongueScope.Fits r.literal (x.fifteenth t ∧ r.settleFifteen) (returned x f t)
      r.namedReturn (x.depth t) m := by
  simp only [Request.Fits,request,TongueScope.Fits,old,now,now.2.1]
  simp [and_assoc]

def view (y : Layers) (t : Nat) : Defence.Query → Prop
  | .wei => y.wei t
  | .qi => y.qi t
  | .ying => y.ying t
  | .blood => y.blood t

def signs (r : Reading) (x : Chart) (t : Nat) := Defence.support r.defence (x.tongue t)

def ask (r : Reading) (x : Chart) (t : Nat) (q : Defence.Query) :=
  x.align t q ∧ (signs r x t).positive q

def skip (r : Reading) (x : Chart) : Slots :=
  { x.absent with
    middle := fun t => x.absent.middle t ∨
      (r.outbreak.stomachBridge ∧ Epidemic.notYet (source x t))
    blood := fun t => x.absent.blood t ∨ (x.align t .blood ∧ (signs r x t).negative .blood) }

def want (r : Reading) (x : Chart) (a : Diagnoses) (f : Times) : Slots :=
  { x.present with
    middle := fun t => x.present.middle t ∨ a t .w ∨
      (r.outbreak.stomachBridge ∧ ((source x t).drySand ∨ returned x f t))
    wei := fun t => x.present.wei t ∨ ask r x t .wei
    qi := fun t => x.present.qi t ∨ ask r x t .qi
    ying := fun t => x.present.ying t ∨ ask r x t .ying ∨
      (r.outbreak.yingBridge ∧ Epidemic.confined r.outbreak (source x t))
    blood := fun t => x.present.blood t ∨ ask r x t .blood }

def floatBase (x : Chart) (t : Nat) :=
  x.floating t ∨ (source x t).taiyang ∨ x.first t = some false

def deepAt (x : Chart) (t : Nat) := x.deep t ∨ x.first t = some true

/-- 同位时才把不浮不沉、已沉及所比较的浮脉并入同一个判断。 -/
def floatCap (r : Reading) (x : Chart) (t : Nat) :=
  ¬(r.outbreak.samePulse ∧ ((source x t).rapidMiddlePulse ∨ deepAt x t))

def low (x : Chart) (t : Nat) : Classification.Answer :=
  fun q => (Classification.support (x.exam t)).positive q ∨ (q = .w ∧ x.knownW t)

structure Local (r : Reading) (x : Chart) (a : Diagnoses) (f : Times) : Prop where
  clock : ∀ i j, i < j → x.day i ≤ x.day j
  ordered : ∀ i j, x.taken i j → i < j
  onset : (x.exam 0).warm
  time : ¬(source x 0).dayTwoThree
  exam : ∀ t, Classification.Allowed (x.exam t)
  support : ∀ t, (Classification.support (x.exam t)).Fits (a t)
  named : ∀ t, x.knownW t → a t .w
  aversion : ∀ t, (source x t).taiyang → (x.exam t).averseCold
  recorded : Included (floatBase x) f
  pulse : Included f (floatCap r x)
  tongue : ∀ t, Defence.clash r.defence (x.tongue t) = false
  site : ∀ t, Epidemic.notYet (source x t) → ¬((source x t).drySand ∨ returned x f t)
  law : ∀ t, (request r x a f t).Clear

structure Test (r : Reading) (x : Chart) (a : Diagnoses) (f : Times)
    (w : Positions) (y : Layers) : Prop where
  localOk : Local r x a f
  fixed : w.conditions = x.conditions
  within : Avoids (skip r x) w y
  reported : Meets (want r x a f) w y

structure World where
  course : Epidemic.Course
  label : Diagnoses
  stage : Nat → Region Defence.Query
  permit : Measures

noncomputable def visit (x : Chart) (b : World) (t : Nat) : Classification.Visit := by
  classical
  exact ⟨event x t,x.exam t,b.label t,decide ((places b.course.base).upper t),
    decide ((places b.course.base).middle t),decide ((places b.course.base).lower t)⟩

theorem visit_iff (x : Chart) (b : World) (t : Nat) :
    Classification.Valid (visit x b t) ↔
      Classification.Allowed (x.exam t) ∧ (Classification.support (x.exam t)).Fits (b.label t) ∧
      (b.label t .w → b.course.base.stomach t) := by
  simp [Classification.Valid,visit,places]

/-- 原问题中的五组判断。同次同义的恶寒、脉浮、分层和胃位须共用答复。
    「復瘀到胃」按原书的胃位给证；是否进入吴瑭所问的中焦另取前提。 -/
structure Joint (r : Reading) (x : Chart) (b : World) : Prop where
  epidemic : Epidemic.Valid r.outbreak (source x) b.course
  clock : ∀ i j, i < j → x.day i ≤ x.day j
  ordered : ∀ i j, x.taken i j → i < j
  onset : (x.exam 0).warm
  fixed : b.course.base.conditions = x.conditions
  present : Meets x.present (places b.course.base) (layers b.course.base)
  absent : Avoids x.absent (places b.course.base) (layers b.course.base)
  classifies : ∀ t, Classification.Valid (visit x b t)
  known : ∀ t, x.knownW t → b.label t .w
  chills : ∀ t, b.course.aversion t ↔ (x.exam t).averseCold
  floats : ∀ t, x.floating t ∨ x.first t = some false → b.course.floatingPulse t
  deep : ∀ t, r.outbreak.samePulse → deepAt x t → ¬b.course.floatingPulse t
  defence : ∀ t, (signs r x t).Fits (b.stage t)
  read : ∀ t q, x.align t q → (b.stage t q ↔ view (layers b.course.base) t q)
  gastric : ∀ t, returned x b.course.floatingPulse t → b.course.gastric t
  down : ∀ t, (request r x b.label b.course.floatingPulse t).Fits (b.permit t)


section Elimination
variable {r : Reading} {x : Chart} {b : World} {a : Diagnoses} {f : Times}
  {p : Process} {w : Positions} {y : Layers}

theorem project (h : Joint r x b) :
    Test r x b.label b.course.floatingPulse (places b.course.base) (layers b.course.base) := by
  have z := h.epidemic
  have g := Epidemic.project z
  have c := fun t => (visit_iff _ _ _).mp (h.classifies t)
  have d : ∀ t q, ask r x t q → view (layers b.course.base) t q :=
    fun t q k => (h.read t q k.1).mp ((h.defence t).1 q k.2)
  have l := h.absent
  have u := h.present
  refine ⟨⟨h.clock,h.ordered,h.onset,z.time,fun t => (c t).1,fun t => (c t).2.1,h.known,
    fun t k => (h.chills _).mp (z.taiyang _ k).2.2,?_,?_,?_,?_,
    fun t => (request_iff _).mp ⟨_,h.down t⟩⟩,h.fixed,
    ⟨l.upper,?_,l.lower,l.wei,l.qi,l.ying,?_⟩,
    ⟨u.upper,?_,u.lower,fun t k => k.elim (u.wei t) (d t .wei),
      fun t k => k.elim (u.qi t) (d t .qi),?_,fun t k => k.elim (u.blood t) (d t .blood)⟩⟩
  · rintro t (v|k|v)
    · exact h.floats t (.inl v)
    · exact (z.taiyang t k).1
    · exact h.floats t (.inr v)
  · rintro t v ⟨s,d|d⟩
    · exact z.pulse t s d v
    · exact h.deep t s d v
  · exact fun t => (Defence.compatible _ _).mp
      ((evidence_possible _).mp ⟨_,h.defence t⟩)
  · exact fun t q k => (z.incubation t q).2 (k.elim (z.sand t) (h.gastric t))
  · exact fun t m k => k.elim (l.middle t m) (fun a => g.before _ a.1 a.2 m)
  · exact fun t v k => k.elim (l.blood t v) (fun a =>
      (h.defence t).2 .blood a.2 ((h.read t .blood a.1).mpr v))
  · rintro t (v|k|⟨s,b⟩)
    · exact u.middle t v
    · exact (c t).2.2 k
    · exact (z.gastricBridge t s).mp (b.elim (z.sand t) (h.gastric t))
  · exact fun t k => k.elim (u.ying t) (fun v =>
      v.elim (d t .ying) (fun a => g.inward _ a.1 a.2))

/-- 从两套病程和分类、浮脉补全重建其余量。未对齐的分层保留本家下界。 -/
def rebuild (r : Reading) (x : Chart) (a : Diagnoses) (f : Times) (p : Process) : World where
  course := { Epidemic.lift r.outbreak (source x) p with
    gastric := fun t => (source x t).drySand ∨ returned x f t ∨
      (r.outbreak.stomachBridge ∧ p.stomach t)
    floatingPulse := f
    aversion := fun t => (x.exam t).averseCold }
  label := a
  stage t q := (signs r x t).positive q ∨ (x.align t q ∧ view (layers p) t q)
  permit t := (request r x a f t).pick

theorem rebuild_ok (base : Common p) (h : Test r x a f (places p) (layers p)) :
    Joint r x (rebuild r x a f p) := by
  have l := h.localOk
  have u := h.reported
  have d := h.within
  have tday : ∀ t, (source x t).taiyang → f t :=
    fun t y => l.recorded _ (.inr (.inl y))
  have bg : ∀ t, a t .w → p.stomach t := fun t k => u.middle t (.inr (.inl k))
  have site : ∀ t, r.outbreak.stomachBridge →
      ((source x t).drySand ∨ returned x f t) → p.stomach t :=
    fun t e k => u.middle t (.inr (.inr ⟨e,k⟩))
  refine ⟨⟨base,.inl rfl,l.time,?_,fun _ e => ⟨e,id,id⟩,?_,
      fun t k => ⟨tday t k,k,l.aversion _ k⟩,fun _ k => .inl k,fun _ k => .inl k,
      ?_,?_,?_⟩,l.clock,l.ordered,l.onset,h.fixed,
    ⟨u.upper,fun t k => u.middle t (.inl k),u.lower,fun t k => u.wei t (.inl k),
      fun t k => u.qi t (.inl k),fun t k => u.ying t (.inl k),fun t k => u.blood t (.inl k)⟩,
    ⟨d.upper,fun t m k => d.middle t m (.inl k),d.lower,d.wei,d.qi,d.ying,
      fun t b k => d.blood t b (.inl k)⟩,
    fun t => (visit_iff _ _ _).mpr ⟨l.exam t,l.support t,bg t⟩,l.named,fun _ => Iff.rfl,
    fun t k => l.recorded _ (k.imp id Or.inr),fun t e v z => l.pulse t z ⟨e,.inr v⟩,
    ?_,?_,fun _ k => .inr (.inl k),?_⟩
  · intro t k
    refine ⟨.inr k,fun z => ?_⟩
    exact z.elim (fun s => l.site t k (.inl s))
      (fun m => m.elim (fun v => l.site t k (.inr v))
        (fun v => d.middle t v.2 (.inr ⟨v.1,k⟩)))
  · exact fun t e k v => l.pulse t v ⟨e,.inl k⟩
  · exact fun t e => ⟨fun v => v.elim (fun b => site t e (.inl b))
      (fun m => m.elim (fun k => site t e (.inr k)) And.right),
      fun k => .inr (.inr ⟨e,k⟩)⟩
  · exact fun t e => ⟨fun z => z.elim (fun v => u.ying _ (.inr (.inr ⟨e,v⟩))) And.right,
      fun v => .inr ⟨e,v⟩⟩
  · intro t k
    rw [source_iff] at k
    exact bg t ((l.support t).1 .w k)
  · intro t
    refine ⟨fun _ => Or.inl,?_⟩
    rintro q n (v|⟨s,z⟩)
    · exact (Defence.compatible _ _).mpr (l.tongue t) q n v
    · cases q with
      | blood => exact d.blood t z (.inr ⟨s,n⟩)
      | _ => exact n
  · intro t q k
    refine ⟨fun e => e.elim (fun v => ?_) And.right,fun v => .inr ⟨k,v⟩⟩
    cases q with
    | wei => exact u.wei t (.inr ⟨k,v⟩)
    | qi => exact u.qi t (.inr ⟨k,v⟩)
    | ying => exact u.ying t (.inr (.inl ⟨k,v⟩))
    | blood => exact u.blood t (.inr ⟨k,v⟩)
  · intro t
    have k := l.law t
    refine ⟨⟨fun e => ⟨false,e⟩,id,fun e v => k.1 ⟨v,e⟩⟩,?_⟩
    rintro n (_|_) e
    · exact k.2 ⟨.inl e,n⟩
    · exact k.2 ⟨.inr e,n⟩

/-- 四套完整读数的精确像。按同一解释逐时重建，包含未来见证。 -/
theorem joint_image_iff (r : Reading) (x : Chart) (a : Diagnoses) (f : Times)
    (w : Positions) (y : Layers) :
    (∃ b, Joint r x b ∧ b.label = a ∧ b.course.floatingPulse = f ∧
      places b.course.base = w ∧ layers b.course.base = y) ↔
    Located w ∧ Phased y ∧ Link w y ∧ Test r x a f w y := by
  constructor
  · rintro ⟨b,h,rfl,rfl,rfl,rfl⟩
    exact ⟨positions_sound h.epidemic.common,layers_sound h.epidemic.common,aligned _,project h⟩
  · rintro ⟨g,l,j,k⟩
    obtain ⟨p,h,rfl,rfl⟩ := (joint_image _ _).mpr ⟨g,l,j⟩
    exact ⟨_,rebuild_ok h k,rfl,rfl,rfl,rfl⟩

def top (r : Reading) (x : Chart) := ceiling x.conditions (skip r x)

def Admits (r : Reading) (x : Chart) (a : Diagnoses) (f : Times) :=
  Local r x a f ∧ Capacity x.conditions (skip r x) ∧
    Meets (want r x a f) (places (top r x)) (layers (top r x))

theorem maximal_model (h : Admits r x a f) : Joint r x (rebuild r x a f (top r x)) :=
  let k := ceiling_ok _ _ h.2.1
  rebuild_ok k.1 ⟨h.1,rfl,k.2,h.2.2⟩

theorem image_iff (r : Reading) (x : Chart) (a : Diagnoses) (f : Times) :
    (∃ b, Joint r x b ∧ b.label = a ∧ b.course.floatingPulse = f) ↔ Admits r x a f := by
  constructor
  · rintro ⟨b,h,rfl,rfl⟩
    have k := project h
    obtain ⟨g,j⟩ := greatest _ _ h.epidemic.common h.fixed k.within
    exact ⟨k.localOk,g,j.transfer k.reported⟩
  · exact fun h => ⟨_,maximal_model h,rfl,rfl⟩

end Elimination


/-! 在分类补全和浮脉补全上都只使用正向前件，故较大的一对能接入时，
    任意仍保留局部给证的较小一对都能接入。反过来，分别能接入不保证成对接入。 -/
def ClassOK (x : Chart) (a : Diagnoses) :=
  (∀ t, (Classification.support (x.exam t)).Fits (a t)) ∧
  (∀ t, x.knownW t → a t .w) ∧ ∀ t, a t .w → 0 < t

def PulseOK (r : Reading) (x : Chart) (f : Times) :=
  Included (floatBase x) f ∧ Included f (floatCap r x)

def high (x : Chart) (t : Nat) : Classification.Answer :=
  fun q => ¬(Classification.support (x.exam t)).negative q ∧ (q = .w → 0 < t)

section Extremes
variable {r : Reading} {x : Chart} {a a' : Diagnoses} {f f' : Times}
  {b : World} {w : Positions} {y : Layers}

theorem local_bounds (h : Joint r x b) : ClassOK x b.label ∧
    PulseOK r x b.course.floatingPulse := by
  have l := (project h).localOk
  exact ⟨⟨l.support,l.named,fun t k => h.epidemic.common.entry _
      (((visit_iff _ _ _).mp (h.classifies t)).2.2 k)⟩,l.recorded,l.pulse⟩

theorem class_bounds (h : ClassOK x a) :
    ClassOK x (low x) ∧ ClassOK x (high x) ∧
      (∀ t, Included (low x t) (a t)) ∧ ∀ t, Included (a t) (high x t) := by
  have bot : ∀ t, Included (low x t) (a t) := by
    rintro t q (k|⟨rfl,g⟩)
    · exact (h.1 t).1 _ k
    · exact h.2.1 t g
  have cap : ∀ t, Included (a t) (high x t) :=
    fun t q g => ⟨fun n => (h.1 t).2 q n g,fun e => h.2.2 _ (e ▸ g)⟩
  exact ⟨⟨fun t => ⟨fun _ => Or.inl,fun q n z => (h.1 t).2 q n (bot t q z)⟩,
      fun _ k => .inr ⟨rfl,k⟩,fun t k => h.2.2 _ (bot t _ k)⟩,
    ⟨fun t => ⟨fun q k => cap t q ((h.1 t).1 q k),fun _ n z => z.1 n⟩,
      fun t k => cap t _ (h.2.1 t k),fun _ k => k.2 rfl⟩,bot,cap⟩

theorem return_mono (k : Included f' f) : Included (returned x f') (returned x f) := by
  rintro t ⟨i,j,c,u,v,p,n,z⟩
  exact ⟨i,j,c,u,v,k j p,n,z⟩

theorem weaken_request (sub : ∀ t, a' t .w → a t .w) (less : Included f' f)
    {t : Nat} {m : Region Bool} (h : (request r x a f t).Fits m) :
    (request r x a' f' t).Fits m :=
  ⟨⟨fun u => h.1.1 (u.imp id (return_mono less t)),
    fun u => h.1.2.1 (u.imp id (Or.imp id (fun v => ⟨return_mono less t v.1,v.2⟩))),
    fun u => h.1.2.2 ⟨⟨sub t u.1.1,u.1.2⟩,u.2⟩⟩,h.2⟩

theorem reduce_test (h : Test r x a f w y)
    (ok : ClassOK x a') (keep : Included (floatBase x) f')
    (sub : ∀ t, a' t .w → a t .w) (less : Included f' f) : Test r x a' f' w y := by
  have z := h.localOk
  have u := h.reported
  refine ⟨⟨z.clock,z.ordered,z.onset,z.time,z.exam,ok.1,ok.2.1,z.aversion,keep,
    included_trans less z.pulse,z.tongue,
    fun t n k => z.site _ n (k.imp id (return_mono less t)),?_⟩,h.fixed,h.within,
    ⟨u.upper,?_,u.lower,u.wei,u.qi,u.ying,u.blood⟩⟩
  · intro t
    obtain ⟨m,k⟩ := (request_iff _).mpr (z.law t)
    exact (request_iff _).mp ⟨m,weaken_request sub less k⟩
  · exact fun t k => u.middle t (k.imp id (Or.imp (sub t)
      (fun v => ⟨v.1,v.2.imp id (return_mono less t)⟩)))

theorem reduce_admits (h : Admits r x a f) (ok : ClassOK x a')
    (keep : Included (floatBase x) f') (sub : ∀ t, a' t .w → a t .w)
    (less : Included f' f) : Admits r x a' f' := by
  have u := reduce_test (project (maximal_model h)) ok keep sub less
  exact ⟨u.localOk,h.2.1,u.reported⟩

theorem minimal_test (h : Joint r x b) :
    Test r x (low x) (floatBase x) (places b.course.base) (layers b.course.base) := by
  have l := local_bounds h
  have k := class_bounds l.1
  exact reduce_test (project h) k.1 (fun _ => id) (fun t => k.2.2.1 t .w) l.2.1

/-- 判别式右侧没有联合模型、病位史、分层史、处置或诊断补全的存在量词。 -/
theorem possible_iff (r : Reading) (x : Chart) :
    Possible (Joint r x) ↔ Admits r x (low x) (floatBase x) := by
  constructor
  · rintro ⟨b,h⟩
    have t := minimal_test h
    obtain ⟨c,k⟩ := greatest _ _ h.epidemic.common h.fixed t.within
    exact ⟨t.localOk,c,k.transfer t.reported⟩
  · exact fun k => ⟨_,maximal_model k⟩

theorem process_iff (r : Reading) (x : Chart) (p : Process) :
    (∃ b, Joint r x b ∧ b.course.base = p) ↔
    Common p ∧ Test r x (low x) (floatBase x) (places p) (layers p) := by
  constructor
  · rintro ⟨b,h,rfl⟩
    exact ⟨h.epidemic.common,minimal_test h⟩
  · exact fun k => ⟨_,rebuild_ok k.1 k.2,rfl⟩

theorem two_histories_iff (r : Reading) (x : Chart) (w : Positions) (y : Layers) :
    (∃ b, Joint r x b ∧ places b.course.base = w ∧ layers b.course.base = y) ↔
    Located w ∧ Phased y ∧ Link w y ∧ Test r x (low x) (floatBase x) w y := by
  constructor
  · rintro ⟨b,h,rfl,rfl⟩
    exact ⟨positions_sound h.epidemic.common,layers_sound h.epidemic.common,aligned _,minimal_test h⟩
  · intro k
    obtain ⟨b,h,_,_,u,v⟩ := (joint_image_iff _ _ _ _ _ _).mpr k
    exact ⟨b,h,u,v⟩

/-- 局部问题的实际答案也可保留。复核既有疫论模型时不得换掉其浮脉、胃位或恶寒。 -/
theorem epidemic_iff (r : Reading) (x : Chart) (p : Epidemic.Course) :
    (∃ b, Joint r x b ∧ b.course = p) ↔
    Epidemic.Valid r.outbreak (source x) p ∧
    Test r x (low x) p.floatingPulse (places p.base) (layers p.base) ∧
    (∀ t, p.aversion t ↔ (x.exam t).averseCold) ∧ Included (returned x p.floatingPulse) p.gastric := by
  constructor
  · rintro ⟨b,h,rfl⟩
    have l := local_bounds h
    have k := class_bounds l.1
    exact ⟨h.epidemic,reduce_test (project h) k.1 l.2.1 (fun t => k.2.2.1 t .w)
      (fun _ => id),h.chills,h.gastric⟩
  · rintro ⟨e,k,u,v⟩
    have h := rebuild_ok e.common k
    exact ⟨{rebuild r x (low x) p.floatingPulse p.base with course := p},
      ⟨e,h.clock,h.ordered,h.onset,h.fixed,h.present,h.absent,h.classifies,h.known,u,h.floats,h.deep,
        h.defence,h.read,v,h.down⟩,rfl⟩

theorem permit_iff (r : Reading) (x : Chart) (m : Measures) :
    (∃ b, Joint r x b ∧ b.permit = m) ↔
    Admits r x (low x) (floatBase x) ∧
      ∀ t, (request r x (low x) (floatBase x) t).Fits (m t) := by
  constructor
  · rintro ⟨b,h,rfl⟩
    have l := local_bounds h
    exact ⟨(possible_iff _ _).mp ⟨b,h⟩,
      fun t => weaken_request (fun u => (class_bounds l.1).2.2.1 u .w) l.2.1 (h.down t)⟩
  · rintro ⟨k,u⟩
    have h := maximal_model k
    exact ⟨{rebuild r x (low x) (floatBase x) (top r x) with permit := m},
      { h with down := u },rfl⟩

theorem class_image (r : Reading) (x : Chart) (a : Diagnoses) :
    (∃ b, Joint r x b ∧ b.label = a) ↔ Admits r x a (floatBase x) := by
  constructor
  · rintro ⟨b,h,rfl⟩
    have l := local_bounds h
    exact reduce_admits ((image_iff _ _ _ _).mp ⟨b,h,rfl,rfl⟩) l.1 (fun _ => id)
      (fun _ => id) l.2.1
  · exact fun h => ⟨_,maximal_model h,rfl⟩

theorem pulse_image (r : Reading) (x : Chart) (f : Times) :
    (∃ b, Joint r x b ∧ b.course.floatingPulse = f) ↔ Admits r x (low x) f := by
  constructor
  · rintro ⟨b,h,rfl⟩
    have l := local_bounds h
    have k := class_bounds l.1
    exact reduce_admits ((image_iff _ _ _ _).mp ⟨b,h,rfl,rfl⟩) k.1 l.2.1
      (fun t => k.2.2.1 t .w) (fun _ => id)
  · exact fun h => ⟨_,maximal_model h,rfl⟩

/-- 相对于同一发作内的局部分类和脉候模型，三种完整恢复恰好由三种端点刻画。 -/
theorem full_iff (live : Possible (Joint r x)) :
    ((∀ d, ClassOK x d → ∃ z, Joint r x z ∧ z.label = d) ↔
      Admits r x (high x) (floatBase x)) ∧
    ((∀ v, PulseOK r x v → ∃ z, Joint r x z ∧ z.course.floatingPulse = v) ↔
      Admits r x (low x) (floatCap r x)) ∧
    ((∀ d v, ClassOK x d → PulseOK r x v → ∃ z, Joint r x z ∧
      z.label = d ∧ z.course.floatingPulse = v) ↔
      Admits r x (high x) (floatCap r x)) := by
  obtain ⟨b,h⟩ := live
  have l := local_bounds h
  have u := (class_bounds l.1).2.1
  have k : PulseOK r x (floatCap r x) := ⟨included_trans l.2.1 l.2.2,fun _ => id⟩
  refine ⟨⟨fun all => (class_image _ _ _).mp (all _ u),?_⟩,
    ⟨fun all => (pulse_image _ _ _).mp (all _ k),?_⟩,
    ⟨fun all => (image_iff _ _ _ _).mp (all _ _ u k),?_⟩⟩
  · intro a d ok
    exact (class_image _ _ _).mpr (reduce_admits a ok (fun _ => id)
      (fun t => (class_bounds ok).2.2.2 t .w) (fun _ => id))
  · intro a v ok
    exact (pulse_image _ _ _).mpr (reduce_admits a (class_bounds l.1).1 ok.1
      (fun _ => id) ok.2)
  · intro a d v g j
    exact (image_iff _ _ _ _).mpr (reduce_admits a g j.1
      (fun t => (class_bounds g).2.2.2 t .w) j.2)

end Extremes


/-! 分层完整恢复有另一种判别。按时点和问项把肯否限制放回病程区间，
    允许各次诊察只在部分问项上同指。 -/
abbrev Judgments := Nat → Region Defence.Query

def localStages (r : Reading) (x : Chart) (d : Judgments) :=
  ∀ t, (signs r x t).Fits (d t)

def lined (x : Chart) (d : Judgments) (p : Process) :=
  ∀ t q, x.align t q → (d t q ↔ view (layers p) t q)

def restrictBy (s : Slots) (x : Chart) (d : Judgments) : Slots :=
  { s with
    wei := fun t => s.wei t ∨ (x.align t .wei ∧ ¬d t .wei)
    qi := fun t => s.qi t ∨ (x.align t .qi ∧ ¬d t .qi)
    ying := fun t => s.ying t ∨ (x.align t .ying ∧ ¬d t .ying)
    blood := fun t => s.blood t ∨ (x.align t .blood ∧ ¬d t .blood) }

def StageImage (r : Reading) (x : Chart) (d : Judgments) :=
  let n := restrictBy (skip r x) x d
  let p := ceiling x.conditions n
  localStages r x d ∧ Local r x (low x) (floatBase x) ∧
    Capacity x.conditions n ∧
    Meets (want r x (low x) (floatBase x)) (places p) (layers p) ∧ lined x d p

section Stage
variable {r : Reading} {x : Chart} {d : Judgments} {p b : Process} {s : Slots}

theorem Contained.layer (h : Contained p b) (t : Nat) (q : Defence.Query) :
    view (layers p) t q → view (layers b) t q := by
  cases q with
  | wei => exact fun v => ⟨v.1,h.lung t v.2⟩
  | qi =>
    exact fun v => v.imp (fun f => ⟨f.1,h.lung t f.2⟩)
      (Or.imp (h.stomach t) (h.damp t))
  | ying => exact h.sac t
  | blood => exact h.stasis t

theorem restriction :
    Avoids (restrictBy s x d) (places p) (layers p) ↔
      Avoids s (places p) (layers p) ∧
      (∀ t q, x.align t q → view (layers p) t q → d t q) := by
  constructor
  · intro k
    refine ⟨⟨k.upper,k.middle,k.lower,fun t a v => k.wei t a (.inl v),
      fun t a v => k.qi t a (.inl v),fun t a v => k.ying t a (.inl v),
      fun t a v => k.blood t a (.inl v)⟩,?_⟩
    intro t q a v
    apply Classical.byContradiction
    intro n
    cases q with
    | wei => exact k.wei t v (.inr ⟨a,n⟩)
    | qi => exact k.qi t v (.inr ⟨a,n⟩)
    | ying => exact k.ying t v (.inr ⟨a,n⟩)
    | blood => exact k.blood t v (.inr ⟨a,n⟩)
  · rintro ⟨k,g⟩
    exact ⟨k.upper,k.middle,k.lower,
      fun t v w => w.elim (k.wei t v) (fun m => m.2 (g t .wei m.1 v)),
      fun t v w => w.elim (k.qi t v) (fun m => m.2 (g t .qi m.1 v)),
      fun t v w => w.elim (k.ying t v) (fun m => m.2 (g t .ying m.1 v)),
      fun t v w => w.elim (k.blood t v) (fun m => m.2 (g t .blood m.1 v))⟩

theorem stage_image (r : Reading) (x : Chart) (d : Judgments) :
    (∃ b, Joint r x b ∧ b.stage = d) ↔ StageImage r x d := by
  constructor
  · rintro ⟨b,h,rfl⟩
    have g := minimal_test h
    have k := restriction.mpr ⟨g.within,fun t q e => (h.read t q e).mpr⟩
    have u := greatest _ _ h.epidemic.common h.fixed k
    have z := (restriction.mp (ceiling_ok _ _ u.1).2).2
    exact ⟨h.defence,g.localOk,u.1,u.2.transfer g.reported,
      fun t q e => ⟨fun v => u.2.layer t q ((h.read t q e).mp v),z t q e⟩⟩
  · rintro ⟨l,a,k,m,v⟩
    have g := ceiling_ok _ _ k
    have h := rebuild_ok g.1 ⟨a,rfl,(restriction.mp g.2).1,m⟩
    exact ⟨{rebuild r x (low x) (floatBase x)
      (ceiling x.conditions (restrictBy (skip r x) x d)) with stage := d},
      {h with defence := l, read := v},rfl⟩

def floorStage (r : Reading) (x : Chart) (t : Nat) := (signs r x t).positive

def plusOne (r : Reading) (x : Chart) (u : Nat) (i : Defence.Query) : Judgments :=
  fun t q => floorStage r x t q ∨ (t = u ∧ q = i)

/-- 给出最低解和每个允许单项的见证即可恢复任意局部答案组，包括无限多时点。
    各见证的病位可以不同。把目标答案的明否固定后，取同一条最大病程。 -/
theorem all_stages_iff (live : Possible (Joint r x)) :
    (∀ d, localStages r x d → ∃ b, Joint r x b ∧ b.stage = d) ↔
      StageImage r x (floorStage r x) ∧
      ∀ t q, ¬(signs r x t).negative q → StageImage r x (plusOne r x t q) := by
  constructor
  · intro all
    obtain ⟨b,h⟩ := live
    have small : localStages r x (floorStage r x) :=
      fun t => ⟨fun _ => id,(Defence.compatible _ _).mpr ((project h).localOk.tongue t)⟩
    refine ⟨(stage_image _ _ _).mp (all _ small),?_⟩
    intro t q n
    apply (stage_image _ _ _).mp
    apply all
    intro v
    refine ⟨fun _ => Or.inl,?_⟩
    rintro i no (a|⟨rfl,rfl⟩)
    · exact (small v).2 i no a
    · exact n no
  · rintro ⟨base,each⟩ d k
    let n := restrictBy (skip r x) x d
    let p := ceiling x.conditions n
    have lift (j : Judgments) (w : StageImage r x j) (sub : ∀ t, Included (j t) (d t)) :
        Capacity x.conditions n ∧
        Meets (want r x (low x) (floatBase x)) (places p) (layers p) ∧
        ∀ t q, x.align t q → j t q → view (layers p) t q := by
      obtain ⟨b,h,rfl⟩ := (stage_image _ _ _).mpr w
      have g := minimal_test h
      have u : Avoids n (places b.course.base) (layers b.course.base) :=
        restriction.mpr ⟨g.within,fun t q e v => sub t _ ((h.read t q e).mpr v)⟩
      obtain ⟨c,v⟩ := greatest _ _ h.epidemic.common h.fixed u
      exact ⟨c,v.transfer g.reported,fun t q e z => v.layer t q ((h.read t q e).mp z)⟩
    obtain ⟨c,m,_⟩ := lift _ base (fun t => (k t).1)
    apply (stage_image _ _ _).mpr
    refine ⟨k,base.2.1,c,m,fun t q e =>
      ⟨?_,(restriction.mp (ceiling_ok _ _ c).2).2 t q e⟩⟩
    intro v
    have a : ∀ u, Included (plusOne r x t q u) (d u) := by
      rintro u i (g|⟨rfl,rfl⟩)
      · exact (k u).1 i g
      · exact v
    exact (lift _ (each t q (fun neg => (k t).2 q neg v)) a).2.2 t q e (.inr ⟨rfl,rfl⟩)

end Stage


/-! 六个有记录的时点。0 初受，1、2 可另给吴有性二三日支；2 给入营兼色；
    3 首条三系同诊，4 另记确已施下而无汗，5 再诊沉脉并下证复现。
    gap 是 4 与 5 的日差。以下全是明示的文献设例。 -/
def ordinary : Classification.Exam :=
  { Classification.joint with
    noStool := false
    interiorFull := false
    difficult := false
    redBoth := false
    thickVoice := false
    coarseBoth := false
    blocked := false
    scantUrine := false
    yellowCoat := false
    heatOnly := false
    hypothetical := false
    heartPulse := false
    redFace := false
    dryMouth := false
    laughs := false
    movementAbove := false
    pressureAbove := false
    vexed := false
    heartPain := false
    palmAndRetch := false }

def sample (early : Bool) (gap : Nat) (v : TongueScope.Return) : Chart where
  episode := ⟨⟨1,1⟩,1⟩
  day t := if t ≤ 4 then t else 4 + gap + (t-5)
  exam t := if t = 3 then Classification.joint else
    { ordinary with averseCold := decide (t = 0) }
  plague t := if early ∧ (t = 1 ∨ t = 2) then Epidemic.firstSigns else {}
  tongue t := if t = 0 then Defence.early else if t = 2 then Defence.mixed else {}
  align t q := (t = 0 ∧ q = .wei) ∨ (t = 2 ∧ (q = .qi ∨ q = .ying))
  conditions := { upperUntreated := (· = 0), reverse := (· = 0) }
  first t := if t = 3 then some true else none
  inside := (· = 3)
  taken i j := i = 3 ∧ j = 4
  noSweat := (· = 4)
  deep := (· = 5)
  depth _ := v
  symptomsBack := (· = 5)

def trial (r : Bool) (n : Prop) : Reading := { literal := r, namedReturn := n }
def gapOK (g : Nat) := g = 2 ∨ g = 3

section Sample
variable {e : Bool} {g : Nat} {v : TongueScope.Return} {r : Bool} {n : Prop}
  {a : Diagnoses} {f : Times} {b : World}

theorem class_sample (e : Bool) (g : Nat) (v : TongueScope.Return) (t : Nat) :
    Classification.Allowed ((sample e g v).exam t) ∧ ((sample e g v).exam t).warm ∧
    (Classification.wu ((sample e g v).exam t) ↔ t = 3) := by
  by_cases k : t = 3
  · subst t
    exact ⟨Classification.joint_forced.1,rfl,by simp [sample,Classification.wu,Classification.joint]⟩
  · simp only [sample,if_neg k]
    simp [Classification.Allowed,Classification.FaceLink,Classification.Context,
      Classification.wu,Classification.zhang,ordinary,Classification.joint,k]

theorem location_sample (e : Bool) (g : Nat) (v : TongueScope.Return) (t : Nat) :
    let z := source (sample e g v) t
    (Epidemic.notYet z ↔ e ∧ (t = 1 ∨ t = 2)) ∧ ¬z.taiyang ∧ ¬z.drySand ∧
      (∀ r n, ¬Epidemic.confined (trial r n).outbreak z) ∧
      (z.rapidMiddlePulse ↔ e ∧ (t = 1 ∨ t = 2)) := by
  have late : ((sample e g v).exam t).lateWorse := by
    by_cases k : t = 3 <;> simp [sample,k,ordinary,Classification.joint]
  simp only [Epidemic.notYet,Epidemic.early,Epidemic.confined,Epidemic.powderSign,source,late]
  by_cases k : e ∧ (t = 1 ∨ t = 2) <;> simp [sample,k,Epidemic.firstSigns]

theorem current_sample (e : Bool) (g : Nat) (v : TongueScope.Return) (k : Nat) :
    (k = 5 ∧ ∃ i j, current (sample e g v) i j k) ↔ k = 5 ∧ gapOK g := by
  constructor
  · rintro ⟨rfl,i,j,⟨(rfl : i = 3),(rfl : j = 4)⟩,_,_,_,d⟩
    refine ⟨rfl,?_⟩
    simp [sample] at d
    unfold gapOK
    omega
  · rintro ⟨rfl,d⟩
    refine ⟨rfl,3,4,⟨rfl,rfl⟩,by decide,by decide,by simp [sample],?_⟩
    simp [sample]
    unfold gapOK at d
    omega

theorem ret_sample (e : Bool) (g : Nat) (v : TongueScope.Return) (f : Times) (k : Nat) :
    returned (sample e g v) f k ↔ k = 5 ∧ gapOK g ∧ f 4 := by
  constructor
  · rintro ⟨i,j,c,_,_,y,(rfl : j = 4),z⟩
    exact ⟨z,((current_sample _ _ _ _).mp ⟨z,i,4,c⟩).2,y⟩
  · rintro ⟨rfl,a,y⟩
    obtain ⟨i,j,c⟩ := ((current_sample e g v 5).mpr ⟨rfl,a⟩).2
    obtain ⟨(rfl : i = 3),(rfl : j = 4)⟩ := c.1
    exact ⟨3,4,c,rfl,rfl,y,rfl,rfl⟩

theorem branch_sample (r : Bool) (n : Prop) (e : Bool) (g : Nat) (v : TongueScope.Return)
    (a : Diagnoses) (f : Times) (t : Nat) :
    let s := request (trial r n) (sample e g v) a f t
    (s.anyDown ↔ t = 3 ∨ t = 5 ∧ gapOK g ∧ f 4) ∧
    (s.cheng ↔ t = 3 ∨ t = 5 ∧ gapOK g ∧ f 4 ∧ n) ∧
    (s.noCheng ↔ t = 5 ∧ gapOK g ∧ a 5 .w ∧ TongueScope.ban r v) ∧ ¬s.noDown := by
  have z : sixteenth (sample e g v) a t ↔ t = 5 ∧ gapOK g ∧ a 5 .w := by
    constructor
    · rintro ⟨d,(rfl : t = 5),_,k⟩
      exact ⟨rfl,((current_sample e g v 5).mp ⟨rfl,k⟩).2,d⟩
    · rintro ⟨rfl,k,d⟩
      exact ⟨d,rfl,rfl,((current_sample e g v 5).mpr ⟨rfl,k⟩).2⟩
  simp only [request,z,ret_sample,(class_sample e g v t).2.2]
  by_cases k : t = 3 <;> simp [sample,k,firstRule,TongueScope.three,trial,and_assoc]

theorem sample_capacity (e : Bool) (g : Nat) (v : TongueScope.Return) (r : Bool) (n : Prop) :
    let x := sample e g v
    let l := trial r n
    let u := skip l x
    Capacity x.conditions u ∧ (∀ t, 0 < t → ¬(e ∧ (t = 1 ∨ t = 2)) →
      (top l x).stomach t) ∧ (top l x).lung 0 ∧ (top l x).lung 2 ∧ (top l x).sac 2 := by
  let x := sample e g v
  let u := skip (trial r n) x
  have mid (t : Nat) (a : 0 < t) (k : ¬(e ∧ (t = 1 ∨ t = 2))) :
      canMiddle x.conditions u t :=
    ⟨a,fun b => b.elim False.elim (fun z => k ((location_sample _ _ _ _).1.mp z.2)),
      id,fun b => False.elim b⟩
  have up (t : Nat) : roomAbove x.conditions u t := by
    refine ⟨id,fun z => ⟨3,?_,mid 3 (by decide) (by simp)⟩⟩
    change t = 0 at z
    omega
  have sac : (ceiling x.conditions u).sac 2 := ⟨up 2,by decide,id⟩
  refine ⟨⟨up 0,id,fun _ z => False.elim z,?_⟩,mid,
    ⟨up 0,.inl rfl⟩,⟨up 2,.inr id⟩,sac⟩
  intro t h
  change t = 0 at h
  exact ⟨2,by omega,sac⟩

theorem clock_sample (e : Bool) (g : Nat) (v : TongueScope.Return) (i j : Nat)
    (a : i < j) : (sample e g v).day i ≤ (sample e g v).day j := by
  simp only [sample]
  split <;> split <;> omega

theorem sample_iff (r : Bool) (n : Prop) (e : Bool) (g : Nat) (v : TongueScope.Return)
    (a : Diagnoses) (f : Times) :
    let x := sample e g v
    let l := trial r n
    (∃ b, Joint l x b ∧ b.label = a ∧ b.course.floatingPulse = f) ↔
      ClassOK x a ∧ PulseOK l x f ∧ (e → ¬a 1 .w ∧ ¬a 2 .w) ∧
      ¬(gapOK g ∧ f 4 ∧ a 5 .w ∧ n ∧ TongueScope.ban r v) := by
  let x := sample e g v
  let l := trial r n
  have z := sample_capacity e g v r n
  constructor
  · rintro ⟨b,h,rfl,rfl⟩
    have k := local_bounds h
    have t := project h
    have bar (i : Nat) (u : e ∧ (i = 1 ∨ i = 2)) : ¬b.label i .w :=
      fun q => t.within.middle i (t.reported.middle i (.inr (.inl q)))
        (.inr ⟨rfl,(location_sample _ _ _ _).1.mpr u⟩)
    refine ⟨k.1,k.2,fun e' => ⟨bar _ ⟨e',.inl rfl⟩,bar _ ⟨e',.inr rfl⟩⟩,?_⟩
    rintro ⟨d,s,w,g',p⟩
    have u := branch_sample r n e g v b.label b.course.floatingPulse 5
    exact (t.localOk.law 5).1
      ⟨u.2.1.mpr (.inr ⟨rfl,d,s,g'⟩),u.2.2.1.mpr ⟨rfl,d,w,p⟩⟩
  · rintro ⟨cls,pul,bar,ok⟩
    apply (image_iff _ _ _ _).mpr
    have on : ¬(source x 0).dayTwoThree := by simp [source,x,sample]
    have ds (t : Nat) : Defence.clash l.defence (x.tongue t) = false := by
      by_cases a : t = 0 <;> by_cases b : t = 2 <;>
        simp only [l,trial,x,sample] <;> split <;> first | decide | split <;> decide
    have ordered : ∀ i j, x.taken i j → i < j := by
      rintro i j ⟨(rfl : i = 3),(rfl : j = 4)⟩
      decide
    refine ⟨⟨clock_sample e g v,ordered,(class_sample _ _ _ _).2.1,on,
      fun t => (class_sample _ _ _ t).1,cls.1,cls.2.1,
      fun t k => False.elim ((location_sample e g v t).2.1 k),pul.1,pul.2,ds,?_,?_⟩,z.1,
      ⟨fun _ h => False.elim h,?_,fun _ h => False.elim h,?_,?_,?_,?_⟩⟩
    · intro t k q
      have a := location_sample e g v t
      have p := (a.1.mp k).2
      rcases q with d | y
      · exact a.2.2.1 d
      · have w := ((ret_sample e g v f t).mp y).1
        omega
    · intro t
      have u := branch_sample r n e g v a f t
      refine ⟨fun h => ?_,fun h => u.2.2.2 h.2⟩
      obtain ⟨k,d,w,p⟩ := u.2.2.1.mp h.2
      rcases u.2.1.mp h.1 with m|⟨_,_,s,b⟩
      · omega
      · exact ok ⟨d,s,w,b,p⟩
    · rintro t (m|w|⟨_,d|y⟩)
      · exact False.elim m
      · apply z.2.1 t (cls.2.2 _ w)
        rintro ⟨h,rfl|rfl⟩
        · exact (bar h).1 w
        · exact (bar h).2 w
      · exact False.elim ((location_sample e g v t).2.2.1 d)
      · have h := ((ret_sample e g v f t).mp y).1
        exact z.2.1 t (by omega) (by simp [h])
    · rintro t (b|⟨q,_⟩)
      · exact False.elim b
      · have h : t = 0 := by simpa [sample] using q
        subst t
        exact ⟨rfl,z.2.2.1⟩
    · rintro t (b|⟨q,_⟩)
      · exact False.elim b
      · have h : t = 2 := by simpa [sample] using q
        subst t
        exact .inl ⟨by decide,z.2.2.2.1⟩
    · rintro t (b|⟨q,_⟩|⟨_,k⟩)
      · exact False.elim b
      · have h : t = 2 := by simpa [sample] using q
        subst t
        exact z.2.2.2.2
      · exact False.elim ((location_sample e g v t).2.2.2.1 r n k)
    · rintro t (b|⟨q,_⟩)
      · exact False.elim b
      · simp [sample] at q


theorem label_floor (e : Bool) (g : Nat) (v : TongueScope.Return) :
    ClassOK (sample e g v) (low (sample e g v)) ∧
      ∀ t, low (sample e g v) t .w ↔ t = 3 := by
  have m (t : Nat) : low (sample e g v) t .w ↔ t = 3 := by
    simpa only [low,Classification.support,sample, and_false,or_false] using
      (class_sample e g v t).2.2
  refine ⟨⟨?_,fun _ k => False.elim k,fun t k => ?_⟩,m⟩
  · exact fun t => ⟨fun _ => Or.inl,fun q z k => k.elim
      (Classification.consistent _ (class_sample _ _ _ t).1 q z) (fun v => False.elim v.2)⟩
  · have h := (m t).mp k
    omega

theorem pulse_floor (r : Bool) (n : Prop) (e : Bool) (g : Nat) (v : TongueScope.Return) :
    PulseOK (trial r n) (sample e g v) (floatBase (sample e g v)) ∧
    ¬floatBase (sample e g v) 4 ∧ floatCap (trial r n) (sample e g v) 4 := by
  have bot (t : Nat) : ¬floatBase (sample e g v) t := by
    rintro (a|k|k)
    · exact a
    · exact (location_sample e g v t).2.1 k
    · simp [sample] at k
  refine ⟨⟨fun _ => id,fun t y => False.elim (bot _ y)⟩,bot 4,?_⟩
  rintro ⟨_,a|b⟩
  · have h := (location_sample e g v 4).2.2.2.2.mp a
    simp at h
  · simp [deepAt,sample] at b

theorem sample_live (r : Bool) (n : Prop) (e : Bool) (g : Nat) (v : TongueScope.Return) :
    Possible (Joint (trial r n) (sample e g v)) := by
  have h := label_floor e g v
  have k := pulse_floor r n e g v
  obtain ⟨b,z,_⟩ := (sample_iff r n e g v _ _).mpr
    ⟨h.1,k.1,fun _ => ⟨fun d => (by decide : 1 ≠ 3) ((h.2 _).mp d),
      fun d => (by decide : 2 ≠ 3) ((h.2 _).mp d)⟩,fun j => k.2.1 j.2.1⟩
  exact ⟨b,z⟩

/-- 即使固定整段病史和一套解释，分类、脉浮两列可以各自完全恢复，
    也可能出现一个无法配对的局部答案。两列的外延都没有删去这个端点。 -/
theorem marginal_not_joint (r : Bool) (n : Prop) (g : Nat) (v : TongueScope.Return) :
    let x := sample false g v
    let l := trial r n
    (∀ a, ClassOK x a → ∃ b, Joint l x b ∧ b.label = a) ∧
    (∀ f, PulseOK l x f → ∃ b, Joint l x b ∧ b.course.floatingPulse = f) ∧
    ((∀ a f, ClassOK x a → PulseOK l x f →
      ∃ b, Joint l x b ∧ b.label = a ∧ b.course.floatingPulse = f) ↔
      ¬(gapOK g ∧ n ∧ TongueScope.ban r v)) := by
  let x := sample false g v
  have h := label_floor false g v
  have k := pulse_floor r n false g v
  refine ⟨?_,?_,?_⟩
  · intro d ok
    obtain ⟨b,z,u,_⟩ := (sample_iff r n false g v _ _).mpr
      ⟨ok,k.1,fun b => False.elim (Bool.noConfusion b),fun j => k.2.1 j.2.1⟩
    exact ⟨b,z,u⟩
  · intro f ok
    obtain ⟨b,z,_,u⟩ := (sample_iff r n false g v _ _).mpr
      ⟨h.1,ok,fun b => False.elim (Bool.noConfusion b),
        fun j => (by decide : 5 ≠ 3) ((h.2 5).mp j.2.2.1)⟩
    exact ⟨b,z,u⟩
  · constructor
    · intro all bad
      have d : high x 5 .w := ⟨fun v => Bool.noConfusion v,fun _ => by decide⟩
      have p := all _ _ (class_bounds h.1).2.1
        ⟨k.1.2,fun _ => id⟩
      exact ((sample_iff r n false g v _ _).mp p).2.2.2 ⟨bad.1,k.2.2,d,bad.2⟩
    · intro ok d f u z
      exact (sample_iff r n false g v _ _).mpr
        ⟨u,z,fun b => False.elim (Bool.noConfusion b),fun p => ok ⟨p.1,p.2.2.2⟩⟩

theorem opposed_pairs (r : Bool) (v : Bool) :
    let x := sample false 2 ⟨v,false⟩
    let l := trial r True
    (∃ b, Joint l x b ∧ b.label 5 .w ∧ ¬b.course.floatingPulse 4) ∧
    (∃ b, Joint l x b ∧ ¬b.label 5 .w ∧ b.course.floatingPulse 4) ∧
    ¬∃ b, Joint l x b ∧ b.label 5 .w ∧ b.course.floatingPulse 4 := by
  have k := marginal_not_joint r True 2 ⟨v,false⟩
  have u := label_floor false 2 ⟨v,false⟩
  have d := pulse_floor r True false 2 ⟨v,false⟩
  have incompatible : ¬∃ b, Joint (trial r True) (sample false 2 ⟨v,false⟩) b ∧
      b.label 5 .w ∧ b.course.floatingPulse 4 := by
    rintro ⟨b,h,w,f⟩
    exact ((sample_iff r True false 2 ⟨v,false⟩ _ _).mp ⟨b,h,rfl,rfl⟩).2.2.2
      ⟨.inl rfl,f,w,trivial,.inr rfl⟩
  have c : high (sample false 2 ⟨v,false⟩) 5 .w :=
    ⟨fun h => Bool.noConfusion h,fun _ => by decide⟩
  obtain ⟨b,h,p⟩ := k.1 _ (class_bounds u.1).2.1
  obtain ⟨m,j,q⟩ := k.2.1 _ ⟨d.1.2,fun _ => id⟩
  rw [← p] at c
  have f : m.course.floatingPulse 4 := q.symm ▸ d.2.2
  exact ⟨⟨b,h,c,fun a => incompatible ⟨b,h,c,a⟩⟩,
    ⟨m,j,fun a => incompatible ⟨m,j,a,f⟩,f⟩,incompatible⟩

/-- 取得复诊的两项独立肯定时，以一般下法解释更下能给出非承气的同次实现。 -/
theorem overlaid_live (r : Bool) (e : Bool) (g : Nat) (v : TongueScope.Return) :
    ∃ b, Joint (trial r False) (sample e g v) b ∧ b.label 5 .w ∧ b.course.floatingPulse 4 := by
  let x := sample e g v
  let a : Diagnoses := fun t q => low x t q ∨ (t = 5 ∧ q = .w)
  have h := label_floor e g v
  have k := pulse_floor r False e g v
  have ok : ClassOK x a := by
    refine ⟨?_,fun _ u => False.elim u,?_⟩
    · intro t
      refine ⟨fun q z => .inl ((h.1.1 t).1 q z),?_⟩
      rintro q z (u|⟨rfl,rfl⟩)
      · exact (h.1.1 t).2 q z u
      · exact Bool.noConfusion z
    · rintro t (w|⟨rfl,_⟩)
      · exact h.1.2.2 t w
      · decide
  have bar (t : Nat) (l : t < 3) : ¬a t .w := by
    rintro (w|⟨d,_⟩)
    · exact Nat.ne_of_lt l ((h.2 t).mp w)
    · omega
  obtain ⟨b,z,p,q⟩ := (sample_iff r False e g v _ _).mpr
    ⟨ok,⟨k.1.2,fun _ => id⟩,fun _ => ⟨bar _ (by decide),bar _ (by decide)⟩,fun w => w.2.2.2.1⟩
  exact ⟨b,z,p.symm ▸ (show a 5 .w from .inr ⟨rfl,rfl⟩),q.symm ▸ k.2.2⟩

/-- 复诊胃位不是由再次见老黄诸候取得。两条独立的来路在这里相遇。 -/
theorem relapse_site (h : Joint (trial r n) (sample e g v) b) (days : gapOK g)
    (floats : b.course.floatingPulse 4) :
    returned (sample e g v) b.course.floatingPulse 5 ∧ b.course.gastric 5 ∧
    (places b.course.base).middle 5 ∧ (layers b.course.base).qi 5 ∧
    ¬Classification.wu ((sample e g v).exam 5) ∧ ∃ i, b.permit 5 i := by
  have y := (ret_sample e g v b.course.floatingPulse 5).mpr ⟨rfl,days,floats⟩
  have stomach := h.gastric 5 y
  have m := (h.epidemic.gastricBridge 5 rfl).mp stomach
  exact ⟨y,stomach,m,(aligned _).stomach _ m,
    fun c => (by decide : 5 ≠ 3) ((class_sample _ _ _ _).2.2.mp c),
    (h.down 5).1.1 (.inr y)⟩

theorem other_required (h : Joint (trial r n) (sample e g v) b) (days : gapOK g)
    (floats : b.course.floatingPulse 4) (d : b.label 5 .w) (ban : TongueScope.ban r v) :
    b.permit 5 false ∧ ¬b.permit 5 true ∧ ¬n := by
  have u := branch_sample r n e g v b.label b.course.floatingPulse 5
  have no := (h.down 5).1.2.2 (u.2.2.1.mpr ⟨rfl,days,d,ban⟩)
  have w := (h.down 5).1.1 (u.1.mpr (.inr ⟨rfl,days,floats⟩))
  have narrow : ¬n := fun k => no ((h.down 5).1.2.1 (u.2.1.mpr (.inr ⟨rfl,days,floats,k⟩)))
  obtain ⟨_|_,p⟩ := w
  · exact ⟨p,no,narrow⟩
  · exact False.elim (no p)


end Sample

/-! 反事实核对。删去某一个肺事件时，只有上焦和气分的来路会变。
    还要查该诊是否承担俱急要求或未治后的见证。 -/
def omitLung (p : Process) (t : Nat) : Process :=
  {p with lung := fun k => p.lung k ∧ k ≠ t}

theorem fewer {p : Process} (t : Nat) : Contained (omitLung p t) p :=
  ⟨fun _ => And.left,fun _ => id,fun _ => id,fun _ => id,fun _ => id⟩

theorem remove_ok {p : Process} (h : Common p) {t : Nat} (z : 0 < t)
    (keep : p.conditions.urgent t → p.sac t) : Common (omitLung p t) := by
  refine ⟨⟨h.onset,Nat.ne_of_lt z⟩,h.entry,h.inward,h.via,
    ⟨fun k a => h.moves.upper k (a.imp And.left id),h.moves.middle,?_,h.moves.reverse⟩⟩
  intro k u
  have g := h.moves.urgent k u
  refine ⟨?_,g.2⟩
  by_cases e : k = t
  · subst k
    exact .inr (keep u)
  · exact g.1.imp (fun x => ⟨x,e⟩) id

theorem remove_test {r : Reading} {x : Chart} {p : Process} {a : Diagnoses} {f : Times}
    (h : Test r x a f (places p) (layers p)) {t : Nat} (z : 0 < t)
    (up : x.present.upper t → p.sac t)
    (air : (want r x a f).qi t → p.stomach t ∨ p.damp t) :
    Test r x a f (places (omitLung p t)) (layers (omitLung p t)) := by
  have u := h.reported
  have d := h.within
  refine ⟨h.localOk,h.fixed,
    ⟨fun k b => d.upper k (b.imp And.left id),d.middle,d.lower,
      fun k b => d.wei k ((fewer t).layer k .wei b),
      fun k b => d.qi k ((fewer t).layer k .qi b),d.ying,d.blood⟩,
    ⟨?_,u.middle,u.lower,?_,?_,u.ying,u.blood⟩⟩
  · intro k q
    by_cases e : k = t
    · subst k
      exact .inr (up q)
    exact (u.upper k q).imp (fun x => ⟨x,e⟩) id
  · intro k q
    obtain ⟨a,b⟩ := u.wei k q
    exact ⟨a,b,fun e => Nat.ne_of_lt z (a.symm.trans e)⟩
  · intro k q
    by_cases e : k = t
    · subst k
      exact .inr (air q)
    exact (u.qi k q).imp (fun v => ⟨v.1,v.2,e⟩) id

/-- 包络能否代上焦、胃脾或下部湿阻能否代气分，用同一条可行的最大史检验。 -/
theorem omit_lung_iff {r : Reading} {x : Chart} (live : Possible (Joint r x)) (t : Nat) :
    (∃ b, Joint r x b ∧ ¬b.course.base.lung t) ↔
    0 < t ∧ ((x.conditions.urgent t ∨ x.present.upper t) → (top r x).sac t) ∧
    ((want r x (low x) (floatBase x)).qi t → (top r x).stomach t ∨ (top r x).damp t) := by
  have j := maximal_model ((possible_iff _ _).mp live)
  constructor
  · rintro ⟨b,h,n⟩
    have c := h.epidemic.common
    have g := minimal_test h
    have k := (greatest _ _ c h.fixed g.within).2
    refine ⟨Nat.pos_of_ne_zero (fun e => n (e.symm ▸ c.onset)),?_,?_⟩
    · intro u
      have m : (places b.course.base).upper t :=
        u.elim (fun z => (c.moves.urgent t (h.fixed.symm ▸ z)).1) (h.present.upper t)
      exact k.sac t (m.resolve_left n)
    · intro q
      exact ((g.reported.qi _ q).resolve_left (fun y => n y.2)).imp (k.stomach t) (k.damp t)
  · rintro ⟨a,c,v⟩
    have z := remove_ok j.epidemic.common a (fun u => c (.inl u))
    have w := remove_test (project j) a (fun u => c (.inr u)) v
    exact ⟨_,rebuild_ok z w,fun h => h.2 rfl⟩

theorem lung_open_iff {r : Reading} {x : Chart} (live : Possible (Joint r x)) (t : Nat) :
    Underdetermined (Joint r x) (fun b => b.course.base.lung t) ↔
    (top r x).lung t ∧ 0 < t ∧
    ((x.conditions.urgent t ∨ x.present.upper t) → (top r x).sac t) ∧
    ((want r x (low x) (floatBase x)).qi t → (top r x).stomach t ∨ (top r x).damp t) := by
  refine and_congr ⟨?_,fun v => ⟨_,maximal_model ((possible_iff _ _).mp live),v⟩⟩
    (omit_lung_iff live t)
  rintro ⟨b,h,m⟩
  exact (greatest _ _ h.epidemic.common h.fixed (project h).within).2.lung t m

/-- 给满截至 t 的未归胃限制可以反推出气分的唯一来路。
    没有来诊本身不能证明这段时期都未归胃。 -/
theorem located_qi {r : Reading} {x : Chart} {b : World} (h : Joint r x b) (t : Nat)
    (same : r.outbreak.stomachBridge)
    (span : ∀ u, 0 < u → u ≤ t → Epidemic.notYet (source x u))
    (q : (layers b.course.base).qi t) :
    b.course.base.lung t ∧ ¬(places b.course.base).middle t ∧ ¬(places b.course.base).lower t := by
  have k (u : Nat) (le : u ≤ t) : ¬b.course.base.stomach u := by
    intro m
    exact (Epidemic.project h.epidemic).before u same
      (span u (h.epidemic.common.entry _ m) le) m
  have l : ¬(places b.course.base).lower t := by
    intro z
    obtain ⟨u,lt,m⟩ := h.epidemic.common.via t z
    exact k _ (Nat.le_of_lt lt) m
  have a := k t (Nat.le_refl _)
  exact ⟨(q.resolve_right (fun z => z.elim a (fun d => l (.inl d)))).2,a,l⟩

theorem mixed_layers {r : Bool} {n : Prop} {e : Bool} {g : Nat} {v : TongueScope.Return}
    {b : World} (h : Joint (trial r n) (sample e g v) b) :
    (layers b.course.base).ying 2 ∧ (layers b.course.base).qi 2 := by
  have m := Defence.mixed_transfer.1.2 (b.stage 2) (h.defence 2)
  exact ⟨(h.read 2 .ying (.inr ⟨rfl,.inr rfl⟩)).mp m.1,
    (h.read 2 .qi (.inr ⟨rfl,.inl rfl⟩)).mp m.2⟩

theorem identifiable (r : Bool) (n : Prop) (g : Nat) (v : TongueScope.Return) :
    Forced (Joint (trial r n) (sample true g v)) (fun b => b.course.base.lung 2 ∧
      (layers b.course.base).ying 2 ∧ (layers b.course.base).qi 2 ∧
      ¬(places b.course.base).middle 2 ∧ ¬(places b.course.base).lower 2) ∧
    Underdetermined (Joint (trial r n) (sample false g v)) (fun b => b.course.base.lung 2) := by
  constructor
  · refine ⟨sample_live _ _ _ _ _,?_⟩
    intro b h
    have m := mixed_layers h
    have k := located_qi h 2 rfl (fun t a c =>
      (location_sample _ _ _ _).1.mpr ⟨rfl,by omega⟩) m.2
    exact ⟨k.1,m.1,m.2,k.2⟩
  · have z := sample_capacity false g v r n
    exact (lung_open_iff (sample_live _ _ _ _ _) _).mpr
      ⟨z.2.2.2.1,by decide,fun _ => z.2.2.2.2,fun _ => .inl (z.2.1 2 (by decide) (by simp))⟩

/-- 一组可共同取到的跨诊答案。时点 4 的无汗脉浮同时满足吴瑭第13条的前件；
    其指征不再扩成此病程其他时刻的处置。 -/
theorem six_events (r : Bool) (v : Bool) :
    let x := sample true 2 ⟨v,false⟩
    let l := trial r False
    let scope := fun b : World => Joint l x b ∧ b.label 5 .w ∧ b.course.floatingPulse 4
    Forced scope (fun b =>
      b.stage 0 .wei ∧ b.course.membrane 1 ∧ ¬b.course.floatingPulse 1 ∧
      b.course.base.lung 2 ∧ b.stage 2 .qi ∧ b.stage 2 .ying ∧
      b.label 3 .j ∧ b.label 3 .w ∧ b.label 3 .h ∧ b.course.gastric 3 ∧
      (layers b.course.base).qi 3 ∧ b.permit 3 true ∧
      x.noSweat 4 ∧ b.course.floatingPulse 4 ∧
      b.course.gastric 5 ∧ (layers b.course.base).qi 5 ∧
      b.permit 5 false ∧ ¬b.permit 5 true) := by
  refine ⟨overlaid_live _ _ _ _,?_⟩
  rintro b ⟨h,w,f⟩
  have a := (h.defence 0).1 .wei (by rfl)
  have k := (identifiable r False 2 ⟨v,false⟩).1.2 b h
  have m := Defence.mixed_transfer.1.2 (b.stage 2) (h.defence 2)
  have j := (visit_iff _ _ _).mp (h.classifies 3)
  have c := Classification.joint_forced.2.2 (b.label 3) j.2.1
  have p := j.2.2 c.2.1
  have d := (h.down 3).1.2.1 (.inl ⟨rfl,trivial,rfl⟩)
  have g := relapse_site h (.inl rfl) f
  have u := other_required h (.inl rfl) f w (.inr rfl)
  exact ⟨a,(h.epidemic.incubation 1 rfl).1,h.epidemic.pulse 1 rfl rfl,k.1,m.2,m.1,
    c.1,c.2.1,c.2.2,(h.epidemic.gastricBridge 3 rfl).mpr p,(aligned _).stomach _ p,d,rfl,f,
    g.2.1,g.2.2.2.1,u.1,u.2.1⟩

theorem old_paths :
    answers WB02B.paths[5] ["下后无汗","脉浮"] = ["银翘汤"] ∧
    answers WB02B.paths[5] ["下后无汗"] = [] ∧
    answers WB02A.paths[2] (TongueScope.first (some true)) = ["大承气汤"] ∧
    answers WB02A.paths[2] (TongueScope.first (some false)) = [] := by decide


/-! 再查吴瑭本人的两句注文。把「已无肺证」加强到肺经气分事件也无；
    把下后无汗脉浮的「不在里」加强到当次未在胃。两项各自可撤。
    下后与复诊的两个胃位可以独立报出或留空。 -/
def AfterReading (s u : Prop) (p : Process) (first : Prop) (post : Prop) :=
  (s → post → ¬p.stomach 4) ∧ (u → first → ¬p.lung 3)

/-- 只在需要处给出中焦。时点 4、5 分别保留指定答复。 -/
def sparse (x : Chart) (a : Diagnoses) (m k : Prop) : Process where
  lung t := t = 0 ∨ t = 2
  stomach t := t = 3 ∨ (t = 4 ∧ m) ∨ (t = 5 ∧ k) ∨ (t ≠ 4 ∧ t ≠ 5 ∧ a t .w)
  sac t := t = 2
  damp _ := False
  stasis _ := False
  conditions := x.conditions

section Sparse
variable {e : Bool} {g : Nat} {v : TongueScope.Return} {r : Bool} {n : Prop}
  {a : Diagnoses} {f : Times} {m k : Prop}

theorem sparse_ok (ok : ClassOK (sample e g v) a) (m k : Prop) :
    Common (sparse (sample e g v) a m k) := by
  refine ⟨.inl rfl,?_,?_,fun _ z => z.elim False.elim False.elim,⟨?_,?_,?_,?_⟩⟩
  · rintro t (rfl|⟨rfl,_⟩|⟨rfl,_⟩|⟨_,_,h⟩)
    · decide
    · decide
    · decide
    · exact ok.2.2 _ h
  · rintro t (rfl : t = 2)
    decide
  · rintro t _ (rfl : t = 0)
    exact ⟨3,by decide,.inl rfl⟩
  · exact fun _ _ h => False.elim h
  · exact fun _ h => False.elim h
  · rintro t (rfl : t = 0)
    exact ⟨2,by decide,rfl⟩

theorem sparse_test
    (old : Admits (trial r n) (sample e g v) a f)
    (atFour : a 4 .w → m) (atFive : a 5 .w ∨ (gapOK g ∧ f 4) → k) :
    let p := sparse (sample e g v) a m k
    Test (trial r n) (sample e g v) a f (places p) (layers p) := by
  let x := sample e g v
  let p := sparse x a m k
  have j := maximal_model old
  have bar := ((sample_iff r n e g v a f).mp ⟨_,j,rfl,rfl⟩).2.2.1
  have sites (t : Nat) (w : a t .w) : p.stomach t := by
    by_cases t4 : t = 4
    · exact .inr (.inl ⟨t4,atFour (t4 ▸ w)⟩)
    by_cases t5 : t = 5
    · exact .inr (.inr (.inl ⟨t5,atFive (.inl (t5 ▸ w))⟩))
    exact .inr (.inr (.inr ⟨t4,t5,w⟩))
  refine ⟨old.1,rfl,
    ⟨fun _ _ => id,?_,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,
      fun _ h => False.elim h⟩,
    ⟨fun _ h => False.elim h,?_,fun _ h => False.elim h,?_,?_,?_,?_⟩⟩
  · rintro t v (z|⟨_,q⟩)
    · exact z
    obtain ⟨y,z⟩ := (location_sample _ _ _ _).1.mp q
    rcases v with c|⟨c,_⟩|⟨c,_⟩|⟨_,_,w⟩
    · omega
    · omega
    · omega
    · rcases z with rfl|rfl
      · exact (bar y).1 w
      · exact (bar y).2 w
  · rintro t (b|w|⟨_,d|y⟩)
    · exact False.elim b
    · exact sites _ w
    · exact False.elim ((location_sample e g v t).2.2.1 d)
    · obtain ⟨rfl,z⟩ := (ret_sample _ _ _ _ _).mp y
      exact .inr (.inr (.inl ⟨rfl,atFive (.inr z)⟩))
  · rintro t (b|⟨q,_⟩)
    · exact False.elim b
    · have h : t = 0 := by simpa [sample] using q
      exact ⟨h,.inl h⟩
  · rintro t (b|⟨q,_⟩)
    · exact False.elim b
    · have h : t = 2 := by simpa [sample] using q
      exact .inl ⟨by omega,.inr h⟩
  · rintro t (b|⟨q,_⟩|⟨_,z⟩)
    · exact False.elim b
    · exact (show t = 2 by simpa [sample] using q)
    · exact False.elim ((location_sample e g v t).2.2.2.1 r n z)
  · rintro t (b|⟨q,_⟩)
    · exact False.elim b
    · simp [sample] at q

theorem last_fit (r : Bool) (n : Prop) (e : Bool) (g : Nat) (v : TongueScope.Return)
    (a : Diagnoses) (f : Times) (d : Region Bool) :
    (request (trial r n) (sample e g v) a f 5).Fits d ↔
      TongueScope.Realizes (gapOK g ∧ f 4) (gapOK g ∧ f 4 ∧ n)
        (gapOK g ∧ a 5 .w ∧ TongueScope.ban r v) d := by
  have h := branch_sample r n e g v a f 5
  simp only [Request.Fits,TongueScope.Realizes,h.1,h.2.1,h.2.2.1,h.2.2.2]
  simp

/-- 原族中两个胃位、末次下法全部许可集以及两项注文的精确像。
    元素 d false 指非承气的下法，不指定医家或方名。 -/
theorem complete_sample (r : Bool) (n s u : Prop) (e : Bool) (g : Nat)
    (v : TongueScope.Return) (a : Diagnoses) (f : Times) (m k : Prop) (d : Region Bool) :
    let x := sample e g v
    let l := trial r n
    (∃ b, Joint l x b ∧ b.label = a ∧ b.course.floatingPulse = f ∧
      (b.course.gastric 4 ↔ m) ∧ (b.course.gastric 5 ↔ k) ∧ b.permit 5 = d ∧
      AfterReading s u b.course.base (Classification.wu (x.exam 3))
        (x.taken 3 4 ∧ x.noSweat 4 ∧ f 4)) ↔
      ClassOK x a ∧ PulseOK l x f ∧ (e → ¬a 1 .w ∧ ¬a 2 .w) ∧
      (a 4 .w → m) ∧ (s → f 4 → ¬m) ∧
      (a 5 .w ∨ (gapOK g ∧ f 4) → k) ∧
      TongueScope.Realizes (gapOK g ∧ f 4) (gapOK g ∧ f 4 ∧ n)
        (gapOK g ∧ a 5 .w ∧ TongueScope.ban r v) d := by
  let x := sample e g v
  let l := trial r n
  constructor
  · rintro ⟨b,h,rfl,rfl,w,z,rfl,y⟩
    have a := (sample_iff _ _ _ _ _ _ _).mp ⟨b,h,rfl,rfl⟩
    have q (t : Nat) (v : b.label t .w) : b.course.gastric t :=
      (h.epidemic.gastricBridge t rfl).mpr (((visit_iff _ _ _).mp (h.classifies t)).2.2 v)
    exact ⟨a.1,a.2.1,a.2.2.1,fun p => w.mp (q 4 p),fun c i m =>
      y.1 c ⟨⟨rfl,rfl⟩,rfl,i⟩ ((h.epidemic.gastricBridge _ rfl).mp (w.mpr m)),
      fun p => z.mp (p.elim (q 5) (fun a => (relapse_site h a.1 a.2).2.1)),
      (last_fit _ _ _ _ _ _ _ _).mp (h.down 5)⟩
  · rintro ⟨c,p,q,w,z,j,dok⟩
    have ban : ¬(gapOK g ∧ f 4 ∧ a 5 .w ∧ n ∧ TongueScope.ban r v) :=
      fun bad => dok.2.2 ⟨bad.1,bad.2.2.1,bad.2.2.2.2⟩ (dok.2.1 ⟨bad.1,bad.2.1,bad.2.2.2.1⟩)
    have old := (image_iff _ _ _ _).mp ((sample_iff r n e g v a f).mpr ⟨c,p,q,ban⟩)
    let b := rebuild l x a f (sparse x a m k)
    have h : Joint l x b := rebuild_ok (sparse_ok c m k) (sparse_test old w j)
    let b' := { b with permit := fun t => if t = 5 then d else b.permit t }
    have assign : ∀ t, (request l x a f t).Fits (b'.permit t) := by
      intro t
      by_cases y : t = 5
      · subst t
        exact (last_fit _ _ _ _ _ _ _ _).mpr dok
      · simp only [b',if_neg y]
        exact h.down t
    have u4 : b.course.base.stomach 4 ↔ m := by
      change (sparse x a m k).stomach 4 ↔ m
      simp [sparse]
    have u5 : b.course.base.stomach 5 ↔ k := by
      change (sparse x a m k).stomach 5 ↔ k
      simp [sparse]
    exact ⟨b',{h with down := assign},rfl,rfl,(h.epidemic.gastricBridge _ rfl).trans u4,
      (h.epidemic.gastricBridge _ rfl).trans u5,rfl,
      fun a t y => z a t.2.2 (u4.mp y),fun _ _ h => h.elim (by decide) (by decide)⟩

end Sparse


/-! 保持所有原病程的判别。原域取同样的三焦和分层限制、未治记录、已给吴氏
    病名或首条完整证据所需的中焦。尚未采纳疫论和同诊分层的额外限制。 -/
def priorSlots (x : Chart) : Slots :=
  { x.present with middle := fun t => x.present.middle t ∨ low x t .w }

def Prior (x : Chart) (p : Process) :=
  Common p ∧ p.conditions = x.conditions ∧ Avoids x.absent (places p) (layers p) ∧
  Meets (priorSlots x) (places p) (layers p)

theorem prior_of_joint {r : Reading} {x : Chart} {b : World} (h : Joint r x b) :
    Prior x b.course.base :=
  let u := h.present
  let m := (minimal_test h).reported
  ⟨h.epidemic.common,h.fixed,h.absent,
    ⟨u.upper,fun t k => m.middle t (k.imp id Or.inl),u.lower,u.wei,u.qi,u.ying,u.blood⟩⟩

/-- 新增肯定只可能落在中焦或四层。none 指中焦，some 指原四层问项。 -/
def slot (s : Slots) (t : Nat) : Option Defence.Query → Prop
  | none => s.middle t
  | some .wei => s.wei t
  | some .qi => s.qi t
  | some .ying => s.ying t
  | some .blood => s.blood t

def atTime (p : Process) (t : Nat) : Option Defence.Query → Prop
  | none => p.stomach t
  | some q => view (layers p) t q

def withDenial (n : Slots) (t : Nat) (q : Option Defence.Query) : Slots :=
  { n with
    middle := fun i => n.middle i ∨ (t = i ∧ q = none)
    wei := fun i => n.wei i ∨ (t = i ∧ q = some .wei)
    qi := fun i => n.qi i ∨ (t = i ∧ q = some .qi)
    ying := fun i => n.ying i ∨ (t = i ∧ q = some .ying)
    blood := fun i => n.blood i ∨ (t = i ∧ q = some .blood) }

theorem denial_iff (p : Process) (n : Slots) (t : Nat) (q : Option Defence.Query) :
    Avoids (withDenial n t q) (places p) (layers p) ↔
      Avoids n (places p) (layers p) ∧ ¬atTime p t q := by
  constructor
  · intro h
    refine ⟨⟨h.upper,fun i v w => h.middle i v (.inl w),h.lower,
      fun i v w => h.wei i v (.inl w),fun i v w => h.qi i v (.inl w),
      fun i v w => h.ying i v (.inl w),fun i v w => h.blood i v (.inl w)⟩,?_⟩
    intro u
    rcases q with _|(_|_|_|_)
    · exact h.middle t u (.inr ⟨rfl,rfl⟩)
    · exact h.wei t u (.inr ⟨rfl,rfl⟩)
    · exact h.qi t u (.inr ⟨rfl,rfl⟩)
    · exact h.ying t u (.inr ⟨rfl,rfl⟩)
    · exact h.blood t u (.inr ⟨rfl,rfl⟩)
  · rintro ⟨h,k⟩
    refine ⟨h.upper,?_,h.lower,?_,?_,?_,?_⟩
    · rintro i v (w|⟨rfl,rfl⟩)
      · exact h.middle i v w
      · exact k v
    · rintro i v (w|⟨rfl,rfl⟩)
      · exact h.wei i v w
      · exact k v
    · rintro i v (w|⟨rfl,rfl⟩)
      · exact h.qi i v w
      · exact k v
    · rintro i v (w|⟨rfl,rfl⟩)
      · exact h.ying i v w
      · exact k v
    · rintro i v (w|⟨rfl,rfl⟩)
      · exact h.blood i v w
      · exact k v

def gap (x : Chart) (t : Nat) (q : Option Defence.Query) :=
  let u := withDenial x.absent t q
  let b := ceiling x.conditions u
  Capacity x.conditions u ∧ Meets (priorSlots x) (places b) (layers b)

theorem gap_iff (x : Chart) (t : Nat) (q : Option Defence.Query) :
    gap x t q ↔ ∃ p, Prior x p ∧ ¬atTime p t q := by
  unfold gap
  dsimp only
  rw [← window_iff]
  constructor
  · rintro ⟨p,h,k,u,v⟩
    have l := (denial_iff _ _ _ _).mp u
    exact ⟨p,⟨h,k,l.1,v⟩,l.2⟩
  · rintro ⟨p,⟨h,k,u,v⟩,z⟩
    exact ⟨p,h,k,(denial_iff _ _ _ _).mpr ⟨u,z⟩,v⟩

def Preserves (r : Reading) (x : Chart) :=
  let b := ceiling x.conditions x.absent
  Avoids (skip r x) (places b) (layers b) ∧
    ∀ t q, slot (want r x (low x) (floatBase x)) t q → ¬gap x t q

/-- 查新否定只需原域最大史。查新肯定只需反加该项的否定并重算一次最大史。 -/
theorem full_course_iff {r : Reading} {x : Chart} (live : Possible (Joint r x)) :
    ExactProjection (Prior x) (Joint r x) (fun b => b.course.base) ↔ Preserves r x := by
  constructor
  · intro all
    obtain ⟨b,h⟩ := live
    obtain ⟨c,k⟩ := greatest x.conditions x.absent h.epidemic.common h.fixed h.absent
    have j := ceiling_ok _ _ c
    have u : Prior x (ceiling x.conditions x.absent) :=
      ⟨j.1,rfl,j.2,k.transfer (prior_of_joint h).2.2.2⟩
    refine ⟨((process_iff _ _ _).mp ((all _).mp u)).2.within,?_⟩
    intro t q y z
    obtain ⟨p,v,w⟩ := (gap_iff _ _ _).mp z
    have d := ((process_iff _ _ _).mp ((all _).mp v)).2.reported
    apply w
    rcases q with _|(_|_|_|_)
    · exact d.middle t y
    · exact d.wei t y
    · exact d.qi t y
    · exact d.ying t y
    · exact d.blood t y
  · rintro ⟨l,k⟩ p
    constructor
    · intro h
      have u := (greatest _ _ h.1 h.2.1 h.2.2.1).2
      have know (t : Nat) (q : Option Defence.Query)
          (y : slot (want r x (low x) (floatBase x)) t q) : atTime p t q :=
        Classical.byContradiction (fun z => k t q y ((gap_iff _ _ _).mpr ⟨p,h,z⟩))
      have c := h.2.2.2
      apply (process_iff _ _ _).mpr
      exact ⟨h.1,((possible_iff _ _).mp live).1,h.2.1,
        ⟨fun t m => l.upper t (m.imp (u.lung t) (u.sac t)),
          fun t m => l.middle t (u.stomach t m),
          fun t m => l.lower t (m.imp (u.damp t) (u.stasis t)),
          fun t m => l.wei t (u.layer t .wei m),fun t m => l.qi t (u.layer t .qi m),
          fun t m => l.ying t (u.layer t .ying m),fun t m => l.blood t (u.layer t .blood m)⟩,
        ⟨c.upper,fun t => know t none,c.lower,fun t => know t (some .wei),
          fun t => know t (some .qi),fun t => know t (some .ying),
          fun t => know t (some .blood)⟩⟩
    · rintro ⟨b,h,rfl⟩
      exact prior_of_joint h

theorem conservative {r : Reading} {x : Chart} (live : Possible (Joint r x))
    (keep : Preserves r x) (claim : Process → Prop) :
    Forced (Prior x) claim ↔ Forced (Joint r x) (fun b => claim b.course.base) :=
  projection_forced ((full_course_iff live).mpr keep) claim

theorem lost_history (r : Bool) (n : Prop) (g : Nat) (v : TongueScope.Return) :
    let x := sample true g v
    let l := trial r n
    Possible (Joint l x) ∧ ¬Preserves l x ∧
      ∃ p, Prior x p ∧ p.stomach 2 ∧ ¬∃ b, Joint l x b ∧ b.course.base = p := by
  let x := sample true g v
  let l := trial r n
  let p := sparse x (high x) False False
  have c := class_bounds (label_floor true g v).1
  have h : Prior x p := by
    refine ⟨sparse_ok c.2.1 _ _,rfl,⟨fun _ _ => id,fun _ _ => id,fun _ _ => id,
      fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id⟩,
      ⟨fun _ h => False.elim h,?_,fun _ h => False.elim h,fun _ h => False.elim h,
        fun _ h => False.elim h,fun _ h => False.elim h,fun _ h => False.elim h⟩⟩
    rintro t (z|w)
    · exact False.elim z
    · exact .inl (((label_floor true g v).2 t).mp w)
  have m : p.stomach 2 :=
    .inr (.inr (.inr ⟨by decide,by decide,fun z => Bool.noConfusion z,fun _ => by decide⟩))
  have no : ¬∃ b, Joint l x b ∧ b.course.base = p :=
    fun z => ((process_iff _ _ _).mp z).2.within.middle 2 m (.inr ⟨rfl,rfl⟩)
  have live := sample_live r n true g v
  exact ⟨live,fun u => no ((((full_course_iff live).mpr u) p).mp h),p,h,m,no⟩


/-- 把跨体系已强制的限制公开给原病程时，原病程可全部恢复。
    另行证明加入这组限制不再删去任何联合模型。 -/
def disclosed (e : Bool) (g : Nat) (v : TongueScope.Return) : Chart :=
  {sample e g v with
    present := { qi := (· = 2), ying := (· = 2) }
    absent := { middle := fun t => e ∧ (t = 1 ∨ t = 2) } }

theorem same_joint (r : Bool) (n : Prop) (e : Bool) (g : Nat)
    (v : TongueScope.Return) (b : World) :
    Joint (trial r n) (disclosed e g v) b ↔ Joint (trial r n) (sample e g v) b := by
  constructor
  · intro h
    exact {h with
      present := ⟨fun _ p => False.elim p,fun _ p => False.elim p,fun _ p => False.elim p,
        fun _ p => False.elim p,fun _ p => False.elim p,fun _ p => False.elim p,
        fun _ p => False.elim p⟩
      absent := ⟨fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,
        fun _ _ => id,fun _ _ => id,fun _ _ => id⟩ }
  · intro h
    have d := mixed_layers h
    exact {h with
      present := ⟨fun _ p => False.elim p,fun _ p => False.elim p,fun _ p => False.elim p,
        fun _ p => False.elim p,fun t p => (show t = 2 from p).symm ▸ d.2,
        fun t p => (show t = 2 from p).symm ▸ d.1,fun _ p => False.elim p⟩
      absent := ⟨fun _ _ => id,
        fun t m k => (Epidemic.project h.epidemic).before t rfl
          ((location_sample _ _ _ _).1.mpr k) m,
        fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id⟩ }

theorem disclosed_full (r : Bool) (n : Prop) (e : Bool) (g : Nat)
    (v : TongueScope.Return) :
    let x := disclosed e g v
    let l := trial r n
    Possible (Joint l x) ∧ ExactProjection (Prior x) (Joint l x) (fun b => b.course.base) := by
  let x := disclosed e g v
  let l := trial r n
  obtain ⟨b,u⟩ := sample_live r n e g v
  have h := (same_joint _ _ _ _ _ _).mpr u
  have a := minimal_test h
  refine ⟨⟨b,h⟩,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨c,k,d,w⟩
    apply (process_iff _ _ _).mpr
    refine ⟨c,a.localOk,k,⟨d.upper,?_,d.lower,d.wei,d.qi,d.ying,?_⟩,
      ⟨w.upper,?_,w.lower,?_,?_,?_,?_⟩⟩
    · exact fun t m z => d.middle t m
        (z.elim id (fun a => (location_sample e g v t).1.mp a.2))
    · rintro t b (z|⟨q,_⟩)
      · exact z
      · simp [disclosed,sample] at q
    · rintro t (z|z|⟨_,z|z⟩)
      · exact w.middle t (.inl z)
      · exact w.middle t (.inr z)
      · exact False.elim ((location_sample e g v t).2.2.1 z)
      · exact False.elim ((pulse_floor r n e g v).2.1
          ((ret_sample e g v _ _).mp z).2.2)
    · rintro t (z|⟨q,_⟩)
      · exact w.wei t z
      · have j : t = 0 := by simpa [disclosed,sample] using q
        exact ⟨j,j.symm ▸ c.onset⟩
    · rintro t (z|⟨q,_⟩)
      · exact w.qi t z
      · exact w.qi t (show t = 2 by simpa [disclosed,sample] using q)
    · rintro t (z|⟨q,_⟩|⟨_,z⟩)
      · exact w.ying t z
      · exact w.ying t (show t = 2 by simpa [disclosed,sample] using q)
      · exact False.elim ((location_sample e g v t).2.2.2.1 r n z)
    · rintro t (z|⟨q,_⟩)
      · exact w.blood t z
      · simp [disclosed,sample] at q
  · rintro ⟨m,j,rfl⟩
    exact prior_of_joint j




/-- 旧疫论整模型可在联合域外，即使原有的胃位、脉候、恶寒、全部三焦史不动。
    删去时点2的肺事件，心包仍使上焦成立，气分来路却断了。 -/
theorem lost_epidemic (r : Bool) (n : Prop) (g : Nat) (v : TongueScope.Return) :
    let x := sample true g v
    let l := trial r n
    ∃ b, Joint l x b ∧
      let p := {b.course with base := omitLung b.course.base 2}
      Epidemic.Valid l.outbreak (source x) p ∧ places p.base = places b.course.base ∧
      ¬(layers p.base).qi 2 ∧ ¬∃ c, Joint l x c ∧ c.course = p := by
  obtain ⟨b,h⟩ := sample_live r n true g v
  have a := h.epidemic
  have k := (identifiable r n g v).1.2 b h
  have sac : b.course.base.sac 2 := k.2.1
  have eq : (fun t => (b.course.base.lung t ∧ t ≠ 2) ∨ b.course.base.sac t) =
      (fun t => b.course.base.lung t ∨ b.course.base.sac t) := by
    funext t
    apply propext
    by_cases e : t = 2
    · subst t
      exact ⟨fun _ => .inr sac,fun _ => .inr sac⟩
    exact ⟨fun g => g.imp And.left id,fun g => g.imp (fun x => ⟨x,e⟩) id⟩
  refine ⟨b,h,⟨remove_ok a.common (by decide) (fun _ => sac),a.residence,a.time,a.incubation,
    a.distinction,a.pulse,a.taiyang,a.sand,a.tongue,a.gastricBridge,a.yingBridge,a.middle⟩,
    ?_,?_,?_⟩
  · simp only [places,omitLung,eq]
  · rintro (⟨_,_,z⟩|m|d)
    · exact z rfl
    · exact k.2.2.2.1 m
    · exact k.2.2.2.2 (.inl d)
  · rintro ⟨c,j,e⟩
    have g := ((identifiable r n _ _).1.2 c j).1
    rw [e] at g
    exact g.2 rfl

/-- 这份样例的卫、气、营对齐处已有分层本家的肯定支持。
    其余分层答复可以任取局部允许的值，同时保留所有其他联合判断。 -/
theorem sample_stages (r : Bool) (n : Prop) (e : Bool) (g : Nat) (v : TongueScope.Return)
    (b : World) (h : Joint (trial r n) (sample e g v) b) (d : Judgments) :
    Joint (trial r n) (sample e g v) {b with stage := d} ↔
    localStages (trial r n) (sample e g v) d := by
  constructor
  · exact fun k => k.defence
  · intro l
    refine {h with defence := l,read := ?_}
    intro t q y
    have z : (signs (trial r n) (sample e g v) t).positive q := by
      rcases y with ⟨(rfl : t = 0),rfl⟩|⟨(rfl : t = 2),rfl|rfl⟩ <;> rfl
    exact ⟨fun _ => (h.read _ _ y).mp ((h.defence t).1 q z),fun _ => (l t).1 _ z⟩

def conditioned (r : Bool) (n s u : Prop) (e : Bool) (g : Nat) (v : TongueScope.Return)
    (b : World) :=
  let x := sample e g v
  Joint (trial r n) x b ∧
    AfterReading s u b.course.base (Classification.wu (x.exam 3))
      (x.taken 3 4 ∧ x.noSweat 4 ∧ b.course.floatingPulse 4)

/-- 消掉两次胃位和整个许可集，得到两条作用于不同诊次的障碍。
    在本例，首条注的无肺证试设不会减少分类和浮脉的可行组合。 -/
theorem conditioned_iff (r : Bool) (n s u : Prop) (e : Bool) (g : Nat)
    (v : TongueScope.Return) (a : Diagnoses) (f : Times) :
    let x := sample e g v
    let l := trial r n
    (∃ b, conditioned r n s u e g v b ∧ b.label = a ∧ b.course.floatingPulse = f) ↔
    ClassOK x a ∧ PulseOK l x f ∧ (e → ¬a 1 .w ∧ ¬a 2 .w) ∧
    ¬(s ∧ f 4 ∧ a 4 .w) ∧
    ¬(gapOK g ∧ f 4 ∧ a 5 .w ∧ n ∧ TongueScope.ban r v) := by
  constructor
  · rintro ⟨b,⟨h,k⟩,rfl,rfl⟩
    have z := (sample_iff _ _ _ _ _ _ _).mp ⟨b,h,rfl,rfl⟩
    exact ⟨z.1,z.2.1,z.2.2.1,fun c => k.1 c.1 ⟨⟨rfl,rfl⟩,rfl,c.2.1⟩
      (((visit_iff _ _ _).mp (h.classifies 4)).2.2 c.2.2),z.2.2.2⟩
  · rintro ⟨c,p,q,z,ban⟩
    have d : Possible (TongueScope.Realizes (gapOK g ∧ f 4) (gapOK g ∧ f 4 ∧ n)
        (gapOK g ∧ a 5 .w ∧ TongueScope.ban r v)) :=
      (TongueScope.realization_iff _ _ _).mpr (fun h =>
        ban ⟨h.1.1,h.1.2.1,h.2.2.1,h.1.2.2,h.2.2.2⟩)
    obtain ⟨m,j⟩ := d
    obtain ⟨b,h,aa,ff,_,_,_,k⟩ :=
      (complete_sample r n s u e g v a f (a 4 .w) True m).mpr
        ⟨c,p,q,id,fun v t w => z ⟨v,t,w⟩,fun _ => trivial,j⟩
    subst f
    exact ⟨b,⟨h,k⟩,aa,rfl⟩

theorem conditioned_full (r : Bool) (n s u : Prop) (g : Nat) (v : TongueScope.Return) :
    let x := sample false g v
    let ok := conditioned r n s u false g v
    let pul := PulseOK (trial r n) x
    (∀ a, ClassOK x a → ∃ b, ok b ∧ b.label = a) ∧
    (∀ f, pul f → ∃ b, ok b ∧ b.course.floatingPulse = f) ∧
    ((∀ a f, ClassOK x a → pul f → ∃ b, ok b ∧ b.label = a ∧ b.course.floatingPulse = f) ↔
      ¬s ∧ ¬(gapOK g ∧ n ∧ TongueScope.ban r v)) := by
  let x := sample false g v
  have h := label_floor false g v
  have k := pulse_floor r n false g v
  have e := conditioned_iff r n s u false g v
  refine ⟨?_,?_,?_⟩
  · intro a d
    obtain ⟨b,z,j,_⟩ := (e _ _).mpr ⟨d,k.1,fun p => False.elim (Bool.noConfusion p),
      fun p => k.2.1 p.2.1,fun p => k.2.1 p.2.1⟩
    exact ⟨b,z,j⟩
  · intro f d
    obtain ⟨b,z,_,j⟩ := (e _ _).mpr ⟨h.1,d,fun p => False.elim (Bool.noConfusion p),
      fun p => (by decide : 4 ≠ 3) ((h.2 4).mp p.2.2),
      fun p => (by decide : 5 ≠ 3) ((h.2 5).mp p.2.2.1)⟩
    exact ⟨b,z,j⟩
  · constructor
    · intro all
      have i := (e _ _).mp (all _ _ (class_bounds h.1).2.1 ⟨k.1.2,fun _ => id⟩)
      have four : high x 4 .w := ⟨fun k => Bool.noConfusion k,fun _ => by decide⟩
      have five : high x 5 .w := ⟨fun k => Bool.noConfusion k,fun _ => by decide⟩
      exact ⟨fun y => i.2.2.2.1 ⟨y,k.2.2,four⟩,
        fun y => i.2.2.2.2 ⟨y.1,k.2.2,five,y.2⟩⟩
    · exact fun y a f c p => (e _ _).mpr
        ⟨c,p,fun p => False.elim (Bool.noConfusion p),fun k => y.1 k.1,fun k => y.2 ⟨k.1,k.2.2.2⟩⟩




/-! 《温热经纬》卷三所载外感篇第五章的大腹与老黄支。
    有地之黄、章中所辨实结及本次同法适用另予明证。十六难的按诊转用单独开关。 -/
def abdominal (x : Chart) (scope root direct : Times) (press final : Prop) (t : Nat) :=
  scope t ∧ root t ∧ (x.exam t).yellowCoat ∧
  (direct t ∨ (press ∧ (x.exam t).pressureAbove)) ∧ final

def Supplement (r : Reading) (x : Chart) (positive : Times) (b : World) :=
  Joint r x b ∧ ∀ t, positive t → ∃ i, b.permit t i

/-- 一般下法肯定可以接到原联合模型时，分类、脉候、分层、病位及旧有许可均可保留。 -/
theorem supplement_iff {r : Reading} {x : Chart} {b : World} (h : Joint r x b)
    (positive : Times) :
    (∃ c, Supplement r x positive c ∧ c.course = b.course ∧ c.label = b.label ∧
       c.stage = b.stage ∧ ∀ t, Included (b.permit t) (c.permit t)) ↔
    ∀ t, positive t → ¬(request r x b.label b.course.floatingPulse t).noDown := by
  constructor
  · rintro ⟨c,⟨k,u⟩,_⟩ t y no
    obtain ⟨i,v⟩ := u t y
    exact (k.down t).2 no i v
  · intro ok
    let m : Measures := fun t i => b.permit t i ∨ (i = false ∧ positive t)
    have g (t : Nat) : (request r x b.label b.course.floatingPulse t).Fits (m t) := by
      have k := h.down t
      refine ⟨⟨?_,fun v => .inl (k.1.2.1 v),?_⟩,?_⟩
      · intro v
        obtain ⟨i,y⟩ := k.1.1 v
        exact ⟨i,.inl y⟩
      · rintro no (y|⟨a,_⟩)
        · exact k.1.2.2 no y
        · exact Bool.noConfusion a
      · exact fun n i v => v.elim (k.2 n i) (fun y => ok t y.2 n)
    exact ⟨{b with permit := m},⟨{h with down := g},fun _ z => ⟨false,.inr ⟨rfl,z⟩⟩⟩,
      rfl,rfl,rfl,fun _ _ => Or.inl⟩

/-- 仅替换第3诊脉支。施下仍是另给的实际经过，不能反推已经获得许可。 -/
def floated : Chart :=
  {sample true 2 ⟨false,false⟩ with first := fun t => if t = 3 then some false else none}

theorem floated_live : Possible (Joint (trial false False) floated) := by
  let x := sample true 2 ⟨false,false⟩
  let l := trial false False
  have old := (possible_iff _ _).mp (sample_live false False true 2 ⟨false,false⟩)
  have u := old.1
  have k := old.2.2
  have ne (t : Nat) : floated.first t ≠ some true := by simp [floated]
  have miss (t : Nat) : ¬returned floated (floatBase floated) t :=
    fun ⟨i,_,_,_,a,_⟩ => ne i a
  have empty (t : Nat) : ¬(source floated t).drySand :=
    (location_sample true 2 ⟨false,false⟩ t).2.2.1
  apply (possible_iff _ _).mpr
  refine ⟨⟨u.clock,u.ordered,u.onset,u.time,u.exam,u.support,u.named,u.aversion,fun _ => id,
      ?_,u.tongue,fun t _ v => v.elim (empty t) (miss t),?_⟩,old.2.1,
    ⟨k.upper,?_,k.lower,k.wei,k.qi,k.ying,k.blood⟩⟩
  · rintro t (v|z|y)
    · exact False.elim v
    · exact False.elim ((location_sample true 2 ⟨false,false⟩ t).2.1 z)
    · have h : t = 3 := by simpa [floated] using y
      subst t
      simp [floatCap,deepAt,source,floated,sample,trial]
  · intro t
    have a : ¬(request l floated (low floated) (floatBase floated) t).anyDown := by
      simp [request,firstRule,l,trial,TongueScope.three,ne t,miss t]
    have d : ¬(request l floated (low floated) (floatBase floated) t).cheng := by
      simp [request,l,trial,ne t]
    exact ⟨fun h => d h.1,fun h => h.1.elim a d⟩
  · rintro t (a|w|⟨_,s|z⟩)
    · exact False.elim a
    · exact k.middle t (.inr (.inl w))
    · exact False.elim (empty t s)
    · exact False.elim (miss t z)

/-- 同次存在三系肯定与浮脉禁下。配上外感篇该支时，报大腹满胀痛和借用心例按诊
    是两条不同的来路。撤掉借用只切断后一条。 -/
theorem pressure_boundary (scope root direct press final : Prop) :
    let x := floated
    let l := trial false False
    let here := fun s : Prop => fun t : Nat => t = 3 ∧ s
    let more := abdominal x (here scope) (here root) (here direct) press final
    Forced (Joint l x) (fun b => b.label 3 .j ∧ b.label 3 .w ∧ b.label 3 .h ∧
      b.course.floatingPulse 3 ∧ ∀ i, ¬b.permit 3 i) ∧
    (Possible (Supplement l x more) ↔ ¬(scope ∧ root ∧ (direct ∨ press) ∧ final)) := by
  have no (b : World) (h : Joint (trial false False) floated b) :
      (request (trial false False) floated b.label b.course.floatingPulse 3).noDown :=
    ⟨rfl,.inl rfl⟩
  refine ⟨⟨floated_live,?_⟩,?_⟩
  · intro b h
    have a := Classification.joint_forced.2.2 (b.label 3)
      (((visit_iff _ _ _).mp (h.classifies 3)).2.1)
    exact ⟨a.1,a.2.1,a.2.2,h.floats 3 (.inr rfl),(h.down 3).2 (no b h)⟩
  · constructor
    · rintro ⟨b,h,p⟩ ⟨s,k,g,f⟩
      obtain ⟨i,v⟩ := p 3 ⟨⟨rfl,s⟩,⟨rfl,k⟩,rfl,
        g.imp (fun a => ⟨rfl,a⟩) (fun u => ⟨u,rfl⟩),f⟩
      exact (h.down 3).2 (no b h) i v
    · intro ok
      obtain ⟨b,h⟩ := floated_live
      let here := fun s : Prop => fun t : Nat => t = 3 ∧ s
      let g := abdominal floated (here scope) (here root) (here direct) press final
      have k : ∀ t, g t → ¬(request (trial false False) floated b.label
          b.course.floatingPulse t).noDown :=
        fun _ y _ => ok ⟨y.1.2,y.2.1.2,y.2.2.2.1.imp And.right And.left,y.2.2.2.2⟩
      obtain ⟨c,v,_⟩ := (supplement_iff h g).mpr k
      exact ⟨c,v⟩




/-! 成无己在禁汗处明引十六难心例，禁下处再释为心之动。
    先把脐上两项观察送进既有条文，禁汗与禁下各问原动作。 -/
def motion (e : Classification.Exam) := e.movementAbove && e.pressureAbove

def motionGate (e : Classification.Exam) : SHCore.Supply := fun _ _ => motion e

theorem movement_sources :
    SH15.readings[5].line = 1347 ∧ SH15.readings[5].groups = [["动气在上"]] ∧
    SH15.readings[5].claim = "不可发汗" ∧
    SH20.readings[6].line = 1388 ∧ SH20.readings[6].groups = [["动气在上"]] ∧
    SH20.readings[6].claim = "不可下" ∧
    (∀ e, SHCore.fires SH15.readings[5] (motionGate e) = motion e ∧
      SHCore.fires SH20.readings[6] (motionGate e) = motion e) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro e
  change ((motion e || false) && true) = motion e ∧ ((motion e || false) && true) = motion e
  simp

theorem heart_evidence {e : Classification.Exam} (ok : Classification.Allowed e)
    (h : Classification.Yes e .h) : motion e := by
  have m := (Classification.exact_bounds e ok .h).1.mp h
  change Classification.heart e true = true at m
  simp [Classification.heart] at m
  simp [motion]
  grind

theorem label_does_not_supply_motion :
    ∃ e a, Classification.Allowed e ∧ (Classification.support e).Fits a ∧
      a .h ∧ ¬motion e := by
  let e := {Classification.joint with movementAbove := false}
  refine ⟨e,fun _ => True,?_,⟨fun _ _ => trivial,?_⟩,trivial,by decide +revert⟩
  · unfold Classification.Allowed Classification.FaceLink Classification.Context
    decide +revert
  · intro q z
    cases q <;> exact Bool.noConfusion z

/-- 此处只用禁下原条。sameSign 指同法按诊并采信成注所指的脐上动气，
    sameBranch 表示禁汗、禁下两条所称动气同义。范围和决定、动作仍需另给。 -/
def movementBan (e : Classification.Exam) (sameSign sameBranch scope decision method : Prop) :=
  sameSign ∧ sameBranch ∧ scope ∧ decision ∧ method ∧
    SHCore.fires SH20.readings[6] (motionGate e)

def variant (settle scope fast : Prop) : Reading :=
  {trial false False with settleDeep := settle, banScope := scope, rapid := fast}

def deepCase := sample true 2 ⟨false,false⟩

theorem deep_rules (settle scope fast : Prop) (a : Diagnoses) (f : Times) (t : Nat) :
    let p := request (variant settle scope fast) deepCase a f t
    (p.anyDown ↔ (t = 3 ∧ settle) ∨ (t = 5 ∧ f 4)) ∧
    (p.cheng ↔ t = 3 ∧ settle) ∧
    (p.noCheng ↔ t = 5 ∧ a 5 .w) ∧
    (p.noDown ↔ t = 3 ∧ scope ∧ fast) := by
  have y := (branch_sample false False true 2 ⟨false,false⟩ a f t).2.2.1
  have u := (class_sample true 2 ⟨false,false⟩ t).2.2
  refine ⟨?_,?_,?_,?_⟩
  · simp only [request,deepCase,u,ret_sample]
    by_cases e : t = 3 <;> simp [firstRule,variant,trial,TongueScope.three,sample,e,gapOK]
  · simp only [request,deepCase,u]
    by_cases e : t = 3 <;> simp [variant,trial,sample,e]
  · simpa [gapOK,TongueScope.ban] using y
  · simp only [request,deepCase,u]
    by_cases e : t = 3 <;> simp [firstRule,variant,trial,TongueScope.three,sample,e]

/-- 同一条六诊历史，保留复诊阳明温病和下后脉浮。时点 3 的肯定来源有两条，
    禁令也有两条。不改变余下所有时点的原许可集就可取得充分性。 -/
theorem two_routes (settle scope fast leaf motionRule : Prop)
    (b : World) (h : Joint (trial false False) deepCase b) :
    (∃ z, Joint (variant settle scope fast) deepCase z ∧ z.label = b.label ∧
      z.stage = b.stage ∧ z.course = b.course ∧ (∀ t, t ≠ 3 → z.permit t = b.permit t) ∧
      (leaf → ∃ i, z.permit 3 i) ∧ (motionRule → ∀ i, ¬z.permit 3 i)) ↔
    ¬((settle ∨ leaf) ∧ ((scope ∧ fast) ∨ motionRule)) := by
  constructor
  · rintro ⟨z,k,_,_,_,_,yes,no⟩ ⟨pos,neg⟩
    have m := deep_rules settle scope fast z.label z.course.floatingPulse 3
    have y := pos.elim (fun u => (k.down 3).1.1 (m.1.mpr (.inl ⟨rfl,u⟩))) yes
    obtain ⟨i,p⟩ := y
    exact neg.elim (fun u => (k.down 3).2 (m.2.2.2.mpr ⟨rfl,u⟩) i p)
      (fun u => no u i p)
  · intro ok
    let d : Measures := fun t i => if t = 3 then (if i then settle else leaf) else b.permit t i
    have fit (t : Nat) :
        (request (variant settle scope fast) deepCase b.label b.course.floatingPulse t).Fits (d t) := by
      have j := deep_rules settle scope fast b.label b.course.floatingPulse t
      have old := deep_rules True False True b.label b.course.floatingPulse t
      have atOld : (request (variant True False True) deepCase b.label b.course.floatingPulse t).Fits
          (b.permit t) := h.down t
      simp only [Request.Fits,TongueScope.Realizes,j.1,j.2.1,j.2.2.1,j.2.2.2,d]
      by_cases e : t = 3
      · subst t
        simp only [Nat.reduceEqDiff,false_and,or_false,true_and,if_true,false_implies,and_true]
        refine ⟨⟨fun s => ⟨true,s⟩,id⟩,?_⟩
        rintro k (_|_) y
        · exact ok ⟨.inr y,.inl k⟩
        · exact ok ⟨.inl y,.inl k⟩
      · simp [e]
        simpa [Request.Fits,TongueScope.Realizes,old.1,old.2.1,old.2.2.1,old.2.2.2,e] using atOld
    refine ⟨{b with permit := d},?_,rfl,rfl,rfl,fun t ne => by simp [d,ne],
      fun k => ⟨false,k⟩,?_⟩
    · exact ⟨h.epidemic,h.clock,h.ordered,h.onset,h.fixed,h.present,h.absent,h.classifies,
        h.known,h.chills,h.floats,h.deep,h.defence,h.read,h.gastric,fit⟩
    · rintro p (_|_) y
      · exact ok ⟨.inr y,.inr p⟩
      · exact ok ⟨.inl y,.inr p⟩

theorem cheng_boundary (settle scope fast sameSign sameBranch applies decision method
    context root direct pressure final : Prop) :
    let e := deepCase.exam 3
    let plus := abdominal deepCase (fun _ => context) (fun _ => root)
      (fun _ => direct) pressure final 3
    let minus := movementBan e sameSign sameBranch applies decision method
    (∃ b, Joint (variant settle scope fast) deepCase b ∧ b.label 5 .w ∧
      b.course.floatingPulse 4 ∧ b.permit 5 false ∧ ¬b.permit 5 true ∧
      (plus → ∃ i, b.permit 3 i) ∧ (minus → ∀ i, ¬b.permit 3 i)) ↔
    ¬((settle ∨ (context ∧ root ∧ (direct ∨ pressure) ∧ final)) ∧
      ((scope ∧ fast) ∨ (sameSign ∧ sameBranch ∧ applies ∧ decision ∧ method))) := by
  let plus := abdominal deepCase (fun _ => context) (fun _ => root)
    (fun _ => direct) pressure final 3
  let minus := movementBan (deepCase.exam 3) sameSign sameBranch applies decision method
  have add : plus ↔ context ∧ root ∧ (direct ∨ pressure) ∧ final := by
    simp [plus,abdominal,deepCase,sample,Classification.joint]
  have sub : minus ↔ sameSign ∧ sameBranch ∧ applies ∧ decision ∧ method := by
    have z : SHCore.fires SH20.readings[6] (motionGate (deepCase.exam 3)) = true := by decide
    simp [minus,movementBan,z]
  rw [← add,← sub]
  constructor
  · rintro ⟨b,h,_,_,_,_,yes,no⟩ ⟨pos,neg⟩
    have m := deep_rules settle scope fast b.label b.course.floatingPulse 3
    obtain ⟨i,p⟩ := pos.elim (fun u => (h.down 3).1.1 (m.1.mpr (.inl ⟨rfl,u⟩))) yes
    exact neg.elim (fun u => (h.down 3).2 (m.2.2.2.mpr ⟨rfl,u⟩) i p)
      (fun u => no u i p)
  · intro ok
    obtain ⟨b,h,w,f⟩ := overlaid_live false true 2 ⟨false,false⟩
    have z := other_required h (.inl rfl) f w (.inr rfl)
    obtain ⟨c,v,a,_,p,q,d,y⟩ := (two_routes settle scope fast plus minus b h).mpr ok
    have u := q 5 (by decide)
    exact ⟨c,v,a.symm ▸ w,p.symm ▸ f,u.symm ▸ z.1,u.symm ▸ z.2.1,d,y⟩

end MedicalHarness.Unified.WarmSynthesis

