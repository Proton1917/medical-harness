import MedicalHarness.Unified.WarmCourse
import MedicalHarness.Studies.WB02A
import MedicalHarness.Studies.SH05A

/-! 吴有性《温疫论》与叶、吴、仲景。给定同一次温疫发作，保留初受、伏处、
    浮越和传胃的区别。共用判据只适用已约定对应的事件，未据方药反推病位。 -/
namespace MedicalHarness.Unified.Epidemic
open WarmCourse MedicalHarness.Studies MedicalHarness.Studies.WBCore

/-- 每诊各项仅代表已有证据。舌本与四边分开。湿温等排除沿用卷二第1条的原路径。
    太阳病指第1条提纲的适用事件，非吴有性浮越太阳。 -/
structure Note where
  dayTwoThree : Bool := false
  firstColdThenHot : Bool := false
  feverDayNight : Bool := false
  worseLate : Bool := false
  headBodyAche : Bool := false
  rapidMiddlePulse : Bool := false
  powder : Bool := false
  slippery : Bool := false
  purpleRim : Bool := false
  purpleBody : Bool := false
  drySand : Bool := false
  taiyang : Bool := false
  wu : List String := []

/-- 读法在整段病程内固定。章注只在另给舌本及所举湿疫语境时用。
    位置和分层的反向对应只在两边确实同问的限定分支内使用。 -/
structure Choice where
  stomachBridge : Bool := true
  yingBridge : Bool := true
  zhangScope : Bool := true
  samePulse : Bool := true

def early (n : Note) :=
  n.dayTwoThree && n.firstColdThenHot && n.feverDayNight &&
  n.worseLate && n.headBodyAche && n.rapidMiddlePulse

def powderSign (n : Note) := n.powder && n.slippery && n.purpleRim

def notYet (n : Note) := early n || powderSign n

def yangming (n : Note) := matchesPath WB02A.paths[0] n.wu

def confined (c : Choice) (n : Note) :=
  c.zhangScope && powderSign n && n.purpleBody

/-- 这些谓词指原书所讨论的病机、脉候与法度。浮越与原邪的所在不共用字段。 -/
structure Course where
  base : Process
  membrane : Times
  gastric : Times
  inChannel : Times
  overflow : Times
  floatingPulse : Times
  stiffPain : Times
  aversion : Times
  forceSweat : Times
  blockedYing : Times

abbrev File := Nat → Note

/-- 吴氏初起所列脉候在本诊明给，归并六经同一次浮脉与否另由开关控制。
    第1条提纲下的当前太阳病例必有三项。 -/
structure Valid (c : Choice) (n : File) (p : Course) : Prop where
  common : Common p.base
  residence : p.membrane 0
  time : ¬(n 0).dayTwoThree
  incubation : ∀ t, notYet (n t) → p.membrane t ∧ ¬p.gastric t
  distinction : ∀ t, early (n t) → p.overflow t ∧ ¬p.inChannel t ∧ ¬p.forceSweat t
  pulse : ∀ t, c.samePulse → (n t).rapidMiddlePulse → ¬p.floatingPulse t
  taiyang : ∀ t, (n t).taiyang → p.floatingPulse t ∧ p.stiffPain t ∧ p.aversion t
  sand : ∀ t, (n t).drySand → p.gastric t
  tongue : ∀ t, confined c (n t) → p.blockedYing t
  gastricBridge : ∀ t, c.stomachBridge → (p.gastric t ↔ (places p.base).middle t)
  yingBridge : ∀ t, c.yingBridge → (p.blockedYing t ↔ (layers p.base).ying t)
  middle : ∀ t, yangming (n t) → (places p.base).middle t

/-- 消去温疫私有量后对旧病程留下的全部限制。 -/
structure Image (c : Choice) (n : File) (b : Process) : Prop where
  common : Common b
  time : ¬(n 0).dayTwoThree
  pulse : ∀ t, c.samePulse → (n t).rapidMiddlePulse → ¬(n t).taiyang
  localSite : ∀ t, notYet (n t) → ¬(n t).drySand
  inherited : ∀ t, yangming (n t) → b.stomach t
  before : ∀ t, c.stomachBridge → notYet (n t) → ¬b.stomach t
  reached : ∀ t, c.stomachBridge → (n t).drySand → b.stomach t
  inward : ∀ t, c.yingBridge → confined c (n t) → b.sac t

theorem project {c n p} (h : Valid c n p) : Image c n p.base := by
  refine ⟨h.common,h.time,fun t a b y => h.pulse t a b (h.taiyang t y).1,
    fun t i d => (h.incubation t i).2 (h.sand t d),h.middle,?_,?_,?_⟩
  · exact fun t g i m => (h.incubation t i).2 ((h.gastricBridge t g).mpr m)
  · exact fun t g d => (h.gastricBridge t g).mp (h.sand t d)
  · exact fun t g d => (h.yingBridge t g).mp (h.tongue t d)

/-- 取一套固定的扩充。未知项在此选择的值不是医学上的默认阴性。 -/
def lift (c : Choice) (n : File) (b : Process) : Course where
  base := b
  membrane t := t = 0 ∨ notYet (n t)
  gastric t := (n t).drySand ∨ (c.stomachBridge ∧ b.stomach t)
  inChannel _ := False
  overflow t := early (n t)
  floatingPulse t := (n t).taiyang
  stiffPain t := (n t).taiyang
  aversion t := (n t).taiyang
  forceSweat _ := False
  blockedYing t := confined c (n t) ∨ (c.yingBridge ∧ b.sac t)

theorem extend {c n b} (h : Image c n b) : Valid c n (lift c n b) := by
  refine ⟨h.common,.inl rfl,h.time,fun t i => ⟨.inr i,?_⟩,fun _ i => ⟨i,id,id⟩,h.pulse,
    fun _ y => ⟨y,y,y⟩,fun _ d => .inl d,fun _ z => .inl z,?_,?_,h.inherited⟩
  · exact fun g => g.elim (h.localSite t i) (fun k => h.before t k.1 i k.2)
  · exact fun t g => ⟨fun v => v.elim (h.reached t g) And.right,fun m => .inr ⟨g,m⟩⟩
  · exact fun t g => ⟨fun v => v.elim (h.inward t g) And.right,fun y => .inr ⟨g,y⟩⟩

theorem image_iff (c : Choice) (n : File) (b : Process) :
    (∃ p, Valid c n p ∧ p.base = b) ↔ Image c n b := by
  exact (Core.projection (Image c n) (Valid c n) Course.base (fun _ => project)
    (fun _ h => ⟨_,extend h,rfl⟩) b).symm

/-- 旧模型本身已要求吴氏卷二第1条命中时在中焦。相对此域检验是否保守。 -/
def Old (n : File) (b : Process) :=
  Common b ∧ ∀ t, yangming (n t) → b.stomach t

/-- 全部可能刻画。中焦只可始于初受之后，后来的任意时点均可另补中焦或心包。
    这两个选择可独立，故无需把原书的未记项强制定死。 -/
def sparse (m s : Times) : Process :=
  ⟨(· = 0),m,s,fun _ => False,fun _ => False,{}⟩

theorem sparse_ok {m s : Times} (a : ¬m 0) (b : ¬s 0) : Common (sparse m s) :=
  ⟨rfl,fun _ h => Nat.pos_of_ne_zero (fun e => a (e ▸ h)),
    fun _ h => Nat.pos_of_ne_zero (fun e => b (e ▸ h)),
    fun _ f => f.elim False.elim False.elim,
    ⟨fun _ _ f => f.elim,fun _ _ f => f.elim,fun _ f => f.elim,fun _ f => f.elim⟩⟩

/-- 审核全部旧模型能否延拓。加入的胃腑肯定必须已由旧资料强制，
    否定只可落在初受时刻，心包肯定与旧证据无必然联系。 -/
structure Conservative (c : Choice) (n : File) : Prop where
  time : ¬(n 0).dayTwoThree
  pulse : ∀ t, c.samePulse → (n t).rapidMiddlePulse → ¬(n t).taiyang
  localSite : ∀ t, notYet (n t) → ¬(n t).drySand
  before : ∀ t, c.stomachBridge → notYet (n t) → t = 0
  reached : ∀ t, c.stomachBridge → (n t).drySand → yangming (n t)
  inward : ∀ t, c.yingBridge → ¬confined c (n t)

theorem full_iff (c : Choice) (n : File) (start : ¬yangming (n 0)) :
    (∀ b, Old n b → ∃ p, Valid c n p ∧ p.base = b) ↔ Conservative c n := by
  simp only [image_iff]
  constructor
  · intro always
    let m : Times := fun t => yangming (n t)
    have small : Image c n (sparse m (fun _ => False)) :=
      always _ ⟨sparse_ok start id,fun _ => id⟩
    have large : Image c n (sparse (0 < ·) (fun _ => False)) :=
      always _ ⟨sparse_ok (Nat.lt_irrefl _) id,
        fun t y => Nat.pos_of_ne_zero (fun e => start (e ▸ y))⟩
    exact ⟨small.time,small.pulse,small.localSite,fun t g k =>
        Nat.eq_zero_of_not_pos (large.before t g k),
      small.reached,small.inward⟩
  · intro a b h
    exact ⟨h.1,a.time,a.pulse,a.localSite,h.2,fun t g k m =>
      Nat.ne_of_gt (h.1.entry t m) (a.before t g k),
      fun t g s => h.2 t (a.reached t g s),fun t g k => (a.inward t g k).elim⟩

/-- 初受时点不许强制中焦或营，这正是 WarmCourse 只把卫记为初受事件的代价。 -/
structure Feasible (c : Choice) (n : File) : Prop where
  time : ¬(n 0).dayTwoThree
  start : ¬yangming (n 0)
  sandStart : c.stomachBridge → ¬(n 0).drySand
  inwardStart : c.yingBridge → ¬confined c (n 0)
  pulse : ∀ t, c.samePulse → (n t).rapidMiddlePulse → ¬(n t).taiyang
  localSite : ∀ t, notYet (n t) → ¬(n t).drySand
  middle : ∀ t, c.stomachBridge → notYet (n t) → ¬yangming (n t)

theorem possible_iff (c : Choice) (n : File) : (∃ p, Valid c n p) ↔ Feasible c n := by
  have projected : Global.ExactProjection (Image c n) (Valid c n) Course.base :=
    fun b => (image_iff c n b).symm
  have existsImage := Global.projection_reachable projected (fun _ => True)
  simp only [Global.Reachable,Function.comp_apply,and_true] at existsImage
  rw [← existsImage]
  constructor
  · rintro ⟨_,a⟩
    exact ⟨a.time,fun y => Nat.lt_irrefl _ (a.common.entry 0 (a.inherited 0 y)),
      fun g s => Nat.lt_irrefl _ (a.common.entry 0 (a.reached 0 g s)),
      fun g s => Nat.lt_irrefl _ (a.common.inward 0 (a.inward 0 g s)),
      a.pulse,a.localSite,fun t g z y => a.before t g z (a.inherited t y)⟩
  · intro a
    let m : Times := fun t => yangming (n t) ∨ (c.stomachBridge ∧ (n t).drySand)
    let s : Times := fun t => c.yingBridge ∧ confined c (n t)
    have base : Common (sparse m s) :=
      sparse_ok (fun h => h.elim a.start (fun e => a.sandStart e.1 e.2))
        (fun h => a.inwardStart h.1 h.2)
    exact ⟨_,base,a.time,a.pulse,a.localSite,fun _ y => .inl y,
      fun t g i h => h.elim (a.middle t g i) (fun e => a.localSite _ i e.2),
      fun _ g d => .inr ⟨g,d⟩,fun _ g d => ⟨g,d⟩⟩

def firstSigns : Note :=
  { dayTwoThree := true, firstColdThenHot := true, feverDayNight := true,
    worseLate := true, headBodyAche := true, rapidMiddlePulse := true }

def coated : Note :=
  { firstSigns with powder := true, slippery := true, purpleRim := true, purpleBody := true }

def later : Note := { wu := WB02A.paths[0].needs }

/-- 首次外感、二三日所见、后来具足中焦证。这里序号1不是第1日。 -/
def sequence : File
  | 1 => coated
  | 2 => later
  | _ => {}

theorem sources :
    SH05A.readings[0].line = 171 ∧ SH05A.readings[0].groups = [["太阳病"]] ∧
    SH05A.readings[0].claim = "脉浮、头项强痛而恶寒" ∧
    WB02A.paths[0].line = 444 ∧ WB02A.paths[0].needs =
      ["面目俱赤","语声重浊","呼吸俱粗","大便闭","小便涩","舌苔老黄",
        "但恶热","不恶寒","日晡益甚","在本例范围"] ∧
    answers WB02A.paths[0] later.wu = ["阳明温病"] := by decide

theorem sequence_live : ∃ p, Valid {} sequence p := by
  rw [possible_iff]
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  all_goals
    intro t
    match t with
    | 0 | 1 | 2 => decide
    | _+3 => simp only [sequence]; decide

/-- 同一病程的卫初受、营内陷、暂未归胃、再传至中焦气分。
    更改章注或中焦对应时不自动保留全部判断。 -/
theorem four_views {p : Course} (h : Valid {} sequence p) :
    (layers p.base).wei 0 ∧ (places p.base).upper 0 ∧ p.membrane 1 ∧
    p.overflow 1 ∧ ¬p.inChannel 1 ∧ ¬p.floatingPulse 1 ∧ ¬p.forceSweat 1 ∧
    ¬(places p.base).middle 1 ∧ (layers p.base).ying 1 ∧
    p.gastric 2 ∧ (places p.base).middle 2 ∧ (layers p.base).qi 2 := by
  have a := h.incubation 1 (by decide)
  have b := h.distinction 1 (by decide)
  have m := h.middle 2 (by decide)
  exact ⟨⟨rfl,h.common.onset⟩,.inl h.common.onset,a.1,b.1,b.2.1,
    h.pulse 1 rfl rfl,b.2.2,(project h).before 1 rfl (by decide),
    (project h).inward 1 rfl (by decide),(h.gastricBridge 2 rfl).mpr m,m,
    (aligned p.base).stomach 2 m⟩

theorem strict_image :
    (∃ p, Valid {} sequence p) ∧
    ¬(∀ b, Old sequence b → ∃ p, Valid {} sequence p ∧ p.base = b) := by
  refine ⟨sequence_live,fun h => ?_⟩
  have c := (full_iff _ _ (by decide)).mp h
  exact Nat.one_ne_zero (c.before 1 rfl (by decide))

/-- 两种独立障碍。把经上表现还原为原邪在经，或上升为仲景第1条当前提纲，
    在有完整初起证据的病程上都不可行。 -/
theorem no_collapse {c n p} (h : Valid c n p) {t : Nat} (e : early (n t))
    (same : c.samePulse) :
    ¬(p.overflow t → p.inChannel t) ∧ ¬(p.overflow t → (n t).taiyang = true) := by
  have a := h.distinction t e
  exact ⟨fun f => a.2.1 (f a.1),fun f => (project h).pulse t same
    (Bool.and_eq_true_iff.mp e).2 (f a.1)⟩

/-- 若初受在肺与原邪留伏的部位都强行作为唯一的同一客处，
    且膜原明不在脏腑，那么任何场所编码都会相抵。 -/
theorem no_unique_guest {Site : Type} {p : Course} {c n} (h : Valid c n p)
    (guest organ : Site → Prop) (lung membrane : Site)
    (a : p.base.lung 0 → guest lung) (b : p.membrane 0 → guest membrane)
    (l : organ lung) (k : ¬organ membrane) :
    ¬(∀ x y, guest x → guest y → x = y) :=
  fun unique => k ((unique _ _ (a h.common.onset) (b h.residence)) ▸ l)

/-- 独立撤销新增桥。保留吴瑭的中焦原路径和两家病位的本家陈述。 -/
theorem detached :
    ∀ b, Old sequence b →
    ∃ p, Valid { stomachBridge := false, yingBridge := false } sequence p ∧ p.base = b := by
  obtain ⟨p,h⟩ := sequence_live
  have f := project h
  apply (full_iff _ _ (by decide)).mpr
  exact ⟨f.time,f.pulse,f.localSite,fun _ g => by contradiction,
    fun _ g => by contradiction,fun _ g => by contradiction⟩

/-- 保留中焦桥，只改变章注是否在本例生效。旧有的经证、形色和病位均不变。 -/
theorem annotation_controls (useComment : Bool) :
    let c : Choice := { zhangScope := useComment }
    (∃ p, Valid c sequence p) ∧
    ((∀ p, Valid c sequence p → (layers p.base).ying 1) ↔ useComment = true) := by
  obtain ⟨p,h⟩ := sequence_live
  have f := project h
  let c : Choice := { zhangScope := useComment }
  have initial := (possible_iff _ _).mp sequence_live
  have loc : Feasible c sequence :=
    ⟨initial.time,initial.start,initial.sandStart,
      fun _ => by cases useComment <;> simp only [c] <;> decide,
      initial.pulse,initial.localSite,initial.middle⟩
  refine ⟨(possible_iff _ _).mpr loc,?_,?_⟩
  · intro all
    cases useComment
    · let b := sparse p.base.stomach (fun _ => False)
      have a : Common b := sparse_ok (fun m => Nat.lt_irrefl _ (h.common.entry 0 m)) id
      have e : Image { zhangScope := false } sequence b :=
        ⟨a,f.time,f.pulse,f.localSite,f.inherited,f.before,f.reached,
          fun _ _ i => by simp [confined] at i⟩
      exact False.elim (all _ (extend e))
    · rfl
  · intro e q v
    exact (project v).inward 1 rfl (by simp only [e]; decide)

/-- 白砂苔的已入胃支排除“任何白苔都未入胃”。不将白苔本身解释为白砂苔。 -/
def sandCase : File
  | 1 => { drySand := true }
  | _ => {}

theorem sand_exception :
    (∃ p, Valid {} sandCase p) ∧
    ∀ p, Valid {} sandCase p → p.gastric 1 ∧ (places p.base).middle 1 := by
  refine ⟨(possible_iff _ _).mpr ?_,fun _ h =>
    ⟨h.sand 1 rfl,(project h).reached 1 rfl rfl⟩⟩
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_⟩
  all_goals
    intro t
    match t with
    | 0 | 1 => decide
    | _+2 => simp only [sandCase]; decide

/-- “桂枝汤主之”只给太阴温疫初起恶风寒的原文指征。
    强发汗禁令另问是否指同次、同种动作以及是否把指征升为最终许可。 -/
def MethodFit (earlyRule firstCold sameDecision sameMethod final : Prop)
    (allows : Prop) :=
  (earlyRule → ¬allows) ∧
  (firstCold → sameDecision → sameMethod → final → allows)

theorem method_iff (e t d m f : Prop) :
    (∃ allows, MethodFit e t d m f allows) ↔ ¬(e ∧ t ∧ d ∧ m ∧ f) := by
  constructor
  · rintro ⟨_,a,b⟩ ⟨i,j,k,l,r⟩
    exact a i (b j k l r)
  · exact fun n => ⟨t ∧ d ∧ m ∧ f,fun i y => n ⟨i,y⟩,
      fun j k l r => ⟨j,k,l,r⟩⟩

end MedicalHarness.Unified.Epidemic
