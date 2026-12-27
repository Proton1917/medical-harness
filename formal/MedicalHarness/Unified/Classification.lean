import MedicalHarness.Global.Interpretation.Regions
import MedicalHarness.Studies.SH08A
import MedicalHarness.Unified.Core

/-! 同一次观察的三种归属。沿用全局正反证据的开放模型及原有转属判据。
    以下是指定条文的限制模型。问项只索引查询，不参与生成前件。 -/
namespace MedicalHarness.Unified.Classification

open MedicalHarness.Global MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Studies.SH08A (routes)

/-- 同人同次的一个补全。历经后指第384条末段限定的复核诊次。
    心例的动气和按诊均以脐上为定点。面目俱赤与面赤先分开取证。 -/
structure Exam where
  noStool : Bool
  interiorFull : Bool
  difficult : Bool
  retchOnGrain : Bool
  afterCycle : Bool
  unhealed : Bool
  warm : Bool
  summer : Bool
  damp : Bool
  malaria : Bool
  redBoth : Bool
  thickVoice : Bool
  coarseBoth : Bool
  blocked : Bool
  scantUrine : Bool
  yellowCoat : Bool
  heatOnly : Bool
  averseCold : Bool
  lateWorse : Bool
  hypothetical : Bool
  heartPulse : Bool
  redFace : Bool
  dryMouth : Bool
  laughs : Bool
  movementAbove : Bool
  pressureAbove : Bool
  vexed : Bool
  heartPain : Bool
  palmAndRetch : Bool

/-- 第181条末句和第243条服前的两条命名途径。 -/
def zhang (e : Exam) : Bool :=
  e.noStool && e.interiorFull && e.difficult || e.retchOnGrain

def review (e : Exam) : Bool := e.afterCycle && e.unhealed

/-- 第一个问项是仲景阳明，第二个是吴氏中焦阳明温病，第三个是心例受病归心。 -/
inductive Query where
  | j | w | h

open Query

def wu (e : Exam) : Bool :=
  e.warm && !e.summer && !e.damp && !e.malaria && e.redBoth && e.thickVoice &&
  e.coarseBoth && e.blocked && e.scantUrine && e.yellowCoat && e.heatOnly &&
  !e.averseCold && e.lateWorse

/-- 复用十六难八项分法。明否须八项全无，仍保留假令、得心脉。 -/
def heart (e : Exam) (b : Bool) : Bool :=
  e.hypothetical && e.heartPulse &&
  [e.redFace, e.dryMouth, e.laughs, e.movementAbove, e.pressureAbove,
   e.vexed, e.heartPain, e.palmAndRetch].all (· == b)

def support (e : Exam) : Evidence Query where
  positive
    | j => zhang e
    | w => wu e
    | h => heart e true
  negative
    | j => review e
    | w => e.warm = false
    | h => heart e false

/-- 同次同义时，面目俱赤足以肯定面赤。温病为吴氏目标的必要类属。
    三个例外只撤去首条的肯定依据，不给负证。 -/
def FaceLink (e : Exam) : Prop := e.redBoth → e.redFace

/-- 《上焦篇》首条的从属方向。 -/
def Context (e : Exam) : Prop := (e.summer ∨ e.damp ∨ e.malaria) → e.warm

def Allowed (e : Exam) : Prop := FaceLink e ∧ Context e ∧ (zhang e → ¬review e)

theorem consistent (e : Exam) (ok : Allowed e) :
    Disjoint (support e).negative (support e).positive := by
  intro q no yes
  cases q with
  | j => exact ok.2.2 yes no
  | w =>
    change e.warm = false at no
    change wu e = true at yes
    simp [wu, no] at yes
  | h =>
    change heart e false = true at no
    change heart e true = true at yes
    simp [heart] at no yes
    exact Bool.noConfusion (no.2.1.symm.trans yes.2.1)

/-- 对齐后的允许域恰由观察要求和正反不相撞刻画。 -/
theorem possible_iff (e : Exam) :
    Possible (fun a => FaceLink e ∧ Context e ∧ (support e).Fits a) ↔ Allowed e := by
  constructor
  · rintro ⟨a,face,ctx,pos,neg⟩
    exact ⟨face,ctx,fun x n => neg j n (pos j x)⟩
  · intro ok
    obtain ⟨a,fit⟩ := (evidence_possible _).mpr (consistent e ok)
    exact ⟨a,ok.1,ok.2.1,fit⟩

abbrev Answer := Query → Prop

def Yes (e : Exam) (q : Query) := Forced (support e).Fits (fun a => a q)
def No (e : Exam) (q : Query) := Forced (support e).Fits (fun a => ¬a q)
def OpenAt (e : Exam) (q : Query) := Underdetermined (support e).Fits (fun a => a q)

/-- 上、下两个完整解同时满足其余两家的要求，故可逐问判定肯定、否定与未定。 -/
theorem exact_bounds (e : Exam) (ok : Allowed e) (q : Query) :
    (Yes e q ↔ (support e).positive q) ∧ (No e q ↔ (support e).negative q) ∧
    (OpenAt e q ↔ ¬(support e).positive q ∧ ¬(support e).negative q) := by
  obtain ⟨a,b⟩ := evidence_forced _ (consistent e ok) q
  refine ⟨a,b,⟨?_,fun p => silence _ (consistent e ok) p.1 p.2⟩⟩
  rintro ⟨⟨x,hx,t⟩,y,hy,f⟩
  exact ⟨fun p => f (hy.1 q p),fun n => hx.2 q n t⟩

/-- 任意一份部分病历按其全部补全核对。下界取遍所有相容补全足以核对
    同时肯定的一组归属，不必假定各项观察独立。 -/
theorem partial_record (record : Exam → Prop) (targets : Query → Prop) :
    Forced (fun p : Exam × Answer => record p.1 ∧ Allowed p.1 ∧ (support p.1).Fits p.2)
      (fun p => ∀ q, targets q → p.2 q) ↔
    (∃ e, record e ∧ Allowed e) ∧
      ∀ e, record e → Allowed e → ∀ q, targets q → (support e).positive q := by
  constructor
  · rintro ⟨⟨⟨e,_⟩,r,ok,_⟩,all⟩
    exact ⟨⟨e,r,ok⟩,fun x s g => all (x,(support x).positive)
      ⟨s,g,fun _ => id,consistent _ g⟩⟩
  · rintro ⟨⟨e,r,ok⟩,all⟩
    exact ⟨⟨(e,(support e).positive),r,ok,fun _ => id,consistent _ ok⟩,
      fun p fit q target => fit.2.2.1 q (all _ fit.1 fit.2.1 q target)⟩

/-- 从已有三系同诊的肯定项出发，任选一份未指定项的补全。
    面赤取自对齐后的面目俱赤。未指定项的取值只供展示见证。 -/
def joint : Exam where
  noStool := true
  interiorFull := true
  difficult := true
  retchOnGrain := false
  afterCycle := false
  unhealed := false
  warm := true
  summer := false
  damp := false
  malaria := false
  redBoth := true
  thickVoice := true
  coarseBoth := true
  blocked := true
  scantUrine := true
  yellowCoat := true
  heatOnly := true
  averseCold := false
  lateWorse := true
  hypothetical := true
  heartPulse := true
  redFace := true
  dryMouth := true
  laughs := true
  movementAbove := true
  pressureAbove := true
  vexed := true
  heartPain := true
  palmAndRetch := true

theorem joint_forced :
    Allowed joint ∧ Forced (support joint).Fits (fun a => a j ∧ a w ∧ a h) := by
  have ok : Allowed joint := by unfold Allowed FaceLink Context; decide
  exact ⟨ok,⟨_,fun _ => id,consistent _ ok⟩,fun _ fit =>
    ⟨fit.1 j rfl,fit.1 w rfl,fit.1 h rfl⟩⟩

/-- 仅改变与两家方向有关的项。其余同诊心例证据保留。 -/
def noWarm : Exam := {joint with warm := false}
def inException : Exam := {joint with damp := true}
def noInterior : Exam := {joint with interiorFull := false}
def laterReview : Exam := {noInterior with afterCycle := true, unhealed := true}

theorem opposed_and_unknown :
    (Allowed noWarm ∧ Yes noWarm j ∧ No noWarm w) ∧
    (Allowed inException ∧ Yes inException j ∧ OpenAt inException w) ∧
    (Allowed laterReview ∧ Yes laterReview w ∧ No laterReview j) ∧
    (Allowed noInterior ∧ Yes noInterior w ∧ OpenAt noInterior j) := by
  have a : Allowed noWarm := by unfold Allowed FaceLink Context; decide
  have b : Allowed inException := by unfold Allowed FaceLink Context; decide
  have c : Allowed laterReview := by unfold Allowed FaceLink Context; decide
  have d : Allowed noInterior := by unfold Allowed FaceLink Context; decide
  exact ⟨⟨a,(exact_bounds _ a j).1.mpr rfl,(exact_bounds _ a w).2.1.mpr rfl⟩,
    ⟨b,(exact_bounds _ b j).1.mpr rfl,(exact_bounds _ b w).2.2.mpr
      ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩⟩,
    ⟨c,(exact_bounds _ c w).1.mpr rfl,(exact_bounds _ c j).2.1.mpr rfl⟩,
    ⟨d,(exact_bounds _ d w).1.mpr rfl,(exact_bounds _ d j).2.2.mpr
      ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩⟩⟩

theorem same_review_conflict :
    ¬Possible (support {joint with afterCycle := true, unhealed := true}).Fits := by
  rw [evidence_possible]
  exact fun dis => dis j rfl rfl

/-! 补证问题。m 只选择肯定本支所需的文字，未选择的项不限制 e。
    例如在吴氏首条，m.damp 为假表示选取明否湿温这一项。
    失败时给出同一选择下不同补全，绝不把漏记当成相反观察。 -/

def keepJ (m e : Exam) : Prop :=
  (m.noStool → e.noStool) ∧ (m.interiorFull → e.interiorFull) ∧
  (m.difficult → e.difficult) ∧ (m.retchOnGrain → e.retchOnGrain)

def keepW (m e : Exam) : Prop :=
  (m.warm → e.warm) ∧ (m.summer = false → e.summer = false) ∧
  (m.damp = false → e.damp = false) ∧ (m.malaria = false → e.malaria = false) ∧
  (m.redBoth → e.redBoth) ∧ (m.thickVoice → e.thickVoice) ∧
  (m.coarseBoth → e.coarseBoth) ∧ (m.blocked → e.blocked) ∧
  (m.scantUrine → e.scantUrine) ∧ (m.yellowCoat → e.yellowCoat) ∧
  (m.heatOnly → e.heatOnly) ∧ (m.averseCold = false → e.averseCold = false) ∧
  (m.lateWorse → e.lateWorse)

/-- 只给来源标签，不给其判据。候选补充项中不得出现所问类属。 -/
def Restores (fromQ toQ : Query) (keep : Exam → Exam → Prop) (m : Exam) :=
  ∀ e, Allowed e → keep m e → ∀ a, (support e).Fits a → a fromQ → a toQ

def full : Exam := {joint with retchOnGrain := true}

theorem all_menus_possible (m : Exam) :
    Allowed full ∧ keepJ m full ∧ keepW m full ∧
    ∃ a, (support full).Fits a ∧ a j ∧ a w ∧ a h := by
  have ok : Allowed full := by unfold Allowed FaceLink Context; decide
  exact ⟨ok,by simp [keepJ, full, joint],by simp [keepW, full, joint],
    (support full).positive,⟨fun _ => id,consistent _ ok⟩,rfl,rfl,rfl⟩

def trialJ (m : Exam) : Exam :=
  {joint with
    noStool := m.noStool, interiorFull := m.interiorFull,
    difficult := m.difficult, retchOnGrain := m.retchOnGrain}

def trialW (m : Exam) : Exam :=
  {m with
    noStool := true, interiorFull := true, difficult := true,
    afterCycle := false, redFace := true, summer := m.warm && m.summer,
    damp := m.warm && m.damp, malaria := m.warm && m.malaria}

/-- 每个不足的选择均有反例，包括从任一极小集逐项删除。
    与 full 配对时，来源标签、已选补证的值全部相同。 -/
theorem omit_j (m : Exam) (miss : ¬zhang m) :
    Allowed (trialJ m) ∧ keepJ m (trialJ m) ∧ Yes (trialJ m) w ∧
    OpenAt (trialJ m) j := by
  have ok : Allowed (trialJ m) := by simp [Allowed, FaceLink, Context, review, trialJ, joint]
  exact ⟨ok,by simp [keepJ, trialJ],(exact_bounds _ ok w).1.mpr rfl,
    (exact_bounds _ ok j).2.2.mpr ⟨miss,fun x => Bool.noConfusion x⟩⟩

theorem omit_w (m : Exam) (miss : ¬wu m) :
    Allowed (trialW m) ∧ keepW m (trialW m) ∧ Yes (trialW m) j ∧
    ∃ a, (support (trialW m)).Fits a ∧ ¬a w := by
  have ok : Allowed (trialW m) := by simp [Allowed, FaceLink, Context, review, trialW]; grind
  refine ⟨ok,by simp [keepW, trialW]; grind,(exact_bounds _ ok j).1.mpr rfl,
    (support (trialW m)).positive,⟨fun _ => id,consistent _ ok⟩,?_⟩
  change ¬wu (trialW m) = true
  cases x : m.warm <;> simp [wu,trialW,x] at miss ⊢
  exact miss

/-- 两方向的充分性都取目标本家的肯定证据。必要性只需一诊，来源必真而目标可假。 -/
private theorem restore_test {src dst : Query} {keep : Exam → Exam → Prop} {m : Exam}
    (test : Prop) (supply : ∀ e, keep m e → test → (support e).positive dst)
    (withdraw : ¬test → ∃ e, Allowed e ∧ keep m e ∧ Yes e src ∧
      ∃ a, (support e).Fits a ∧ ¬a dst) :
    Restores src dst keep m ↔ test := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro miss
    obtain ⟨e,ok,k,p,a,fit,n⟩ := withdraw miss
    exact n (all e ok k a fit (p.2 _ fit))
  · exact fun yes e _ k _ fit _ => fit.1 dst (supply e k yes)

theorem restore_j_iff (m : Exam) :
    Restores w j keepJ m ↔
    (m.noStool ∧ m.interiorFull ∧ m.difficult) ∨ m.retchOnGrain := by
  rw [show ((m.noStool ∧ m.interiorFull ∧ m.difficult) ∨ m.retchOnGrain) ↔
    zhang m by simp [zhang, and_assoc]]
  apply restore_test
  · intro e k yes
    simp [support,zhang] at yes ⊢
    unfold keepJ at k
    grind
  · intro miss
    obtain ⟨ok,k,p,_,n⟩ := omit_j m miss
    exact ⟨_,ok,k,p,n⟩

theorem restore_w_iff (m : Exam) : Restores j w keepW m ↔ wu m := by
  apply restore_test
  · intro e k yes
    simp [support,wu] at yes ⊢
    unfold keepW at k
    grind
  · exact fun miss => ⟨_,omit_w m miss⟩

/-- 只差面赤时，在面目俱赤与本次面诊同指的条件下，吴氏原观察能补足心例。 -/
def remainingHeart (e : Exam) :=
  heart {e with redFace := true} true = true

theorem transfer_face (e : Exam) (ok : Allowed e) (both : e.redBoth)
    (rest : remainingHeart e) : Yes e h := by
  apply (exact_bounds _ ok h).1.mpr
  change heart e true = true
  unfold remainingHeart at rest
  simp [heart,ok.1 both] at rest ⊢
  exact rest

theorem joint_transfer (e : Exam) (ok : Allowed e) (active : wu e)
    (rest : remainingHeart e) : Yes e w ∧ Yes e h := by
  refine ⟨(exact_bounds _ ok w).1.mpr active, transfer_face e ok ?_ rest⟩
  simp [wu] at active
  grind

/-- 只知道吴氏归属，不能反向补出首条的面目俱赤，甚至归心仍可真可假。
    若另把第三条注文强读为每个同名者均有首条该项，则该反例被排除。 -/
def missingFace := {joint with redBoth := false, redFace := false}

theorem label_alone :
    Allowed missingFace ∧ remainingHeart missingFace ∧
    Underdetermined (fun a => (support missingFace).Fits a ∧ a w) (fun a => a h) := by
  have ok : Allowed missingFace := by unfold Allowed FaceLink Context; decide
  have clear (q : Query) : ¬(support missingFace).negative q := by
    intro n
    cases q <;> exact Bool.noConfusion n
  refine ⟨ok,rfl,⟨fun _ => True,⟨⟨fun _ _ => trivial,fun q n => (clear q n).elim⟩,
    trivial⟩,trivial⟩,⟨fun q => q ≠ h,⟨⟨?_,fun q n => (clear q n).elim⟩,
    by intro x; cases x⟩,fun p => p rfl⟩⟩
  rintro _ p rfl
  exact Bool.noConfusion p

theorem strong_reverse (e : Exam) (ok : Allowed e) (rest : remainingHeart e)
    (a : Answer) (fit : (support e).Fits a) (reverse : a w → e.redBoth)
    (known : a w) : a h :=
  (transfer_face e ok (reverse known) rest).2 _ fit

/-- 对齐证据若撤去，保留两份记录就可有相反的面部所见。
    直接给面赤也能补足心例，所得收窄来自观察。 -/
theorem alignment_matters :
    ∃ e, wu e ∧ remainingHeart e ∧ ¬FaceLink e ∧ Yes e w ∧ OpenAt e h := by
  let e := {joint with redFace := false}
  have dis : Disjoint (support e).negative (support e).positive := by
    intro q n
    cases q <;> exact Bool.noConfusion n
  exact ⟨e,rfl,rfl,fun l => Bool.noConfusion (l rfl),
    (evidence_forced _ dis w).1.mpr rfl,
    silence _ dis (fun x => Bool.noConfusion x) (fun x => Bool.noConfusion x)⟩

def absentHeart : Exam :=
  {missingFace with
    dryMouth := false, laughs := false, movementAbove := false,
    pressureAbove := false, vexed := false, heartPain := false, palmAndRetch := false}

theorem heart_controls :
    (Allowed absentHeart ∧ absentHeart.heartPulse ∧ No absentHeart h ∧ Yes absentHeart j) ∧
    (∃ e, Allowed e ∧ e.heartPulse ∧ ¬e.pressureAbove ∧ Yes e w ∧ OpenAt e h) ∧
    (∃ e, Allowed e ∧ e.redFace ∧ ¬e.redBoth ∧ Yes e h ∧ OpenAt e w) := by
  let b := {joint with pressureAbove := false}
  let c := {joint with redBoth := false}
  have oa : Allowed absentHeart := by unfold Allowed FaceLink Context; decide
  have ob : Allowed b := by unfold Allowed FaceLink Context; decide +revert
  have oc : Allowed c := by unfold Allowed FaceLink Context; decide +revert
  exact ⟨⟨oa,rfl,(exact_bounds _ oa h).2.1.mpr rfl,(exact_bounds _ oa j).1.mpr rfl⟩,
    ⟨b,ob,rfl,fun x => Bool.noConfusion x,(exact_bounds _ ob w).1.mpr rfl,
      (exact_bounds _ ob h).2.2.mpr ⟨fun x => Bool.noConfusion x,fun x => Bool.noConfusion x⟩⟩,
    ⟨c,oc,rfl,fun x => Bool.noConfusion x,(exact_bounds _ oc h).1.mpr rfl,
      (exact_bounds _ oc w).2.2.mpr ⟨fun x => Bool.noConfusion x,fun x => Bool.noConfusion x⟩⟩⟩

/-! 同一发作四次有序观察。先后按事件的时标比较，不从时标推定天数。
    只试吴氏首条注文的顺传支，明确未治才启用。本段不采纳病名恒久持续。 -/

abbrev History := MedicalHarness.Studies.SH08A.Course

structure Visit where
  atEvent : Event
  exam : Exam
  answer : Answer
  upper : Bool
  middle : Bool
  lower : Bool

def Valid (v : Visit) :=
  Allowed v.exam ∧ (support v.exam).Fits v.answer ∧ (v.answer w → v.middle)

/-- History 的先后两端绑定在本边。每次只要走通原研究的任一路，便在后诊归阳明。
    取未治时，不得同时声称本段有发汗、下、利小便。 -/
def Step (time : Event → Nat) (x y : Visit) (p : History) (untreated : Bool) :=
  Event.Before time x.atEvent y.atEvent ∧
  p.first = time x.atEvent ∧ p.later = time y.atEvent ∧
  (true ∈ routes p → y.answer j) ∧
  (untreated → ¬p.sweat ∧ ¬p.purge ∧ ¬p.diuresis ∧
    (x.exam.warm → x.upper → y.middle) ∧ (x.exam.warm → x.middle → y.lower))

theorem ordered_transfer {t : Event → Nat} {x y : Visit} {p : History} {u : Bool}
    (edge : Step t x y p u) (trigger : true ∈ routes p) :
    x.atEvent.episode = y.atEvent.episode ∧ p.first < p.later ∧ y.answer j := by
  exact ⟨edge.1.1,edge.2.1.symm ▸ edge.2.2.1.symm ▸ edge.1.2,edge.2.2.2.1 trigger⟩

theorem scope_guard {t : Event → Nat} {x y : Visit} {p : History} {u : Bool}
    (wrong : x.atEvent.episode ≠ y.atEvent.episode ∨ t y.atEvent ≤ t x.atEvent) :
    ¬Step t x y p u :=
  fun edge => wrong.elim (fun n => n edge.1.1) (fun le => Nat.not_lt_of_ge le edge.1.2)

def onsetExam := {noInterior with redBoth := false}

def visit (episode : Episode) (n : Nat) (e : Exam) (a b up down : Bool) : Visit :=
  ⟨⟨episode,n⟩,e,(fun | j => a | w => b | h => True),up,b,down⟩

def onset (s : Episode) := visit s 0 onsetExam false false true false

/-- 中间一诊的两种安排。两条路径在下次观察会合。 -/
def intermediate (s : Episode) (firstJ : Bool) :=
  visit s 1 (if firstJ then onsetExam else noInterior) firstJ (!firstJ) true false

def together (s : Episode) := visit s 2 noInterior true true true false

def finalVisit (s : Episode) := visit s 3 laterReview false true false true

/-- 第181条发汗、亡津液、胃中干燥支，或作为对照的未治段。
    这些是独立供给的经过，不能由后诊分类倒推。 -/
def segment (n : Nat) (treated : Bool) : History :=
  ⟨treated,treated,false,false,treated,treated,false,false,
   false,false,false,false,false,false,n,n+1⟩

theorem segment_rule (n : Nat) (b : Bool) :
    true ∈ routes (segment n b) ↔ b := by
  cases b <;> simp [routes, segment]

def Path (s : Episode) (firstJ : Bool) :=
  Valid (onset s) ∧ Valid (intermediate s firstJ) ∧ Valid (together s) ∧
  Valid (finalVisit s) ∧ (onset s).upper ∧
  Step Event.occurrence (onset s) (intermediate s firstJ) (segment 0 firstJ) (!firstJ) ∧
  Step Event.occurrence (intermediate s firstJ) (together s) (segment 1 (!firstJ)) firstJ ∧
  Step Event.occurrence (together s) (finalVisit s) (segment 2 false) true

private theorem valid_visit (s : Episode) (n : Nat) (e : Exam) (a b up down : Bool)
    (ok : Allowed e) (pos : zhang e → a) (neg : review e → ¬a)
    (warm : wu e → b) (need : e.warm) (heartOk : heart e true) :
    Valid (visit s n e a b up down) := by
  refine ⟨ok,⟨?_,?_⟩,id⟩
  · intro q
    cases q
    · exact pos
    · exact warm
    · exact fun _ => trivial
  · intro q no
    cases q
    · exact neg no
    · exact False.elim (Bool.noConfusion (need.symm.trans no))
    · exact False.elim (consistent _ ok h no heartOk)

theorem paths (s : Episode) (firstJ : Bool) : Path s firstJ := by
  have oa : Allowed onsetExam := by unfold Allowed FaceLink Context; decide
  have ob : Allowed noInterior := by unfold Allowed FaceLink Context; decide
  have oc : Allowed laterReview := by unfold Allowed FaceLink Context; decide
  refine ⟨valid_visit _ _ _ _ _ _ _ oa ?_ ?_ ?_ rfl rfl, ?_,
    valid_visit _ _ _ _ _ _ _ ob ?_ ?_ ?_ rfl rfl,
    valid_visit _ _ _ _ _ _ _ oc ?_ ?_ ?_ rfl rfl,rfl,?_⟩
  all_goals try decide
  · cases firstJ
    · exact valid_visit _ _ _ _ _ _ _ ob (by decide) (by decide) (by decide) rfl rfl
    · exact valid_visit _ _ _ _ _ _ _ oa (by decide) (by decide) (by decide) rfl rfl
  · cases firstJ <;>
      simp [Step,Event.Before,onset,intermediate,together,finalVisit,
        visit,segment,noInterior,onsetExam,joint,routes]

/-- 两条路径起点、会合诊和复核诊完全相同。由转属所在边与未治顺传边
    分别强制后诊结论；点态相容和倒序排列都不足以代替这项检验。 -/
theorem different_orders (s : Episode) :
    Path s true ∧ Path s false ∧
    ((intermediate s true).answer j ∧ ¬(intermediate s true).answer w) ∧
    ((intermediate s false).answer w ∧ ¬(intermediate s false).answer j) ∧
    ((together s).upper ∧ (together s).middle ∧
      (together s).answer j ∧ (together s).answer w) ∧
    ((finalVisit s).lower ∧ (finalVisit s).middle ∧
      ¬(finalVisit s).answer j ∧ (finalVisit s).answer w) :=
  ⟨paths _ _,paths _ _,⟨rfl,fun n => Bool.noConfusion n⟩,
    ⟨rfl,fun n => Bool.noConfusion n⟩,⟨rfl,rfl,rfl,rfl⟩,
    ⟨rfl,rfl,fun n => Bool.noConfusion n,rfl⟩⟩

/-- 两端单独都相容，若把转属支移至历经后明否的复核诊则接不起来。
    此处量化所有复核答案，并非只检验已挑选的末诊。 -/
theorem blocked_review {t : Event → Nat} {x y : Visit} {p : History} {u : Bool}
    (ok : Valid y) (no : review y.exam) (trigger : true ∈ routes p) :
    ¬Step t x y p u :=
  fun edge => ok.2.1.2 j no (ordered_transfer edge trigger).2.2

/-- 《上焦篇》第二条只问本次温病的真正起点。明否起病在上焦可排除吴氏目标；
    现诊不在上焦不行。 -/
def Starts (e : Exam) (upperAtOnset : Bool) := e.warm → upperAtOnset

theorem onset_exclusion (e : Exam) (ok : Allowed e) (start : Starts e false) :
    No e w := by
  apply (exact_bounds _ ok w).2.1.mpr
  change e.warm = false
  unfold Starts at start
  cases hw : e.warm <;> simp_all

theorem onset_vs_current (s : Episode) :
    (Starts noWarm false ∧ Yes noWarm j ∧ No noWarm w) ∧
    (Starts (finalVisit s).exam true ∧ Valid (finalVisit s) ∧
      ¬(finalVisit s).upper ∧ (finalVisit s).answer w) :=
  ⟨⟨fun x => Bool.noConfusion x,opposed_and_unknown.1.2⟩,
    ⟨fun _ => rfl,(paths s true).2.2.2.1,fun x => Bool.noConfusion x,rfl⟩⟩

/-- 顺传至中焦本身也不够。保持同一条未治边和上焦未清，
    只给目标处中焦，不强制其为阳明温病。 -/
theorem middle_without_label (s : Episode) :
    ∃ y, Valid (onset s) ∧ Valid y ∧
      Step Event.occurrence (onset s) y (segment 0 false) true ∧
      y.upper ∧ y.middle ∧ ¬y.answer w := by
  let y := {visit s 1 onsetExam false false true false with middle := true}
  have start := (paths s true).1
  refine ⟨y,start,⟨start.1,start.2.1,fun _ => rfl⟩,?_,rfl,rfl,fun n => Bool.noConfusion n⟩
  simp [Step,Event.Before,segment,routes,onset,y,visit]

/-! 接入完整联合表。以下判据允许任意其他规则、析取、固定共同量和独立的输入限制。
    完整表中采用有符号的证据，不允许以缺项代替反例中的负证。 -/

/-- 一组合取条件和若干单项都足够。每次遗漏一个合取条件且不选任何单项时，
    只需给出其余合取条件全在的反例。它覆盖所选项更少的每个子集。
    仲景合取组取三候，单项取食谷欲呕。吴氏合取组取十三项，单项集合为空。 -/
theorem supplement_cover {A : Type} (models : Theory (A → Prop))
    (jointSet singles selected : Region A) (goal : A)
    (withinMenu : ∀ x, selected x → jointSet x ∨ singles x)
    (live : ∃ m, models m ∧ Included jointSet m ∧ Included singles m)
    (supply : ∀ m, models m → Included jointSet m ∨ Overlap singles m → m goal)
    (withdraw : ∀ x, jointSet x → ∃ m, models m ∧
      (∀ z, jointSet z → z ≠ x → m z) ∧ ¬m goal) :
    Forced (fun m => models m ∧ Included selected m) (fun m => m goal) ↔
    Included jointSet selected ∨ Overlap singles selected := by
  constructor
  · intro yes
    by_cases single : Overlap singles selected
    · exact .inr single
    left
    intro x hx
    apply Classical.byContradiction
    intro miss
    obtain ⟨m,ok,other,no⟩ := withdraw x hx
    apply no
    apply yes.2 m
    refine ⟨ok,?_⟩
    intro z hz
    rcases withinMenu z hz with jz | sz
    · exact other z jz (fun e => miss (e ▸ hz))
    · exact False.elim (single ⟨z,sz,hz⟩)
  · intro proof
    obtain ⟨m,ok,left,right⟩ := live
    refine ⟨⟨m,ok,fun x h => (withinMenu x h).elim (left x) (right x)⟩,?_⟩
    rintro v ⟨hv,sub⟩
    apply supply v hv
    rcases proof with all | ⟨x,sx,z⟩
    · exact .inl (fun x a => sub x (all x a))
    · exact .inr ⟨x,sx,sub x z⟩

/-- 各诊次复制整表，公共原子保留原号。只要编码没有额外碰撞，
    合表求解等价于各诊次共同量一致且同一组答案满足全部跨诊条件。
    不要求各诊次的解释独立，跨诊条件可以同时涉及任意多个时点。 -/
theorem packed_visits {I A B : Type} (code : I → A → B) (shared : Region A)
    (identity : ∀ i k a b, code i a = code k b ↔ a = b ∧ (i = k ∨ shared a))
    (perVisit : I → Theory (A → Prop)) (links : Theory (I → A → Prop)) :
    (∃ m : B → Prop, (∀ i, perVisit i (fun a => m (code i a))) ∧
      links (fun i a => m (code i a))) ↔
    (∃ r : I → A → Prop, (∀ i, perVisit i (r i)) ∧ links r ∧
      ∀ i k a, shared a → (r i a ↔ r k a)) := by
  constructor
  · rintro ⟨m,ok,steps⟩
    refine ⟨fun i a => m (code i a),ok,steps,?_⟩
    intro i k a sharedAt
    change m (code i a) ↔ m (code k a)
    rw [(identity i k a a).mpr ⟨rfl,.inr sharedAt⟩]
  · rintro ⟨r,ok,steps,agree⟩
    obtain ⟨m,reads⟩ := (Core.recover_iff (fun _ : I × A => True)
      (Function.uncurry code) (Function.uncurry r)).mpr (by
        rintro ⟨i,a⟩ ⟨k,b⟩ _ _ eq
        obtain ⟨rfl,rfl | common⟩ := (identity i k a b).mp eq
        · rfl
        · exact propext (agree i k a common))
    have same : (fun i a => m (code i a)) = r :=
      funext fun i => funext fun a => reads (i,a) trivial
    refine ⟨m,fun i => ?_,same.symm ▸ steps⟩
    exact (congrArg (perVisit i) (congrFun same i)).mpr (ok i)

/-- 发汗试验。给定普通受诊者和同诊脉浮，第51条读作同法最终许可。
    经本题的类属对应，方论在范围内可触发通禁。若另给非暑温、非湿温，
    即使缩小方论范围，第二十五条注文仍独立触发同一禁令。 -/
theorem inherited_ban {e : Exam} {a : Answer} (fit : (support e).Fits a)
    (name : a w) {scope permit forbid : Prop} (pulsePermit : permit)
    (commentary : e.warm → scope → forbid)
    (later : e.warm → e.summer = false → e.damp = false → forbid)
    (incompatible : forbid → ¬permit) :
    ¬(scope ∨ (e.summer = false ∧ e.damp = false)) := by
  have warm : e.warm = true := by
    cases h : e.warm
    · exact False.elim (fit.2 w h name)
    · rfl
  intro trigger
  apply incompatible _ pulsePermit
  exact trigger.elim (commentary warm) (fun c => later warm c.1 c.2)

end MedicalHarness.Unified.Classification
