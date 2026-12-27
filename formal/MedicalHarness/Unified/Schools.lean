import MedicalHarness.Temporal
import MedicalHarness.Studies.SH07B
import MedicalHarness.Studies.SH08D
import MedicalHarness.Unified.Core

/-! 李杲的寒热时相、程国彭的表里寒热和张介宾的寒邪在表。
时间沿用既有病程。以下均为限定问题，标签中未说的一侧不作明否。 -/
namespace MedicalHarness.Unified.Schools

open MedicalHarness.Temporal

/-- 程氏伤寒八言的两个位置。每侧只记录该说法点出的寒（假）或热（真）。 -/
abbrev Sites := Option Bool × Option Bool

def eight : List Sites :=
  [(some false, none), (none, some false), (some true, none), (none, some true),
   (some true, some true), (some false, some false),
   (some false, some true), (some true, some false)]

theorem represented (x : Sites) : x ∈ eight ↔ x ≠ (none, none) := by
  rcases x with ⟨(_ | (_ | _)), (_ | (_ | _))⟩ <;> decide

/-- 只记录表、里、寒、热四字是否出现，忘掉配对。 -/
def words (x : Sites) : Bool × Bool × Bool × Bool :=
  (x.1.isSome, x.2.isSome, x.1 == some false || x.2 == some false,
    x.1 == some true || x.2 == some true)

def coldOutside : Sites := (some false, some true)
def hotOutside : Sites := (some true, some false)

/-- 两种相反的混合配对是唯一损失。结论还包括空记录。 -/
theorem same_words (x y : Sites) :
    words x = words y ↔ x = y ∨ (x = coldOutside ∧ y = hotOutside) ∨
      (x = hotOutside ∧ y = coldOutside) := by
  rcases x with ⟨(_ | (_ | _)), (_ | (_ | _))⟩ <;>
    rcases y with ⟨(_ | (_ | _)), (_ | (_ | _))⟩ <;> decide

/-- 任何额外资料恰在区分这两项时足够，因而一个二值问项就足够。 -/
theorem supplement_iff {A : Type} (q : Sites → A) :
    (∀ x ∈ eight, ∀ y ∈ eight, words x = words y → q x = q y → x = y) ↔
      q coldOutside ≠ q hotOutside := by
  have split := Core.separates (Y := fun _ : Unit => A) (· ∈ eight) words id
    (fun _ => q) (fun _ => True)
  simp [Core.Determines, funext_iff, Subtype.forall, and_imp, -Prod.forall] at split
  refine Iff.trans ?_ (split.trans ?_)
  · exact ⟨fun h x y a b => h x a y b,fun h x a y b => h x y a b⟩
  constructor
  · exact fun h => h coldOutside hotOutside (by decide) (by decide) rfl (by decide)
  · intro ne a b _ _ same different
    rcases (same_words a b).mp same with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (different h).elim
    · exact ne
    · exact Ne.symm ne

theorem surface_query :
    ∀ x ∈ eight, ∀ y ∈ eight, words x = words y →
      (x.1 == some false) = (y.1 == some false) → x = y :=
  (supplement_iff (fun x => x.1 == some false)).mpr (by decide)

/-- 只核《伤寒论》168、225 的表里寒热前件。保留里热或里寒就能区分。
    单一“表热”不能反推哪一组，亦不能补出脉象及其他前件。 -/
theorem shared_surface :
    let bothHot : Sites := (some true, some true)
    bothHot ∈ eight ∧ hotOutside ∈ eight ∧ bothHot.1 = hotOutside.1 ∧
    bothHot.2 ≠ hotOutside.2 := by decide

open MedicalHarness.Studies MedicalHarness.Studies.SHCore

/-- 定位两组独立对照。保留其他组的第一选支，仅对固定组转入表里配对。 -/
def supply (i : Nat) (goal input : Sites) : Supply :=
  fun k j => firstOnly k j && (k != i || decide (goal = input))

theorem transfer_with_context (x : Sites) :
    let a := SH07B.readings[26]
    let b := SH08D.readings[6]
    a.line = 715 ∧ a.groups[4]? = some ["表里俱热"] ∧
    b.line = 866 ∧ b.groups[1]? = some ["表热里寒"] ∧
    (fires a (supply 4 (some true, some true) x) ↔ (some true, some true) = x) ∧
    (fires b (supply 1 hotOutside x) ↔ hotOutside = x) := by
  rcases x with ⟨(_ | (_ | _)), (_ | (_ | _))⟩ <;> decide

theorem pair_alone_not_enough :
    ¬fires SH07B.readings[26] (fun i j => i == 4 && j == 0) ∧
    ¬fires SH08D.readings[6] (fun i j => i == 1 && j == 0) := by decide

variable {P : Type} (h : History P) (p : P) (phase felt : Nat → Prop)

/-- 固定一段病程，寒指已对齐的自觉恶寒，热感由原报告另给。 -/
def Together := ∃ t, phase t ∧ h.chills p t ∧ felt t
def BothReported :=
  (∃ t, phase t ∧ h.chills p t) ∧ (∃ t, phase t ∧ felt t)

def Sustained := (∃ t, phase t) ∧ ∀ t, phase t → h.chills p t ∧ felt t

/-- 内伤中另有躁作的一型，只取冷热各见而不齐作的限制。 -/
def Separate := BothReported h p phase felt ∧ ¬Together h p phase felt

def TwoProfiles := Sustained h p phase felt ∨ Separate h p phase felt

/-- 候选范围先独立限为两种典型病程。诊断只用同一时点的一对阳性。 -/
theorem paired_reports (range : TwoProfiles h p phase felt) :
    BothReported h p phase felt ∧
    (Sustained h p phase felt ↔ Together h p phase felt) ∧
    (Separate h p phase felt ↔ ¬Together h p phase felt) := by
  have f : Sustained h p phase felt → Together h p phase felt := by
    rintro ⟨⟨t, ht⟩, all⟩
    exact ⟨t, ht, all t ht⟩
  have both : BothReported h p phase felt := by
    rcases range with r | r
    · obtain ⟨t, ht, c, a⟩ := f r
      exact ⟨⟨t, ht, c⟩, t, ht, a⟩
    · exact r.1
  exact ⟨both, ⟨f, fun e => range.resolve_right (fun r => r.2 e)⟩,
    ⟨And.right, fun n => ⟨both, n⟩⟩⟩

def window (t : Nat) := t = 1 ∨ t = 2

/-- 触知身热取相同值，自觉热另给。其余未限制项只为见证选值。 -/
def trial (cold fever : Nat → Prop) (s : Prop) : History Unit :=
  { yangming := fun _ _ => False
    exterior := fun _ _ => False
    chills := fun _ => cold
    bodyHeat := fun _ _ => True
    fever := fun _ => fever
    sweat := fun _ _ => s
    averseHeat := fun _ _ => False }

theorem matched_margins :
    Sustained (trial window window False) () window window ∧
    Separate (trial (· = 1) (· = 2) False) () window (· = 2) ∧
    (∀ t, (trial window window False).bodyHeat () t ↔ (trial (· = 1) (· = 2) False).bodyHeat () t) := by
  refine ⟨⟨⟨1, .inl rfl⟩, fun _ e => ⟨e, e⟩⟩,
    ⟨⟨⟨1, .inl rfl, rfl⟩, 2, .inr rfl, rfl⟩, ?_⟩, fun _ => Iff.rfl⟩
  rintro ⟨_, _, c, rfl⟩
  exact (by decide : 2 ≠ 1) c

/-- 若不限制为两型，曾经同现不能推出全段同现。 -/
theorem intermittent :
    Together (trial (· = 1) (· = 2) False) () window window ∧
    ¬TwoProfiles (trial (· = 1) (· = 2) False) () window window := by
  have e : Together (trial (· = 1) (· = 2) False) () window window :=
    ⟨1, .inl rfl, rfl, .inl rfl⟩
  exact ⟨e, fun r => (by decide : 2 ≠ 1)
    (((paired_reports _ _ _ _ r).2.1.mpr e).2 2 (.inr rfl)).1⟩

/-- 沿用第183条的起点。若把此处的自觉热规定为蕴含发热，起点不能并作。 -/
theorem onset_boundary {i : Nat} (start : Clause183 h p i)
    (inside : phase i) (link : felt i → h.fever p i) :
    ¬Sustained h p phase felt :=
  fun r => start.1.1 (link (r.2 i inside).2)

variable (t : Nat)

/-- 程氏“伤寒初客太阳”一例。另给头痛，分类只约束表的一侧。 -/
def Cheng (initial headache : Prop) (x : Sites) :=
  initial → headache → h.fever p t → h.chills p t → x.1 = some false

/-- 张氏“寒邪在表”断言。是否和程氏表寒同指，由下文单独控制。 -/
def Zhang (surfaceCold : Prop) := surfaceCold → h.bodyHeat p t ∧ ¬h.sweat p t

def Joint (initial headache : Prop) (x : Sites) (surfaceCold : Prop) :=
  x ∈ eight ∧ Cheng h p t initial headache x ∧ (x.1 = some false → surfaceCold) ∧
    Zhang h p t surfaceCold

theorem common_case :
    Sustained (trial window window False) () window window ∧
    Joint (trial window window False) () 1 True True (some false, none) True :=
  ⟨matched_margins.1, by decide, fun _ _ _ _ => rfl, fun _ => trivial,
    fun _ => ⟨trivial, id⟩⟩

/-- 完整列出联合解释允许的程氏标签，反向直接构造寒邪在表的一个扩充。 -/
theorem image_iff (initial headache : Prop) (x : Sites) :
    (∃ cold, Joint h p t initial headache x cold) ↔
    x ∈ eight ∧ Cheng h p t initial headache x ∧
      (x.1 = some false → h.bodyHeat p t ∧ ¬h.sweat p t) := by
  constructor
  · rintro ⟨_, mem, ch, link, z⟩
    exact ⟨mem, ch, fun label => z (link label)⟩
  · rintro ⟨mem, ch, ok⟩
    exact ⟨x.1 = some false, mem, ch, id, ok⟩

theorem shared_prediction {x : Sites} {cold : Prop} (j : Joint h p t True True x cold)
    (f : h.fever p t) (c : h.chills p t) :
    x.1 = some false ∧ h.bodyHeat p t ∧ ¬h.sweat p t := by
  obtain ⟨_,ch,z⟩ := (image_iff h p t True True x).mp ⟨cold,j⟩
  have label := ch trivial trivial f c
  exact ⟨label,z label⟩

/-- 只在同一时段、同一观察点取得齐作、发热桥和初客等证据，才沿本路径续接。 -/
theorem combined {x : Sites} {cold : Prop}
    (r : Sustained h p phase felt) (inside : phase t)
    (link : felt t → h.fever p t) (j : Joint h p t True True x cold) :
    x.1 = some false ∧ h.bodyHeat p t ∧ ¬h.sweat p t :=
  shared_prediction h p t j (link (r.2 t inside).2) (r.2 t inside).1

/-- 张氏身热无汗的后件不足以反推寒邪在表。 -/
theorem no_inverse :
    let k := trial window window False
    k.bodyHeat () 1 ∧ ¬k.sweat () 1 ∧
    Joint k () 1 False True (some true, none) False ∧
    Joint k () 1 False True (some false, none) True := by
  exact ⟨trivial, id, ⟨by decide, fun h => h.elim, by simp, fun h => h.elim⟩,
    by decide, fun h => h.elim, fun _ => trivial, fun _ => ⟨trivial, id⟩⟩

/-- 固定第134条中头痛、发热、恶寒。试加初客、同窗同汗及三条律。
    任取五项开关，精确给出剩余条件何时能同时满足。 -/
theorem boundary_134 (initial sweat named align rule : Prop) :
    (∃ (k : History Unit) (x : Sites) (cold : Prop),
      k.fever () 1 ∧ k.chills () 1 ∧ (sweat → k.sweat () 1) ∧ x ∈ eight ∧
      (named → Cheng k () 1 initial True x) ∧
      (align → x.1 = some false → cold) ∧ (rule → Zhang k () 1 cold)) ↔
    ¬(initial ∧ sweat ∧ named ∧ align ∧ rule) := by
  classical
  constructor
  · rintro ⟨_, _, _, f, c, s, _, n, a, z⟩ ⟨i, w, m, l, r⟩
    exact (z r (a l (n m i trivial f c))).2 (s w)
  · intro consistent
    let x : Sites := if initial ∧ named then (some false, none) else (some true, none)
    refine ⟨trial window window sweat, x, initial ∧ named ∧ align,
      .inl rfl, .inl rfl, id, ?_, ?_, ?_, ?_⟩
    · unfold x
      split <;> decide
    · intro m i _ _ _
      simp [x, i, m]
    · intro l e
      by_cases b : initial ∧ named
      · exact ⟨b.1, b.2, l⟩
      · simp [x, b] at e
    · rintro r ⟨i, m, l⟩
      exact ⟨trivial, fun w => consistent ⟨i, w, m, l, r⟩⟩

end MedicalHarness.Unified.Schools
