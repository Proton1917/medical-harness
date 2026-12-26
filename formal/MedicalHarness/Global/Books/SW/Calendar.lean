import MedicalHarness.Studies.YearReading
import MedicalHarness.Global.Semantics.Theory
import MedicalHarness.Studies.Conflict

/-! 《六元正纪》《至真要》所涉年历。干支同位不等于同一次发生。
    年度概述与具体气次分列。缺少时间或客主证据时不补齐。 -/
namespace MedicalHarness.Global.Books.SW.Calendar
open MedicalHarness.Studies

structure Year where
  turn : Nat
  slot : Fin 60
  deriving DecidableEq

structure Moment where
  year : Year
  stage : Fin 6
  deriving DecidableEq

def serial (y : Year) := y.turn * 60 + y.slot.val

theorem same_year (x y : Year) : serial x = serial y ↔ x = y := by
  rcases x with ⟨u,⟨i,hi⟩⟩
  rcases y with ⟨v,⟨j,hj⟩⟩
  simp [serial]
  omega

theorem same_moment (x y : Moment) :
    x = y ↔ serial x.year = serial y.year ∧ x.stage = y.stage := by
  rw [same_year]
  cases x; cases y
  simp

theorem repeats (u : Nat) (i : Fin 60) :
    YearReading.year (serial ⟨u+1,i⟩) = YearReading.year (serial ⟨u,i⟩) ∧
    serial ⟨u+1,i⟩ ≠ serial ⟨u,i⟩ := by
  have e : serial ⟨u+1,i⟩ = serial ⟨u,i⟩ + 60 := by simp [serial]; omega
  rw [e]
  exact ⟨YearReading.cycle _,by omega⟩

/-- 同一岁名的所有六气按同一表回查。卯酉组的十个岁名及其顺序来自前表。 -/
def skyYears (q : String) :=
  (SW71A.governments.filter fun g => g.sky == q).flatMap SW71A.Government.years

def earthYears (q : String) :=
  (SW71A.governments.filter fun g => g.earth == q).flatMap SW71A.Government.years

def seats (sky earth : String) :=
  (SW71A.governments.filter fun g => g.sky == sky && g.earth == earth).flatMap SW71A.Government.years

set_option maxHeartbeats 1500000 in
theorem shared_seats :
    skyYears "阳明" = earthYears "少阴" ∧
    skyYears "阳明" = ["丁卯","丁酉","癸卯","癸酉","己卯","己酉","乙卯","乙酉","辛卯","辛酉"] ∧
    seats "阳明" "阳明" = [] ∧ seats "厥阴" "少阳" = skyYears "厥阴" ∧
    SW71A.schedule "丁卯" 0 = ["阴始凝"] ∧ SW71A.schedule "丁卯" 5 = ["候反温"] := by decide

/-- 主胜和客胜是本次比较的条件。未说主客时既不要求胜，也不据此排除。 -/
structure Input where
  year : Option Year
  phase : Option (Fin 6)
  guestWins : Option Bool
  seen : String → Prop

structure Pattern where
  slots : Option (List (Fin 60))
  phase : Option (Fin 6)
  guestWins : Option Bool
  conditions : List String

def Fits (p : Pattern) (x : Input) :=
  (∀ ys, p.slots = some ys → ∃ y, x.year = some y ∧ y.slot ∈ ys) ∧
  (∀ t, p.phase = some t → x.phase = some t) ∧
  (∀ w, p.guestWins = some w → x.guestWins = some w) ∧
  (∀ c ∈ p.conditions, x.seen c)

theorem unknown_year {p : Pattern} {x : Input} {ys} (bounded : p.slots = some ys)
    (unspecified : x.year = none) : ¬Fits p x := by
  intro h
  obtain ⟨y,hy,_⟩ := h.1 _ bounded
  simp [unspecified] at hy

theorem witnessed (p : Pattern) (nonempty : ∀ ys, p.slots = some ys → ys ≠ []) :
    ∃ x, Fits p x := by
  cases h : p.slots with
  | none =>
    exact ⟨⟨none,p.phase,p.guestWins,(· ∈ p.conditions)⟩,fun _ e => by simp [h] at e,
      fun _ e => e, fun _ e => e,fun _ c => c⟩
  | some ys =>
    cases ys with
    | nil => exact (nonempty [] h rfl).elim
    | cons i rest =>
      refine ⟨⟨some ⟨0,i⟩,p.phase,p.guestWins,(· ∈ p.conditions)⟩,
        ?_,fun _ e => e,fun _ e => e,fun _ c => c⟩
      intro ys eq
      have : i::rest = ys := Option.some.inj (h.symm.trans eq)
      subst ys
      exact ⟨_,rfl,by simp⟩

theorem no_mixing {a b : Pattern} {x : Input} (ha : Fits a x) (hb : Fits b x) :
    (∀ i j, a.phase = some i → b.phase = some j → i = j) ∧
    (∀ i j, a.guestWins = some i → b.guestWins = some j → i = j) :=
  ⟨fun _ _ h k => Option.some.inj ((ha.2.1 _ h).symm.trans (hb.2.1 _ k)),
   fun _ _ h k => Option.some.inj ((ha.2.2.1 _ h).symm.trans (hb.2.2.1 _ k))⟩

/- 同一模型给所有可达输入赋值。未触发的结论没有断作否定。 -/
variable {α : Type}

def Support (rs : List (Pattern × α)) (x : Input) (a : α) :=
  ∃ p, (p,a) ∈ rs ∧ Fits p x

def Models (rs : List (Pattern × α)) (m : Input → α → Prop) :=
  ∀ x r, r ∈ rs → Fits r.1 x → m x r.2

theorem supports (rs : List (Pattern × α)) : Models rs (Support rs) :=
  fun _ r h a => ⟨r.1,h,a⟩

theorem necessary_iff (rs : List (Pattern × α)) (x : Input) (a : α) :
    Forced (Models rs) (fun m => m x a) ↔ Support rs x a := by
  refine ⟨fun h => h.2 _ (supports rs),?_⟩
  rintro ⟨p,h,k⟩
  exact ⟨⟨_,supports rs⟩,fun _ ok => ok x (p,a) h k⟩

/-- 额外要求两种报告不得同见时，完整回代等价于查同一输入的共触发。 -/
theorem joint_iff (rs : List (Pattern × α)) (opposed : α → α → Prop) :
    (∃ m, Models rs m ∧ ∀ x a b, opposed a b → m x a → ¬m x b) ↔
    ∀ x a b, opposed a b → Support rs x a → ¬Support rs x b := by
  constructor
  · rintro ⟨m,h,ok⟩ x a b bad ⟨p,hp,k⟩ ⟨q,hq,l⟩
    exact ok x a b bad (h x (p,a) hp k) (h x (q,b) hq l)
  · exact fun h => ⟨_,supports rs,h⟩

/-- 卯酉阳明司天，初之气水冰与终之气流水不冰。只试这两个观察；
    初终同刻是人为合并观测坐标，不表示六气时序本身允许倒置。 -/
def Ice (sameBody samePhase : Prop) :=
  ∃ frozen : Bool → Fin 6 → Prop,
    frozen false 0 ∧ ¬frozen true 5 ∧
    (sameBody → ∀ t, frozen false t ↔ frozen true t) ∧
    (samePhase → ∀ b, frozen b 0 ↔ frozen b 5)

theorem ice_iff (sameBody samePhase : Prop) : Ice sameBody samePhase ↔
    ¬(sameBody ∧ samePhase) := by
  constructor
  · rintro ⟨_,first,last,b,t⟩ ⟨u,v⟩
    exact last ((t v true).mp ((b u 0).mp first))
  · intro h
    by_cases b : sameBody
    · exact ⟨fun _ t => t = 0,rfl,by decide,fun _ _ => Iff.rfl,
            fun t => (h ⟨b,t⟩).elim⟩
    · exact ⟨fun w _ => w = false,rfl,by decide,fun u => (b u).elim,fun _ _ => Iff.rfl⟩

/-- 甲子取零，壬为干序八，未为支序七。交年的原字必须与年首所举的壬午分开。 -/
def matchesYear (stem branch : Nat) (n : Nat) :=
  n % 10 = stem ∧ n % 12 = branch

theorem no_renwei (n : Nat) : ¬matchesYear 8 7 n := by
  unfold matchesYear
  omega

theorem unresolved_entry (v : Option (Fin 60)) :
    (∀ k, v = some k → matchesYear 8 7 k.val) ↔ v = none := by
  cases v with
  | none => simp
  | some k => simp [no_renwei]

theorem next_year (n : Nat) (prior : matchesYear 7 5 n) :
    matchesYear 8 6 (n+1) ∧ ¬matchesYear 8 7 (n+1) := by
  refine ⟨?_,no_renwei _⟩
  unfold matchesYear at *
  omega

theorem corrected_entry (i : Fin 60) : matchesYear 8 6 i.val ↔ i.val = 18 := by
  unfold matchesYear
  omega

theorem transition_labels :
    YearReading.year 17 = "辛巳" ∧ YearReading.year 18 = "壬午" ∧
    "已" ∉ YearReading.branch ∧ "巳" ∈ YearReading.branch := by decide

/-- 假令前一岁天数有余，实际治天可与新岁常位不同。上位沿用前岁、下位已迁正
    是本病论所举的组合，不在六政表强行改列。 -/
theorem delayed_sky :
    "辛巳" ∈ skyYears "厥阴" ∧ "壬午" ∈ skyYears "少阴" ∧
    "壬午" ∈ earthYears "阳明" ∧ "壬午" ∉ skyYears "厥阴" ∧
    seats "厥阴" "阳明" = [] := by decide

/-- 《本病论》五个假令共享六政表的名义年位。前岁司天未退，今岁在泉已迁，
    右间列名对应前岁在泉。该比较不把转位事件写进常年表。 -/
def delayed : List (String × String × String × String × String) := [
  ("癸亥","甲子","厥阴","阳明","少阳"), ("乙丑","丙寅","太阴","厥阴","太阳"),
  ("己卯","庚辰","阳明","太阴","少阴"), ("辛巳","壬午","厥阴","阳明","少阳"),
  ("丁未","戊申","太阴","厥阴","太阳")]

set_option maxHeartbeats 1800000 in
theorem delayed_examples :
    delayed.all (fun (prev,now,sky,earth,right) =>
      (seats sky right).contains prev && (earthYears earth).contains now &&
      !(skyYears sky).contains now && (seats sky earth).isEmpty) = true := by decide

/-- 丙申、壬戌按额外假设分别等同于辛巳、丁未时违反年序。
    两处名号相差十五位只是这两句的对照，未设为普遍规律。 -/
theorem names_not_dates :
    YearReading.year 32 = "丙申" ∧ YearReading.year 43 = "丁未" ∧ YearReading.year 58 = "壬戌" ∧
    YearReading.year 17 ≠ YearReading.year 32 ∧ YearReading.year 43 ≠ YearReading.year 58 ∧
    "辛巳" ∈ earthYears "少阳" ∧ "丁未" ∈ earthYears "太阳" ∧
    "丙申" ∈ skyYears "少阳" ∧ "壬戌" ∈ skyYears "太阳" := by decide

end MedicalHarness.Global.Books.SW.Calendar
