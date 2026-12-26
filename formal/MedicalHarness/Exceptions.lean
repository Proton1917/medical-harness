import Std

/-! 《温病条辨》卷一〈上焦篇〉第一至四条。先核对病名，再讨论规则与行动。 -/
namespace MedicalHarness.Exceptions

inductive Kind where
  | windWarmth | warmHeat | epidemic | toxicWarmth | summerHeat
  | dampWarmth | autumnDryness | winterWarmth | warmMalaria
  deriving DecidableEq

open Kind

/-- 第一条按“風溫、溫熱、溫疫、溫毒、暑溫、濕溫、秋燥、冬溫、溫瘧”排列。 -/
def roster : List Kind :=
  [windWarmth, warmHeat, epidemic, toxicWarmth, summerHeat,
   dampWarmth, autumnDryness, winterWarmth, warmMalaria]

inductive Mention where
  | included | excluded | silent
  deriving DecidableEq

/-- 只录第四条明列的病名。 -/
def text : Kind → Mention
  | windWarmth | warmHeat | epidemic | winterWarmth => .included
  | toxicWarmth | summerHeat | dampWarmth | warmMalaria => .excluded
  | autumnDryness => .silent

theorem all_nine : roster.length = 9 ∧ roster.Nodup ∧ ∀ k : Kind, k ∈ roster := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

theorem fourth_lists :
    roster.filter (fun k => decide (text k = .included)) =
      [windWarmth, warmHeat, epidemic, winterWarmth] ∧
    roster.filter (fun k => decide (text k = .excluded)) =
      [toxicWarmth, summerHeat, dampWarmth, warmMalaria] ∧
    roster.filter (fun k => decide (text k = .silent)) = [autumnDryness] := by decide

/-- 明文和研究者补充的适用性判断分开。排除蕴含不适用，逆向留空。 -/
structure Scope where
  applies : Kind → Prop
  excludes : Kind → Prop

structure Faithful (s : Scope) : Prop where
  included : ∀ k, text k = .included → s.applies k
  excluded : ∀ k, text k = .excluded → s.excludes k
  disjoint : ∀ k, s.excludes k → ¬s.applies k

def resolve (choice : Mention) : Mention → Mention
  | .included => .included
  | .excluded => .excluded
  | .silent => choice

def extend (choice : Mention) : Scope where
  applies k := resolve choice (text k) = .included
  excludes k := resolve choice (text k) = .excluded

theorem extension_faithful (choice : Mention) : Faithful (extend choice) := by
  constructor
  · intro k hk
    change resolve choice (text k) = .included
    rw [hk]
    rfl
  · intro k hk
    change resolve choice (text k) = .excluded
    rw [hk]
    rfl
  · intro k ex inc
    have bad : Mention.excluded = .included := Eq.trans (Eq.symm ex) inc
    cases bad

/-- 秋燥没有被明文排除，三套补值都服从明文。 -/
theorem autumn_models :
    text autumnDryness = .silent ∧
    (∃ s, Faithful s ∧ s.applies autumnDryness ∧ ¬s.excludes autumnDryness) ∧
    (∃ s, Faithful s ∧ s.excludes autumnDryness ∧ ¬s.applies autumnDryness) ∧
    (∃ s, Faithful s ∧ ¬s.applies autumnDryness ∧ ¬s.excludes autumnDryness) := by
  refine ⟨rfl, ⟨extend .included, extension_faithful _, rfl, ?_⟩,
    ⟨extend .excluded, extension_faithful _, rfl, ?_⟩,
    ⟨extend .silent, extension_faithful _, ?_, ?_⟩⟩
  all_goals intro h; cases h

inductive Formula where
  | guizhi | yinqiao

structure Signs where
  taiyin : Prop
  initial : Prop
  windCold : Prop
  heatOnly : Prop
  chills : Prop
  thirst : Prop

/-- “初起”只修饰前半句，或同时修饰两句。 -/
inductive Timing where
  | firstOnly | both
  deriving DecidableEq

def Indication (timing : Timing) (x : Signs) : Formula → Prop
  | .guizhi => x.taiyin ∧ x.initial ∧ x.windCold
  | .yinqiao => x.taiyin ∧ (timing = .both → x.initial) ∧
      x.heatOnly ∧ ¬x.chills ∧ x.thirst

def ByFourth (s : Scope) (timing : Timing) (k : Kind) (x : Signs) (f : Formula) :=
  s.applies k ∧ Indication timing x f

variable {s : Scope} {k : Kind} {x : Signs} {timing : Timing} {f : Formula}

theorem named_guizhi (book : Faithful s) (listed : text k = .included)
    (tai : x.taiyin) (early : x.initial) (aversion : x.windCold) :
    ByFourth s timing k x .guizhi :=
  ⟨book.included k listed, tai, early, aversion⟩

theorem named_yinqiao (book : Faithful s) (listed : text k = .included)
    (tai : x.taiyin) (early : timing = .both → x.initial)
    (heat : x.heatOnly) (noChills : ¬x.chills) (thirst : x.thirst) :
    ByFourth s timing k x .yinqiao :=
  ⟨book.included k listed, tai, early, heat, noChills, thirst⟩

theorem excluded_cannot_trigger (book : Faithful s) (out : text k = .excluded) :
    ¬ByFourth s timing k x f :=
  fun hit => book.disjoint k (book.excluded k out) hit.1

theorem thirst_required (noThirst : ¬x.thirst) : ¬ByFourth s timing k x .yinqiao :=
  fun hit => noThirst hit.2.2.2.2.2

theorem initial_required (late : ¬x.initial) : ¬ByFourth s timing k x .guizhi :=
  fun hit => late hit.2.2.1

/-- “惡風寒”若蕴含“惡寒”，同一次判断就不会触发两个分支。 -/
theorem incompatible_branches (link : x.windCold → x.chills)
    (g : ByFourth s timing k x .guizhi) (y : ByFourth s timing k x .yinqiao) : False :=
  y.2.2.2.2.1 (link g.2.2.2)

def earlyCold : Signs := ⟨True, True, True, False, True, False⟩
def earlyHeat : Signs := ⟨True, True, False, True, False, True⟩
def lateHeat : Signs := { earlyHeat with initial := False }

theorem branch_examples (book : Faithful s) (listed : text k = .included) :
    ByFourth s timing k earlyCold .guizhi ∧ ByFourth s timing k earlyHeat .yinqiao :=
  ⟨named_guizhi book listed trivial trivial trivial,
    named_yinqiao book listed trivial (fun _ => trivial) trivial id trivial⟩

/-- 第三条有“或不渴”，但第四条后一支仍须“而渴”。 -/
theorem thirst_changes_result (book : Faithful s) (listed : text k = .included) :
    ByFourth s timing k earlyHeat .yinqiao ∧
    ¬ByFourth s timing k { earlyHeat with thirst := False } .yinqiao :=
  ⟨(branch_examples book listed).2, thirst_required id⟩

theorem autumn_trigger_open (mode : Timing) :
    (∃ a, Faithful a ∧ ByFourth a mode autumnDryness earlyCold .guizhi) ∧
    (∃ b, Faithful b ∧ ¬ByFourth b mode autumnDryness earlyCold .guizhi) := by
  obtain ⟨_, ⟨a, fa, yes, _⟩, ⟨b, fb, _, no⟩, _⟩ := autumn_models
  exact ⟨⟨a, fa, yes, trivial, trivial, trivial⟩, ⟨b, fb, fun hit => no hit.1⟩⟩

theorem timing_changes_result (book : Faithful s) (listed : text k = .included) :
    ByFourth s .firstOnly k lateHeat .yinqiao ∧ ¬ByFourth s .both k lateHeat .yinqiao := by
  refine ⟨named_yinqiao book listed trivial ?_ trivial id trivial, fun hit => hit.2.2.1 rfl⟩
  intro eq
  cases eq

theorem without_symptom_link (book : Faithful s) (listed : text k = .included) :
    ∃ a, ByFourth s timing k a .guizhi ∧ ByFourth s timing k a .yinqiao :=
  ⟨{ earlyHeat with windCold := True },
   named_guizhi book listed trivial trivial trivial,
   named_yinqiao book listed trivial (fun _ => trivial) trivial id trivial⟩

/-! “主之”读为给出许可的依据。规则之外的行为判断由另一套谓词给出。 -/
structure Policy where
  permits : Kind → Signs → Formula → Prop
  forbids : Kind → Signs → Formula → Prop

structure Compatible (s : Scope) (timing : Timing) (p : Policy) : Prop where
  license : ∀ k x f, ByFourth s timing k x f → p.permits k x f
  coherent : ∀ k x f, p.forbids k x f → ¬p.permits k x f

def OnlyBasis (s : Scope) (timing : Timing) (p : Policy) :=
  ∀ k x f, p.permits k x f → ByFourth s timing k x f

def Complete (p : Policy) := ∀ k x f, p.permits k x f ∨ p.forbids k x f

/-- 三个逻辑模型只用于比较可推性，不作处方建议。 -/
def allowAll : Policy := ⟨fun _ _ _ => True, fun _ _ _ => False⟩

def abstain (s : Scope) (timing : Timing) : Policy :=
  ⟨ByFourth s timing, fun _ _ _ => False⟩

def barExcluded (s : Scope) (timing : Timing) : Policy :=
  ⟨ByFourth s timing, fun a _ _ => s.excludes a⟩

theorem allow_model : Compatible s timing allowAll ∧ Complete allowAll :=
  ⟨⟨fun _ _ _ _ => trivial, fun _ _ _ => False.elim⟩, fun _ _ _ => .inl trivial⟩

theorem abstain_model :
    Compatible s timing (abstain s timing) ∧ OnlyBasis s timing (abstain s timing) :=
  ⟨⟨fun _ _ _ => id, fun _ _ _ => False.elim⟩, fun _ _ _ => id⟩

theorem bar_model (book : Faithful s) : Compatible s timing (barExcluded s timing) :=
  ⟨fun _ _ _ => id, fun a _ _ ex hit => book.disjoint a ex hit.1⟩

/-- 对每个明文排除的病类、同一组症候和同一个行为，三种判断都有模型。 -/
theorem excluded_policy_models (book : Faithful s) (out : text k = .excluded)
    (mode : Timing) (a : Signs) (act : Formula) :
    (∃ p, Compatible s mode p ∧ Complete p ∧ p.permits k a act ∧ ¬p.forbids k a act) ∧
    (∃ p, Compatible s mode p ∧ p.forbids k a act ∧ ¬p.permits k a act) ∧
    (∃ p, Compatible s mode p ∧ OnlyBasis s mode p ∧
      ¬p.permits k a act ∧ ¬p.forbids k a act) := by
  have miss : ¬ByFourth s mode k a act := excluded_cannot_trigger book out
  exact ⟨⟨allowAll, allow_model.1, (allow_model (s := s) (timing := mode)).2, trivial, id⟩,
    ⟨barExcluded s mode, bar_model book, book.excluded k out, miss⟩,
    ⟨abstain s mode, abstain_model.1, abstain_model.2, miss, id⟩⟩

/-- 加“许可只能来自本条”及“许可、禁止必居其一”才可循此路径推出禁令。 -/
theorem ban_with_extra_rules {p : Policy} (miss : ¬ByFourth s timing k x f)
    (only : OnlyBasis s timing p) (total : Complete p) : p.forbids k x f := by
  rcases total k x f with yes | no
  · exact (miss (only k x f yes)).elim
  · exact no

theorem excluded_ban_with_extra_rules {p : Policy} (book : Faithful s)
    (out : text k = .excluded) (only : OnlyBasis s timing p) (total : Complete p) :
    p.forbids k x f :=
  ban_with_extra_rules (excluded_cannot_trigger book out) only total

/-- 明列适用并符合证候时，给出许可，也排除同一模型内的相反禁令。 -/
theorem licensed_not_banned {p : Policy} (policy : Compatible s timing p)
    (hit : ByFourth s timing k x f) : p.permits k x f ∧ ¬p.forbids k x f := by
  have yes := policy.license k x f hit
  exact ⟨yes, fun no => policy.coherent k x f no yes⟩

/-- 两项额外前提可共同满足。对任意命题形式的证候，使用经典排中律给出二分。 -/
theorem closed_model (scope : Scope) (mode : Timing) :
    ∃ p, Compatible scope mode p ∧ OnlyBasis scope mode p ∧ Complete p := by
  refine ⟨⟨ByFourth scope mode, fun a z b => ¬ByFourth scope mode a z b⟩,
    ⟨fun _ _ _ => id, fun _ _ _ => id⟩, fun _ _ _ => id, ?_⟩
  intro a z b
  exact Classical.em (ByFourth scope mode a z b)

/-- 仅编码第四条的病类明文。许可、禁令以及秋燥的补值不参与。 -/
def statedScope (k : Kind) : Option Bool :=
  match text k with
  | .included => some true
  | .excluded => some false
  | .silent => none

theorem stated_scope_iff (k : Kind) :
    (statedScope k = some true ↔ text k = .included) ∧
    (statedScope k = some false ↔ text k = .excluded) ∧
    (statedScope k = none ↔ text k = .silent) := by
  cases k <;> decide

end MedicalHarness.Exceptions
