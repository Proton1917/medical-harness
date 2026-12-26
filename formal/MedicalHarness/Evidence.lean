import MedicalHarness.Inventory
import MedicalHarness.Exceptions

/-! 给定已经核读的名录和读法，逐项验证条件。检索相近词不提供规则前提。 -/
namespace MedicalHarness.Evidence
open MedicalHarness.Research

structure Rule (α β : Type) where
  requires : List α
  conclusion : β

def applies [DecidableEq α] (r : Rule α β) (known : List α) : Bool :=
  r.requires.all (fun a => decide (a ∈ known))

def Supported (r : Rule α β) (known : List α) : Prop :=
  ∀ a ∈ r.requires, a ∈ known

theorem applies_iff [DecidableEq α] (r : Rule α β) (known : List α) :
    applies r known = true ↔ Supported r known := by
  simp [applies, Supported]

/-- 仅要求已触发规则的结论成立。未触发的结论既可真也可假。 -/
def Valid (rules : List (Rule α β)) (known : List α) (model : β → Prop) :=
  ∀ r ∈ rules, Supported r known → model r.conclusion

def derive [DecidableEq α] (rules : List (Rule α β)) (known : List α) :=
  (rules.filter (fun r => applies r known)).map Rule.conclusion

theorem witness [DecidableEq α] (rules : List (Rule α β)) (known : List α) :
    Valid rules known (· ∈ derive rules known) := by
  intro r hr h
  exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr,(applies_iff _ _).mpr h⟩,rfl⟩

theorem derives_iff [DecidableEq α] (rs : List (Rule α β)) (facts : List α) (target : β) :
    target ∈ derive rs facts ↔ ∀ m, Valid rs facts m → m target := by
  constructor
  · intro h m hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨hr,ha⟩ := List.mem_filter.mp hr
    exact hm r hr ((applies_iff _ _).mp ha)
  · exact fun h => h _ (witness rs facts)

theorem no_derivation_open [DecidableEq α] {rs : List (Rule α β)} {facts : List α} {target : β}
    (absent : target ∉ derive rs facts) :
    ∃ m n, Valid rs facts m ∧ Valid rs facts n ∧ m target ∧ ¬ n target ∧
      ∀ x, x ≠ target → (m x ↔ n x) := by
  refine ⟨fun x => x = target ∨ x ∈ derive rs facts, _, ?_, witness rs facts,
    Or.inl rfl, absent, ?_⟩
  · exact fun r h hr => Or.inr (witness rs facts r h hr)
  · intro x hx
    simp [hx]

/-- 一次检查只允许目标清单中的键，每键恰有一行，行内要满足全部前提。 -/
def tableOK [DecidableEq ι] (expected : List ι) (rows : List (ι × α))
    (ok : ι → α → Bool) : Bool :=
  decide (rows.map Prod.fst = expected) && decide expected.Nodup &&
    rows.all (fun p => ok p.1 p.2)

theorem tableOK_iff [DecidableEq ι] (expected : List ι) (rows : List (ι × α))
    (ok : ι → α → Bool) :
    tableOK expected rows ok = true ↔
    rows.map Prod.fst = expected ∧ expected.Nodup ∧ ∀ p ∈ rows, ok p.1 p.2 = true := by
  simp [tableOK, and_assoc]

theorem coverage [DecidableEq ι] {expected : List ι} {rows : List (ι × α)}
    {ok : ι → α → Bool} (accepted : tableOK expected rows ok = true)
    {i : ι} (mem : i ∈ expected) : ∃ a, (i,a) ∈ rows ∧ ok i a = true := by
  obtain ⟨rfl, _, all⟩ := (tableOK_iff _ _ _).mp accepted
  obtain ⟨⟨j,a⟩,ha,he⟩ := List.mem_map.mp mem
  change j = i at he
  subst j
  exact ⟨a,ha,all _ ha⟩

namespace Fourth
open MedicalHarness.Exceptions Kind

/-- 独立按第一条的顺序登记第四条的适用状态，不把秋燥补成排除。 -/
def readings : List (Kind × Option Bool) :=
  [(windWarmth,some true), (warmHeat,some true), (epidemic,some true),
   (toxicWarmth,some false), (summerHeat,some false), (dampWarmth,some false),
   (autumnDryness,none), (winterWarmth,some true), (warmMalaria,some false)]

def matchesScope (k : Kind) (v : Option Bool) := decide (statedScope k = v)

theorem audited : tableOK roster readings matchesScope = true := by decide

theorem every_kind (k : Kind) :
    ∃ a, (k,a) ∈ readings ∧ matchesScope k a = true :=
  coverage audited (all_nine.2.2 k)

theorem excluded_at {s : Scope} {k : Kind} (faithful : Faithful s)
    (row : (k,some false) ∈ readings) (t : Timing) (x : Signs) (f : Formula) :
    ¬ByFourth s t k x f := by
  have matched := (tableOK_iff _ _ _).mp audited |>.2.2 _ row
  exact excluded_cannot_trigger faithful
    ((stated_scope_iff k).2.1.mp (of_decide_eq_true matched))

theorem silent_is_distinct :
    (autumnDryness,none) ∈ readings ∧ (autumnDryness,some false) ∉ readings := by decide

#guard !tableOK roster (readings.drop 1) matchesScope
#guard !tableOK roster (readings.set 6 (autumnDryness, some false)) matchesScope
#guard !tableOK roster (readings.set 6 (summerHeat, some false)) matchesScope

end Fourth
end MedicalHarness.Evidence
