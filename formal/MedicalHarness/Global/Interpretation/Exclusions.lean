import MedicalHarness.Global.Interpretation.Scope

/-! 排除证据和缺记分开。撤去前件会影响本支，却未必改变全体规则的结论。 -/
namespace MedicalHarness.Global.Interpretation.Exclusions
open MedicalHarness.Global.Binding MedicalHarness.Global.Joint

variable {A : Type}

/-- 明否合取只需一项明确反证，明否析取则每个分支都须排除。 -/
theorem deny_both (p q : Condition A) (v : Bool → A → Prop) :
    (Condition.both p q).support v false ↔ p.support v false ∨ q.support v false := by
  rfl

theorem deny_either (p q : Condition A) (v : Bool → A → Prop) :
    (Condition.oneOf p q).support v false ↔ p.support v false ∧ q.support v false := by
  rfl

theorem three_exceptions (a b c : A) (v : Bool → A → Prop) :
    (Condition.oneOf (.literal a) (.oneOf (.literal b) (.literal c))).support v false ↔
    v false a ∧ v false b ∧ v false c := by
  rfl

/-- 论及合取时，例外明确成立和例外已被排除不能并存。撤去一项后若还有
    另一项明否，仍可排除同一个例外。 -/
theorem separate (p : Condition A) (v : Bool → A → Prop)
    (coherent : ∀ a, v true a → ¬v false a) :
    p.support v true → ¬p.support v false := by
  induction p with
  | literal a => exact coherent a
  | neg x ih => exact fun n y => ih y n
  | both x y a b => exact fun ⟨px,py⟩ n => n.elim (a px) (b py)
  | oneOf x y a b => exact fun h ⟨nx,ny⟩ => h.elim (fun x => a x nx) (fun y => b y ny)

/-- 仅在明否合取规则内，若另承认本条渴欲饮水必渴，则第二个排除分支不可能。
    仍保留汗出多已经明否时的适用性。 -/
theorem thirst_scope (drinks thirsty notThirsty notProfuse : Prop)
    (link : drinks → thirsty) (ok : thirsty → ¬notThirsty) :
    drinks ∧ (notProfuse ∨ notThirsty) ↔ drinks ∧ notProfuse :=
  ⟨fun h => ⟨h.1,h.2.resolve_right (ok (link h.1))⟩,fun h => ⟨h.1,.inl h.2⟩⟩

theorem missing_branch (r : Law A) (given : A → Prop) (a : A)
    (needed : a ∈ r.needs) (missing : ¬given a) : ¬contains given r.needs :=
  fun ready => missing (ready a needed)

/-- 在有向闭包中，本支前件最终仍不齐且目标并非输入。若目标可推导，
    一定另有某支已实际具备全部前件，不能把这个结论归功于原支。 -/
theorem other_source {rules : Law A → Prop} {given : A → Prop} {goal : A}
    (r : Law A) (unavailable : ¬contains (Derived rules given) r.needs)
    (fresh : ¬given goal) (proof : Derived rules given goal) :
    ∃ q, rules q ∧ q ≠ r ∧ q.gives = some goal ∧ contains (Derived rules given) q.needs := by
  cases proof with
  | input _ h => exact (fresh h).elim
  | step q _ h eq all => exact ⟨q,h,fun e => unavailable (e ▸ all),eq,all⟩

/-- 一条独立路径的相容见证足以否定“每次得出这个目标都须有该证据”的说法。 -/
theorem not_necessary {rules : Law A → Prop} {given : A → Prop} {a goal : A}
    (ok : Safe rules given) (missing : ¬Derived rules given a)
    (via : Derived rules given goal) :
    ¬Forced (fits rules given) (fun m => m goal → m a) :=
  fun h => missing (h.2 _ (canonical ok) via)

/-- 只在单调片段中增给证据。若新输入冲突，无权将冲突列用于必然结论。 -/
theorem supplement {rules : Law A → Prop} {given extra : A → Prop}
    (more : ∀ x, given x → extra x) (safe : Safe rules extra) {a : A}
    (old : Derived rules given a) : Forced (fits rules extra) (fun m => m a) :=
  (forced_iff_derived safe a).mpr (forward_mono more old)

theorem restored {rules : Law A → Prop} {given : A → Prop} (q : Law A)
    (active : rules q) (complete : contains (Derived rules given) q.needs)
    {target : A} (output : q.gives = some target) : Derived rules given target :=
  .step q target active output complete

end MedicalHarness.Global.Interpretation.Exclusions
