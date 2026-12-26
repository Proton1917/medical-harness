import MedicalHarness.Global.Replay

/-! 真析取要求有可取且实际在模型中的成员。这里只补全命题原有的语气。
    例如「可」的分支补入许可，不能据此断言已做过对应处置。 -/
namespace MedicalHarness.Global.Solver.Options
open MedicalHarness.Global.Joint

structure Choice where
  trigger : Int
  members : List (Int × Int)
  denial : Law Int

def realizes (m : Int → Prop) (o : Choice) :=
  m o.trigger → ∃ p ∈ o.members, m p.1 ∧ ¬m p.2

abbrev Blocks := Std.HashMap Int Int

/-- 各分支必须有唯一的排除条件。触发项和排除条件不因本次补值增加。
    若所有分支都被阻挡，旧表已有相应的拒绝律。 -/
def shape (t : Blocks) (o : Choice) :=
  !t.contains o.trigger && o.denial.gives.isNone &&
  (o.denial.needs.all fun x => x == o.trigger || o.members.any fun p => p.2 == x) &&
  o.members.all fun p => t[p.1]? == some p.2 && !t.contains p.2 && !t.contains (-p.1)

/-- 允许已有规则提到候选，但要求同一前件中也有排除它的条件。 -/
def guarded (t : Blocks) (r : Law Int) :=
  (r.gives.all fun x => !t.contains (-x)) &&
  r.needs.all fun x => (t[x]?).all r.needs.contains

def compatible (t : Blocks) (rules : List (Law Int)) (options : List Choice) :=
  rules.all (guarded t) && options.all (shape t)

variable {t : Blocks} {rules : Law Int → Prop} {given m : Int → Prop} {ops : Choice → Prop}

/-- 这里只为存在性构造一个见证。模型可以只选择一项。 -/
def extend (ops : Choice → Prop) (m : Int → Prop) (x : Int) : Prop :=
  m x ∨ ∃ o, ops o ∧ m o.trigger ∧ ∃ b, (x,b) ∈ o.members ∧ ¬m b

theorem addition (typed : ∀ o, ops o → shape t o) (x : Int)
    (yes : extend ops m x) (no : ¬m x) :
    ∃ b, t[x]? = some b ∧ b ∉ t ∧ -x ∉ t ∧ ¬m b := by
  obtain ⟨o,ho,_,b,hb,n⟩ := yes.resolve_left no
  have h := typed o ho
  rw [shape, Bool.and_eq_true] at h
  have p := List.all_eq_true.mp h.2 (x,b) hb
  simp at p
  exact ⟨b,p.1.1,p.1.2,p.2,n⟩

theorem unchanged (typed : ∀ o, ops o → shape t o) {x : Int}
    (outside : x ∉ t) (yes : extend ops m x) : m x := by
  apply Classical.byContradiction
  intro n
  obtain ⟨b,h,_⟩ := addition typed x yes n
  simp [Std.HashMap.getElem?_eq_none outside] at h

theorem still_obeys (typed : ∀ o, ops o → shape t o)
    (r : Law Int) (check : guarded t r) (old : obey m r) :
    obey (extend ops m) r := by
  intro ready
  have before : contains m r.needs := by
    intro x hx
    apply Classical.byContradiction
    intro n
    obtain ⟨b,h,absent,_,blocked⟩ := addition typed x (ready x hx) n
    rw [guarded,Bool.and_eq_true] at check
    have member := List.all_eq_true.mp check.2 x hx
    have need : b ∈ r.needs := by simpa [h,Option.all] using member
    exact blocked (unchanged typed absent (ready b need))
  obtain ⟨b,h,hb⟩ := old before
  exact ⟨b,h,Or.inl hb⟩

theorem meets_choice (typed : ∀ o, ops o → shape t o)
    (o : Choice) (enabled : ops o) (old : obey m o.denial) :
    realizes (extend ops m) o := by
  have h := typed o enabled
  simp only [shape,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at h
  intro yes
  have trigger : m o.trigger := unchanged typed (by simpa using h.1.1.1) yes
  apply Classical.byContradiction
  intro n
  have all : contains m o.denial.needs := by
    intro a ha
    have hah := List.all_eq_true.mp h.1.2 a ha
    rcases Bool.or_eq_true_iff.mp hah with q | q
    · exact (of_decide_eq_true (by simpa using q) : a = o.trigger).symm ▸ trigger
    obtain ⟨⟨x,b⟩,hm,p⟩ := List.any_eq_true.mp q
    have eq : b = a := by simpa using p
    subst a
    apply Classical.byContradiction
    intro hb
    have outside : b ∉ t := by
      have row := List.all_eq_true.mp h.2 (x,b) hm
      simp at row
      exact row.1.2
    exact n ⟨(x,b),hm,Or.inr ⟨o,enabled,trigger,b,hm,hb⟩,
      fun e => hb (unchanged typed outside e)⟩
  obtain ⟨_,bad,_⟩ := old all
  simp [h.1.1.2] at bad

theorem clean_closure (initial : ∀ a, given a → -a ∉ t)
    (guard : ∀ r, rules r → guarded t r) (a : Int) (h : Derived rules given a) :
    -a ∉ t := by
  cases h with
  | input a ha => exact initial a ha
  | step r a hr head _ =>
    have check := guard r hr
    rw [guarded,Bool.and_eq_true] at check
    simpa [head,Option.all] using check.1

theorem still_consistent (typed : ∀ o, ops o → shape t o)
    (clean : ∀ a, m a → -a ∉ t) (old : Replay.consistent m) :
    Replay.consistent (extend ops m) := by
  have forward : ∀ a, extend ops m a → ¬m (-a) := by
    intro a ha na
    by_cases h : m a
    · exact old a h na
    obtain ⟨_,matchKey,_⟩ := addition typed a ha h
    have outside : a ∉ t := by simpa using clean (-a) na
    simp [Std.HashMap.getElem?_eq_none outside] at matchKey
  intro a ha hn
  obtain ⟨_,_,_,outside,_⟩ := addition typed a ha
    (fun h => forward (-a) hn (by simpa using h))
  exact forward a ha (unchanged typed outside hn)

/-- 该条件逐条核验后，对任意保留的有向子理论、任意不含候选反面的输入都成立。
    选择项启用时，须同时保留原表中相应的全阻挡拒绝律。 -/
theorem conservative (allRules : List (Law Int)) (allChoices : List Choice)
    (checked : compatible t allRules allChoices)
    (selected : ∀ r, rules r → r ∈ allRules)
    (enabled : ∀ o, ops o → o ∈ allChoices ∧ rules o.denial)
    (initial : ∀ a, given a → -a ∉ t) :
    (∃ v, fits rules given v ∧ Replay.consistent v) ↔
    ∃ v, fits rules given v ∧ Replay.consistent v ∧ ∀ o, ops o → realizes v o := by
  constructor
  · rintro ⟨v,h,valid⟩
    rw [compatible,Bool.and_eq_true] at checked
    have typed := fun o ho => List.all_eq_true.mp checked.2 o (enabled o ho).1
    have guard := fun r hr => List.all_eq_true.mp checked.1 r (selected r hr)
    have base := canonical ((joint_iff rules given).mp ⟨v,h⟩)
    have safe : Replay.consistent (Derived rules given) :=
      fun a ha hn => valid a (least h ha) (least h hn)
    refine ⟨extend ops (Derived rules given), ⟨?_,?_⟩, ?_, ?_⟩
    · exact fun a ha => Or.inl (base.1 a ha)
    · exact fun r hr => still_obeys typed r (guard r hr) (base.2 r hr)
    · exact still_consistent typed (clean_closure initial guard) safe
    · exact fun o ho => meets_choice typed o ho (base.2 _ (enabled o ho).2)
  · rintro ⟨v,h,k,_⟩
    exact ⟨v,h,k⟩

/-- 检查可达性时，前件本身也要经过候选反面检查。
    对同一输入，加入真实析取前后的可达性相同。 -/
theorem reachability (allRules : List (Law Int)) (allChoices : List Choice)
    (checked : compatible t allRules allChoices)
    (selected : ∀ r, rules r → r ∈ allRules)
    (enabled : ∀ o, ops o → o ∈ allChoices ∧ rules o.denial)
    (initial : ∀ a, given a → -a ∉ t) (body : List Int) (clean : ∀ a ∈ body, -a ∉ t) :
    (∃ v, fits rules given v ∧ Replay.consistent v ∧ contains v body) ↔
    ∃ v, fits rules given v ∧ Replay.consistent v ∧ contains v body ∧
      ∀ o, ops o → realizes v o := by
  let joint := fun a => given a ∨ a ∈ body
  have pred : ∀ a, joint a → -a ∉ t := fun a h => h.elim (initial a) (clean a)
  constructor
  · rintro ⟨v, ⟨h,obeyed⟩, consistent, has⟩
    have base : fits rules joint v := ⟨fun a p => p.elim (h a) (has a),obeyed⟩
    obtain ⟨w,hw,ws,all⟩ :=
      (conservative allRules allChoices checked selected enabled pred).mp ⟨v,base,consistent⟩
    exact ⟨w,⟨fun a ha => hw.1 a (.inl ha),hw.2⟩,ws,fun a ha => hw.1 a (.inr ha),all⟩
  · rintro ⟨v,h,c,hb,_⟩
    exact ⟨v,h,c,hb⟩

/-- 原表中的「非任一」和「逐项禁止」均已展开为蕴含。 -/
theorem every_member (rules : Law Int → Prop) (given v : Int → Prop)
    (trigger : Int) (members : List Int)
    (sent : ∀ x ∈ members, rules ⟨[trigger],some x⟩)
    (ok : fits rules given v) (active : v trigger) :
    ∀ x ∈ members, v x := by
  intro x hx
  obtain ⟨y,h,hy⟩ := ok.2 _ (sent x hx) (by simpa [contains] using active)
  exact (Option.some.inj h).symm ▸ hy

def witnessed (given facts : List Int) (ops : List Choice) :=
  given.all facts.contains && (facts.all fun x => !facts.contains (-x)) &&
  ops.all fun o => !facts.contains o.trigger ||
    o.members.any fun p => facts.contains p.1 && !facts.contains p.2

theorem witness_sound (given facts : List Int) (choices : List Choice)
    (ok : witnessed given facts choices) :
    contains (· ∈ facts) given ∧ Replay.consistent (· ∈ facts) ∧
    ∀ o ∈ choices, realizes (· ∈ facts) o := by
  simp only [witnessed, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true] at ok
  refine ⟨ok.1.1, ?_, ?_⟩
  · intro x hx hn
    simpa [hn] using ok.1.2 x hx
  · intro o ho active
    obtain ⟨p,hp,hit,n⟩ := (ok.2 o ho).resolve_left (by simp [active])
    exact ⟨p,hp,hit,by simpa using n⟩

end MedicalHarness.Global.Solver.Options
