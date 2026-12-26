import MedicalHarness.SemanticRecords
import MedicalHarness.Global.Semantics.Formula

/-! 对同一输入严格保留版本 3 的出处判断。条件在各补全中有真值，规则只有在给齐
    明示依据时才用于引用。补全中的额外取值不能变成输入证据。 -/
namespace MedicalHarness.Global.Legacy
open MedicalHarness.Semantics

abbrev ReportAtom := Sum String Claim

def guardFormula (e : Semantics.Evidence) : Formula String :=
  .conj (.all e.present fun t => .atom t) (.all e.absent fun t => .neg (.atom t))

theorem guards (e : Semantics.Evidence) (v : World) :
    (guardFormula e).Holds v ↔ Fits v e := by
  simp [guardFormula,Formula.Holds,Fits]

def completions (e : Semantics.Evidence) : Theory World :=
  fun v => (guardFormula e).Holds v

theorem completions_iff (e : Semantics.Evidence) :
    Possible (completions e) ↔ e.Consistent := by
  simp only [Possible,completions,guards,has_world]

theorem local_support (r : Item) (ctx : Frame) (e : Semantics.Evidence) :
    evaluate r ctx e = .supported ↔ ctx = r.frame ∧ r.claim.mode.assertive = true ∧
      Possible (completions r.guard) ∧ Forced (completions e) (completions r.guard) := by
  rw [applies_iff,Forced,completions_iff,completions_iff]
  simp only [completions,guards]
  exact and_congr_right fun _ => and_congr_right fun _ => and_left_comm

theorem local_unknown {r : Item} {e : Semantics.Evidence}
    (unknown : evaluate r r.frame e = .unknown) :
    Underdetermined (completions e) (completions r.guard) := by
  simp only [Underdetermined,Reachable,completions,guards]
  exact missing_is_underdetermined unknown

theorem local_blocked {r : Item} {e : Semantics.Evidence}
    (blocked : evaluate r r.frame e = .blocked) :
    ¬Reachable (completions e) (completions r.guard) := by
  simp only [Reachable,completions,guards]
  exact blocked_excludes blocked

/-- 结论的原有语气是报告原子的一部分。即便两种语气并列，仍须逐项保存。 -/
def encode (rs : List Item) (ctx : Frame) (e : Semantics.Evidence) : Formula ReportAtom :=
  .conj
    (.conj (.all e.present fun t => .atom (.inl t))
      (.all e.absent fun t => .neg (.atom (.inl t))))
    (.all ((rulesFor rs ctx).filter fun r => Evidence.applies r e.literals)
      fun r => .atom (.inr r.conclusion))

def conditions (v : ReportAtom → Prop) : World := fun t => v (.inl t)
def reported (v : ReportAtom → Prop) (c : Claim) := v (.inr c)

theorem encode_iff (rs : List Item) (ctx : Frame) (e : Semantics.Evidence)
    (v : ReportAtom → Prop) :
    (encode rs ctx e).Holds v ↔ Fits (conditions v) e ∧
      Evidence.Valid (rulesFor rs ctx) e.literals (reported v) := by
  simp [encode,Formula.Holds,Fits,conditions,reported,Evidence.Valid,Evidence.applies_iff]

/-- 这里逆向扩展的是任一符合旧表的报告模型，只需输入自身相容。 -/
theorem all_reports_preserved (rs : List Item) (ctx : Frame) {e : Semantics.Evidence}
    (ok : e.Consistent) :
    ExactProjection (Evidence.Valid (rulesFor rs ctx) e.literals)
      (fun v => (encode rs ctx e).Holds v) reported := by
  obtain ⟨w,hw⟩ := (has_world e).mpr ok
  intro m
  constructor
  · intro h
    exact ⟨Sum.elim w m,(encode_iff _ _ _ _).mpr ⟨hw,h⟩,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ((encode_iff _ _ _ _).mp h).2

theorem all_inputs_extend (rs : List Item) (ctx : Frame) :
    Uniform Semantics.Evidence.Consistent
      (fun (_ : Unit) e v => (encode rs ctx e).Holds v) := by
  refine ⟨(),fun e ok => ?_⟩
  obtain ⟨v,h,_⟩ := (all_reports_preserved rs ctx ok _).mp
    (Evidence.witness (rulesFor rs ctx) e.literals)
  exact ⟨v,h⟩

theorem conclusion_iff (rs : List Item) (ctx : Frame) {e : Semantics.Evidence}
    (ok : e.Consistent) (c : Claim) :
    c ∈ conclude rs ctx e ↔ Forced (fun v => (encode rs ctx e).Holds v) (fun v => reported v c) := by
  rw [all_models rs ctx ok]
  refine Iff.trans ?_ (projection_forced (all_reports_preserved rs ctx ok) (fun m => m c))
  exact ⟨fun h => ⟨⟨_,Evidence.witness _ _⟩,h⟩,fun h => h.2⟩

/-- 对同一条旧表记录，返回结论与新编译后所有赋值一致，包含空证据与不相容输入。 -/
theorem single_iff (a : SemanticRecords.Entry) (ctx : Frame) (e : Semantics.Evidence) (c : Claim) :
    infer a.item ctx e = some c ↔
      Forced (fun v => (encode [a.item] ctx e).compile.eval v = true)
        (fun v => v (.inr c) = true) := by
  refine Iff.trans ?_ (projection_forced (Formula.exact_projection (encode [a.item] ctx e))
    (fun v => reported v c))
  by_cases ok : e.Consistent
  · rw [← conclusion_iff _ _ ok]
    simp [conclude]
  · constructor
    · intro h
      exact (ok (preserves_claim h).2.2.2.1).elim
    · rintro ⟨⟨v,h⟩,_⟩
      exact (ok ((has_world e).mp ⟨_,((encode_iff _ _ _ _).mp h).1⟩)).elim


/-- 只把待验报告设为假，检查它是否确实受本项强制。 -/
def probe (e : Semantics.Evidence) (target : Claim) : ReportAtom → Bool
  | .inl t => decide (t ∈ e.present)
  | .inr c => decide (c ≠ target)

theorem probe_iff (r : Item) (ctx : Frame) {e : Semantics.Evidence}
    (ok : e.Consistent) :
    (encode [r] ctx e).compile.eval (probe e r.claim) = true ↔ evaluate r ctx e ≠ .supported := by
  rw [Formula.compile_iff, encode_iff, ne_eq, applies_iff, ← extends_iff_all ok]
  have w : Fits (conditions (reflectVal (probe e r.claim))) e := by
    simp [Fits,conditions,reflectVal,probe]
    exact fun t n p => ok t p n
  simp only [w,true_and]
  simp [Evidence.Valid,rulesFor,reported,reflectVal,probe,
    Semantics.Evidence.coherent_iff,ok]
  constructor
  · intro h f a g ext
    exact h _ f a g rfl ((supports_iff r e).mpr ext) rfl
  · rintro h _ f a g rfl ext _
    exact h f a g ((supports_iff r e).mp ext)

def replay (r : Item) (ctx : Frame) (e : Semantics.Evidence) : Option Claim :=
  if e.coherent && !(encode [r] ctx e).compile.eval (probe e r.claim) then some r.claim else none

theorem replay_eq (r : Item) (ctx : Frame) (e : Semantics.Evidence) :
    replay r ctx e = infer r ctx e := by
  by_cases ok : e.Consistent
  · simp [replay,infer,Semantics.Evidence.coherent_iff,ok,
      ← Bool.not_eq_true,probe_iff r ctx ok]
  · have notSupported : evaluate r ctx e ≠ .supported :=
      fun h => ok ((applies_iff _ _ _).mp h).2.2.1
    simp [replay,infer,Semantics.Evidence.coherent_iff,ok,notSupported]


/-- 与版本 3 同输入运行，含所有主动撤证、反转和语境替换。 -/
def audit (idx : Inventory.Index) (tables : SemanticRecords.Tables) : IO Unit := do
  let mut total := 0
  let mut asserted := 0
  let mut removed := 0
  let mut reversed := 0
  let mut shifted := 0
  for loc in idx.locations do
    let rows := tables.entries.getD loc.key #[]
    for i in [:rows.size] do
      let some row := rows[i]? | throw (IO.userError s!"缺少分项 {loc.key}@{i+1}")
      let r := row.item
      let check := fun ctx e => decide (replay r ctx e = infer r ctx e)
      let miss := if r.claim.mode.assertive then omissions r.guard else []
      let flip := if r.claim.mode.assertive then reversals r.guard else []
      let other := changes r.frame
      unless check r.frame r.guard && miss.all (check r.frame) && flip.all (check r.frame) &&
          other.all (fun ctx => check ctx r.guard) do
        throw (IO.userError s!"全局语义与原分项不符 {loc.key}@{i+1} {row.start}–{row.stop}")
      total := total + 1
      if (replay r r.frame r.guard).isSome then asserted := asserted + 1
      removed := removed + miss.length
      reversed := reversed + flip.length
      shifted := shifted + other.length
  -- 审计在解释器中执行。直接遍历表，避免 List.sum 随正文行数增加调用栈。
  let expected := tables.entries.fold (fun n _ rows => n + rows.size) 0
  unless total > 0 && total == expected do
    throw (IO.userError "原分项与全局语义的核对范围不完整")
  IO.println s!"全局语义逐项比对 {total} 项，原语气可返回 {asserted} 项，仅回查 {total-asserted} 项。撤证 {removed} 次，反转 {reversed} 次，换语境 {shifted} 次。"

end MedicalHarness.Global.Legacy
