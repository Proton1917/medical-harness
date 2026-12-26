import MedicalHarness.Research

/-! 温病各篇按本条用语拆出前提和结论。词组是本条的证据槽，不作全书词义等价。 -/
namespace MedicalHarness.Studies.WBCore
open MedicalHarness.Export

/-- 一条路径的证据要齐备。结论列表表示可分别成立的选项，合用写在同一项。 -/
structure Path where
  line : Nat
  needs : List String
  options : List String
  deriving DecidableEq

/-- 输入是有据的陈述；无此记录仅表示本路径缺证。 -/
def matchesPath (r : Path) (given : List String) : Bool :=
  r.needs.all given.contains

def answers (r : Path) (given : List String) :=
  if matchesPath r given then r.options else []

theorem matches_iff (r : Path) (g : List String) :
    matchesPath r g = true ↔ ∀ a ∈ r.needs, a ∈ g := by
  simp [matchesPath]

theorem answers_iff (r : Path) (g : List String) (a : String) :
    a ∈ answers r g ↔ (∀ x ∈ r.needs, x ∈ g) ∧ a ∈ r.options := by
  unfold answers
  split
  · rename_i h
    exact ⟨fun p => ⟨(matches_iff r g).mp h,p⟩, And.right⟩
  · rename_i h
    simp [show ¬ (∀ x ∈ r.needs, x ∈ g) from mt (matches_iff r g).mpr h]

theorem missing (r : Path) (g : List String) (x : String)
    (required : x ∈ r.needs) (absent : x ∉ g) : answers r g = [] := by
  exact if_neg (fun h => absent ((matches_iff r g).mp h x required))

theorem restore (r : Path) : answers r r.needs = r.options :=
  if_pos ((matches_iff r _).mpr fun _ h => h)

/-- 对表内每行独立校验前提非空、选项非空，各自无重复。 -/
def usable (r : Path) : Bool :=
  !r.needs.isEmpty && !r.options.isEmpty && decide r.needs.Nodup && decide r.options.Nodup

def valid (table : List Path) := table.all usable

theorem trial {table : List Path} (checked : valid table = true) (r : Path) (member : r ∈ table) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] := by
  have ok := List.all_eq_true.mp checked r member
  simp [usable] at ok
  refine ⟨by rw [restore]; exact ok.1.1.2, fun x h => missing r _ x h ?_⟩
  simp

/-- 指定可选项与必须合用分开；选定一个结论不能强制另一个同时成立。 -/
def Realizes (r : Path) (g actual : List String) :=
  ∃ a ∈ answers r g, a ∈ actual

theorem alternatives {r : Path} {g : List String} {a b : String}
    (h : a ∈ answers r g) (k : b ∈ answers r g) (ne : a ≠ b) :
    (Realizes r g [a] ∧ b ∉ [a]) ∧ (Realizes r g [b] ∧ a ∉ [b]) := by
  exact ⟨⟨⟨a,h,by simp⟩,by simp [Ne.symm ne]⟩, ⟨⟨b,k,by simp⟩,by simp [ne]⟩⟩

def describe (r : Path) := Json.obj [
  ("line", .num r.line), ("requires", .strings r.needs), ("options", .strings r.options),
  ("full", .strings (answers r r.needs)),
  ("omit_one", .array (r.needs.map fun x =>
    Json.obj [("omitted", .str x), ("remaining_answers", .strings (answers r (r.needs.filter (· != x))))]))]

def describeAll (rs : List Path) := Json.rows (rs.map describe)

end MedicalHarness.Studies.WBCore

