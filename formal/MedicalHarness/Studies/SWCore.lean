import MedicalHarness.Research

/-! 《素问》条件表。项目中已有专用模型的主题仍沿用原定义。
这里的原子是带角色的局部标记。每题以自己的表解释，跨表没有隐式转移。 -/
namespace MedicalHarness.Studies.SWCore
open MedicalHarness.Export

inductive Axis where
  | group | time | site | side | degree | sign | absence | context | event | effect
  | action | ban | advice | relation | analogy | role | title | kind | direction
  | before | after | expected | question | number | stage | cause | subject | function
  deriving DecidableEq, Repr

def Axis.label : Axis → String
  | .group => "人群" | .time => "时点" | .site => "部位" | .side => "侧别"
  | .degree => "程度" | .sign => "表现" | .absence => "明言无" | .context => "条件"
  | .event => "事件" | .effect => "后果" | .action => "动作" | .ban => "禁令"
  | .advice => "所宜" | .relation => "对应" | .analogy => "比拟" | .role => "职责"
  | .title => "名称" | .kind => "类别" | .direction => "方向" | .before => "先"
  | .after => "后" | .expected => "预期" | .question => "问句" | .number => "数量"
  | .stage => "阶段" | .cause => "所因" | .subject => "对象" | .function => "功能"

structure Fact where
  axis : Axis
  label : String
  deriving DecidableEq, Repr

structure Rule where
  line : Nat
  needs : List Fact
  gives : Fact
  deriving DecidableEq, Repr

/-- 触发只需本行条件全见。不给缺项补否定，不把输出自动接作另一表输入。 -/
def run (table : List Rule) (obs : List Fact) : List Fact :=
  (table.filter fun r => r.needs.all (fun a => obs.contains a)).map (·.gives)

def Valid (table : List Rule) (obs : List Fact) (m : Fact → Prop) :=
  ∀ r ∈ table, (∀ x ∈ r.needs, x ∈ obs) → m r.gives

theorem soundComplete {table : List Rule} {obs : List Fact} {f : Fact} :
    f ∈ run table obs ↔ ∃ r ∈ table, (∀ x ∈ r.needs, x ∈ obs) ∧ r.gives = f := by
  simp [run, and_assoc]

theorem coherent (table : List Rule) (obs : List Fact) :
    Valid table obs (· ∈ run table obs) :=
  fun r hr h => soundComplete.mpr ⟨r,hr,h,rfl⟩

theorem entails {table : List Rule} {obs : List Fact} {f : Fact} :
    (∀ m, Valid table obs m → m f) ↔ f ∈ run table obs := by
  refine ⟨fun h => h _ (coherent table obs), ?_⟩
  intro h m hm
  obtain ⟨r,hr,hx,rfl⟩ := soundComplete.mp h
  exact hm r hr hx

/-- 缺证时只改变目标项，其他判断逐项相同。 -/
def OpenAt (table : List Rule) (obs : List Fact) (f : Fact) :=
  ∃ m n, Valid table obs m ∧ Valid table obs n ∧ m f ∧ ¬n f ∧
    ∀ x, x ≠ f → (m x ↔ n x)

theorem undecided {table : List Rule} {obs : List Fact} {f : Fact}
    (h : f ∉ run table obs) : OpenAt table obs f := by
  refine ⟨fun x => x = f ∨ x ∈ run table obs, _, fun r hr hx =>
    Or.inr (coherent table obs r hr hx), coherent table obs, Or.inl rfl, h, ?_⟩
  intro x ne
  simp [ne]

theorem monotone {table : List Rule} {obs extra : List Fact} (h : obs ⊆ extra) :
    run table obs ⊆ run table extra := by
  intro f hf
  obtain ⟨r, hr, hx, rfl⟩ := soundComplete.mp hf
  exact soundComplete.mpr ⟨r,hr,fun x h' => h (hx x h'),rfl⟩

def Fact.export (f : Fact) := Json.obj [("角色", Json.str f.axis.label), ("显示名", Json.str f.label)]

def records (table : List Rule) (cases : List (List Fact)) :=
  Json.obj [("条件表", Json.array (table.map fun r => Json.obj [
    ("行", Json.num r.line), ("前提", Json.array (r.needs.map Fact.export)),
    ("判断", r.gives.export)])), ("对照", Json.array (cases.map fun obs => Json.obj [
      ("输入", Json.array (obs.map Fact.export)), ("本表触发", Json.array ((run table obs).map Fact.export))]))]

end MedicalHarness.Studies.SWCore
