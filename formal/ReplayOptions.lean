import MedicalHarness.Global.Solver.Options

/-! 重放真析取见证。给出有向规则、析取条件、各配置的外给域及触发病例的完整模型。 -/
open MedicalHarness.Global.Joint MedicalHarness.Global.Solver.Options

def readInts (s : IO.FS.Stream) : IO (List Int) := do
  let raw ← s.getLine
  if raw.isEmpty then throw (IO.userError "真析取证书提前结束")
  let text := raw.trimAscii.toString
  if text.isEmpty then return []
  (text.splitOn " ").mapM fun word =>
    match word.toInt? with
    | some x => pure x
    | none => throw (IO.userError s!"非法整数 {word}")

def members : List Int → IO (List (Int × Int))
  | [] => pure []
  | a::b::rest => return (a,b) :: (← members rest)
  | [_] => throw (IO.userError "缺少选项排除条件")

def checkOne (s : IO.FS.Stream) : IO Unit := do
  let [nr,no,nm] ← readInts s | throw (IO.userError "缺少律、析取和病例计数")
  unless nr > 0 && no ≥ 0 && nm ≥ 0 do throw (IO.userError "计数错误")
  let mut rules : Array (Law Int) := #[]
  for _ in [:nr.toNat] do
    let x::xs ← readInts s | throw (IO.userError "规则格式错误")
    rules := rules.push ⟨xs,if x == 0 then none else some x⟩
  let mut table : Blocks := {}
  let mut choices : List Choice := []
  for _ in [:no.toNat] do
    let x::j::ps ← readInts s | throw (IO.userError "缺少析取触发项")
    unless j ≥ 0 do throw (IO.userError "非法拒绝律编号")
    let some denial := rules[j.toNat]? | throw (IO.userError "全拒绝条件未入表")
    let pairs ← members ps
    unless pairs.length ≥ 2 do throw (IO.userError "析取分支不足")
    for (a,b) in pairs do table := table.insert a b
    choices := ⟨x,pairs,denial⟩ :: choices
  unless compatible table rules.toList choices do throw (IO.userError "不能沿用原闭包的冲突覆盖")
  let domain ← readInts s
  if domain.any (fun x => table.contains (-x)) then throw (IO.userError "输入可直接否定候选")
  let mut columns : MedicalHarness.Global.Replay.Columns := {}
  for i in [:nm.toNat] do
    let given ← readInts s
    let facts ← readInts s
    unless witnessed given facts choices do throw (IO.userError s!"病例 {i} 析取未实现或有正反冲突")
    for a in facts do columns := columns.insert a (i :: columns.getD a [])
  for h : j in [:rules.size] do
    unless MedicalHarness.Global.Replay.back columns rules[j] do
      throw (IO.userError s!"病例补全后未满足第 {j} 条律")
  IO.println s!"已回放 {nr} 条约束、{no} 项真析取和 {nm} 个触发病例。"

def main : IO Unit := do
  let s ← IO.getStdin
  let [n] ← readInts s | throw (IO.userError "缺少配置数量")
  unless n > 0 do throw (IO.userError "至少需要一个配置")
  for _ in [:n.toNat] do checkOne s
  unless (← s.getLine).isEmpty do throw (IO.userError "尾部存在遗漏的内容")
