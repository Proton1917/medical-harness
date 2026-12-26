import MedicalHarness.Global.Replay

/-! 接收正式 JSON 独立读回的有向约束、候选模型、输入和反证序列。命令由 verify.py 调用。
    文件读入属运行检查，所用判据的可靠性见 Global.Replay。 -/
open MedicalHarness.Global.Joint MedicalHarness.Global.Replay

def ints (h : IO.FS.Stream) : IO (List Int) := do
  let line ← h.getLine
  if line.isEmpty then throw (IO.userError "证书意外结束")
  let s := line.trimAscii.toString
  if s.isEmpty then return []
  (s.splitOn " ").mapM fun token =>
    match token.toInt? with
    | none => throw (IO.userError s!"非法整数 {token}")
    | some n => pure n

def nonnegative (j : Int) : IO Nat := do
  if j < 0 then throw (IO.userError "索引为负")
  return j.toNat

def replayOne (h : IO.FS.Stream) : IO Unit := do
  let [nr,nm,nt] ← ints h | throw (IO.userError "需给出约束、模型、反证三项计数")
  unless nr > 0 && nm > 0 && nt ≥ 0 do throw (IO.userError "空的验证集")
  let mut rules := #[]
  for j in [:nr.toNat] do
    let x::xs ← ints h | throw (IO.userError s!"缺少规则 {j}")
    if xs.isEmpty || xs.contains 0 then throw (IO.userError "前件空缺或误用假命题")
    rules := rules.push (⟨xs,if x == 0 then none else some x⟩ : Law Int)
  let mut m : Columns := {}
  for i in [:nm.toNat] do
    let observed ← ints h
    let facts ← ints h
    let fs := Std.HashSet.ofList facts
    if fs.contains 0 || fs.size != facts.length || !observed.all fs.contains then
      throw (IO.userError s!"第 {i} 个模型遗漏输入或含非法值")
    for a in facts do
      if fs.contains (-a) then throw (IO.userError s!"第 {i} 个模型正反同见 {a}")
      m := m.insert a (i :: m.getD a [])
  let ix := index m
  for h' : j in [:rules.size] do
    if !indexedBack m ix rules[j] then throw (IO.userError s!"模型没有满足第 {j} 条约束")
  for i in [:nt.toNat] do
    let facts ← ints h
    let proof ← (← ints h).mapM nonnegative
    unless trace rules facts proof do throw (IO.userError s!"第 {i} 组反证未通过")
  IO.println s!"已回放 {nr} 条约束、{nm} 个模型、{nt} 组反证。"

def main : IO Unit := do
  let input ← IO.getStdin
  let [n] ← ints input | throw (IO.userError "未指定配置总数")
  unless n > 0 do throw (IO.userError "空的配置表")
  for _ in [:n.toNat] do replayOne input
  unless (← input.getLine).isEmpty do throw (IO.userError "尾部存在未回放的内容")
