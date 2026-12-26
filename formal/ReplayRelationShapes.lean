import MedicalHarness.Global.Solver.RelationShapes

/-! 候选和命名域沿用上层试验。每个开关组合逐一检验三对关系的 125 种搭配。
    正号指定一份共同的外延模型。零号要求在每个可能的全局参数下直接验出无解。 -/
open MedicalHarness.Global.Solver.Regions MedicalHarness.Global.Solver.RelationShapes

def readList (s : IO.FS.Stream) : IO (List Nat) := do
  let raw ← s.getLine
  if raw.isEmpty then throw (IO.userError "外延关系证书提前结束")
  let text := raw.trimAscii.toString
  if text.isEmpty then return []
  (text.splitOn " ").mapM fun x =>
    match x.toNat? with
    | some v => pure v
    | none => throw (IO.userError s!"非法整数 {x}")

def pack (n : Nat) (indices : List Nat) : IO Nat := do
  let mut bits := 0
  for i in indices do
    unless i<n do throw (IO.userError "候选越界")
    bits := bits ||| (1 <<< i)
  return bits

def checkOne (s : IO.FS.Stream) : IO Unit := do
  let [n,nd,nm] ← readList s | throw (IO.userError "缺少候选、输入或模型计数")
  let masks ← readList s
  let parameters ← readList s
  let points ← readList s
  unless masks.length == n && parameters.length == n && points.length == n do
    throw (IO.userError "候选列长度不一")
  let mut pools : Std.HashMap Nat Nat := {}
  let mut bad := Array.replicate 8 0
  let mut a := 0
  let mut b := 0
  let mut c := 0
  let mut i := 0
  for m in masks, theta in parameters, abc in points do
    unless m < 256 && abc < 8 do throw (IO.userError "候选取值越界")
    let bit := (1 : Nat) <<< i
    pools := pools.insert theta (pools.getD theta 0 ||| bit)
    for j in [:8] do
      unless m.testBit j do bad := bad.modify j (· ||| bit)
    if abc.testBit 0 then a := a ||| bit
    if abc.testBit 1 then b := b ||| bit
    if abc.testBit 2 then c := c ||| bit
    i := i+1
  let groups := pools.toList
  let violations := (List.range 8).zip bad.toList
  let mut needs := []
  for _ in [:nd] do needs := (← pack n (← readList s)) :: needs
  let mut models : Array Model := #[]
  for _ in [:nm] do
    let p::ids ← readList s | throw (IO.userError "缺少共同参数编号")
    models := models.push (p,← pack n ids)
  let mut count := 0
  for k in [:256] do
    let mask::ids ← readList s | throw (IO.userError "开关行为空")
    unless k==mask && ids.length==125 do throw (IO.userError "遗漏选择或关系")
    let spec : Spec := ⟨needs,forbidden mask violations⟩
    let answers := ids.toArray
    let mut code := 0
    for bc in allShapes do
      for ab in allShapes do
        for ac in allShapes do
          let id := answers[code]!
          if id>nm then throw (IO.userError "模型越界")
          let answer := if id==0 then none else models[id-1]?
          unless validate spec groups a b c bc ab ac answer do
            throw (IO.userError s!"开关 {k} 关系 {code} 的同域模型或排除证明不成立")
          if id != 0 then count := count+1
          code := code+1
  IO.println s!"已回放 32,000 种三对关系组合，{count} 种有共同模型。"

def main : IO Unit := do
  let s ← IO.getStdin
  let [n] ← readList s | throw (IO.userError "缺少读法数")
  unless n>0 do throw (IO.userError "空读法表")
  for _ in [:n] do checkOne s
  unless (← s.getLine).isEmpty do throw (IO.userError "存在未核验的尾部数据")
