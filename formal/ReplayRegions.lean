import MedicalHarness.Global.Solver.Regions

/-! 第 i 个整数的第 j 位表示候选点 i 是否符合第 j 项假设。
    用模型表的 1 基号回放；零保留给无解，须由全域计算证实。 -/
open MedicalHarness.Global.Solver.Regions

def readNats (s : IO.FS.Stream) : IO (List Nat) := do
  let raw ← s.getLine
  if raw.isEmpty then throw (IO.userError "外延证书提前结束")
  let text := raw.trimAscii.toString
  if text.isEmpty then return []
  (text.splitOn " ").mapM fun word =>
    match word.toNat? with
    | some x => pure x
    | none => throw (IO.userError s!"非法自然数 {word}")

def pack (count : Nat) (ids : List Nat) : IO SetBits := do
  let mut points := 0
  for i in ids do
    unless i < count do throw (IO.userError s!"候选点越界 {i}")
    points := points ||| (1 <<< i)
  return points

def verifyOne (models : Array Model) (pools : Pools) (needs : List SetBits) (banned k : Nat) :
    IO Unit := do
  if k > models.size then throw (IO.userError "模型号越界")
  let answer := if k == 0 then none else models[k-1]?
  unless valid pools needs banned answer do throw (IO.userError s!"模型或无解证书不成立 {k}")

def main : IO Unit := do
  let s ← IO.getStdin
  let [n,nd,nt,nm,nc] ← readNats s | throw (IO.userError "外延范围计数缺项")
  let masks ← readNats s
  let params ← readNats s
  unless masks.length == n && params.length == n && masks.all (· < 256) do
    throw (IO.userError "参数列或假设位错误")
  let mut table : Std.HashMap Nat Nat := {}
  let mut i := 0
  let mut bad := Array.replicate 8 0
  for m in masks, p in params do
    let point := (1 : Nat) <<< i
    table := table.insert p (table.getD p 0 ||| point)
    for j in [:8] do
      unless m.testBit j do bad := bad.modify j (· ||| point)
    i := i+1
  let pools := table.toList
  let gates := (List.range 8).zip bad.toList
  let mut needs := []
  for _ in [:nd] do needs := (← pack n (← readNats s)) :: needs
  let mut targets := #[]
  for _ in [:nt] do targets := targets.push (← pack n (← readNats s))
  let mut models := #[]
  for _ in [:nm] do
    let p :: ids ← readNats s | throw (IO.userError "模型缺少参数")
    models := models.push (p,← pack n ids)
  let mut answers := #[]
  for k in [:256] do
    let row :: key :: query ← readNats s | throw (IO.userError "缺少开关行")
    unless row == k && query.length == 2*(8+nt) do throw (IO.userError s!"开关行错漏 {k}")
    let banned := forbidden k gates
    verifyOne models pools needs banned key
    answers := answers.push key
    let q := query.toArray
    for j in [:8+nt] do
      let universal := j < 8
      let region := if universal then bad[j]! else targets[j-8]!
      let y := q[2*j]!
      let z := q[2*j+1]!
      -- 全称成立须避开反例点，交或差非空则必须取到目标点。
      verifyOne models pools (region :: needs) banned (if universal then z else y)
      verifyOne models pools needs (banned ||| region) (if universal then y else z)
  let mut conflicts : List Nat := []
  for _ in [:nc] do
    let k :: drops ← readNats s | throw (IO.userError "缺少极小冲突")
    if k >= 256 || conflicts.contains k || answers[k]! != 0 then
      throw (IO.userError "冲突编号错误")
    let mut pending := drops
    for bit in [:8] do
      if k.testBit bit then
        let key :: rest := pending | throw (IO.userError "漏逐删见证")
        if key == 0 || answers[k ^^^ (1 <<< bit)]! != key then
          throw (IO.userError "撤项仍无模型或证书不对应")
        pending := rest
    unless pending.isEmpty do throw (IO.userError "多余撤项")
    conflicts := k :: conflicts
  for k in [:256] do
    unless (answers[k]! == 0) == conflicts.any (fun c => k &&& c == c) do
      throw (IO.userError s!"冲突超集覆盖不符 {k}")
  unless (← s.getLine).isEmpty do throw (IO.userError "尾部存在未验内容")
  IO.println s!"已回放 256 个开关组合、{nm} 个模型、{nt} 个外延问题、{nc} 组极小冲突。"
