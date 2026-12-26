import MedicalHarness.Global.Solver.Derivations

/-! 正向蕴含支持的覆盖。非法与不相容输入不用于医学结论，由独立读回和整表回放检验。
    此处检查所有支持（连同随后排除的候选）及每条实际推导。 -/
open MedicalHarness.Global.Joint
open MedicalHarness.Global.Solver.Provenance
open MedicalHarness.Global.Solver.Derivations

def ints (s : IO.FS.Stream) : IO Bag := do
  let line ← s.getLine
  if line.isEmpty then throw (IO.userError "充分条件证书意外结束")
  let text := line.trimAscii.toString
  if text.isEmpty then return []
  (text.splitOn " ").mapM fun w =>
    match w.toInt? with
    | some n => pure n
    | none => throw (IO.userError "分项不是整数")

def nats (s : IO.FS.Stream) : IO (List Nat) := do
  (← ints s).mapM fun i => do
    if i < 0 then throw (IO.userError "编号不能为负数")
    return i.toNat

def main : IO Unit := do
  let s ← IO.getStdin
  let [nr,nq] ← nats s | throw (IO.userError "缺少规则与目标数")
  let mut rules : Array (Law Int) := #[]
  for _ in [:nr] do
    let y::body ← ints s | throw (IO.userError "规则空行")
    rules := rules.push ⟨body,if y == 0 then none else some y⟩
  let given ← ints s
  let domain := Std.HashMap.ofList (given.map fun a => (a, ([] : List (Law Int))))
  let mut count := 0
  for _ in [:nq] do
    let goals ← ints s
    let fixed ← ints s
    let extra ← ints s
    let menu : Menu := ⟨extra.foldl (fun d x => d.insert x []) domain, fun _ _ => false, fun _ => false⟩
    let [nu,nc] ← nats s | throw (IO.userError "覆盖数目缺失")
    let mut upper : Std.HashMap Int Choices := {}
    for _ in [:nu] do
      let [x,n] ← ints s | throw (IO.userError "支持列缺项")
      let mut labels := []
      for _ in [:n.toNat] do labels := (← ints s) :: labels
      upper := upper.insert x (.leaf labels)
    let mut cores : Array Core := #[]
    let mut cuts : Std.HashMap Int (List Nat) := {}
    for i in [:nc] do
      let facts ← ints s
      let steps ← nats s
      unless facts.all menu.rows.contains && trace rules (fixed ++ facts) goals steps do
        throw (IO.userError "候选超出声明域或推导缺少前件")
      cores := cores.push ⟨facts,steps,[]⟩
      for x in facts do cuts := cuts.insert x (i :: cuts.getD x [])
      count := count+1
    -- 若空支持已经通过直接推导，任何输入都包含该支持。
    unless cores.any (fun c => c.keys.isEmpty) ||
        closed menu ⟨upper,cores,cuts.map (fun _ ids => .leaf ids)⟩ rules.toList fixed goals do
      throw (IO.userError "存在未覆盖的推导")
  unless (← s.getLine).isEmpty do throw (IO.userError "有未重放的数据")
  IO.println s!"已回放 {nr} 条生效规则、{nq} 个询问、{count} 组正向支持。"
