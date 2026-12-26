import MedicalHarness.Global.Solver.Provenance

/-! 输入开关、分组律、上界、反证和删项见证来自独立读回后的原表。
    运行检查使用的判据已在 Provenance.streamed_cover 中证明。 -/
open MedicalHarness.Global.Joint MedicalHarness.Global.Solver.Provenance

def readInts (s : IO.FS.Stream) : IO (List Int) := do
  let raw ← s.getLine
  if raw.isEmpty then throw (IO.userError "覆盖证书提前结束")
  let text := raw.trimAscii.toString
  if text.isEmpty then return []
  (text.splitOn " ").mapM fun word =>
    match word.toInt? with
    | some x => pure x
    | none => throw (IO.userError s!"非法整数 {word}")

def readCounts (s : IO.FS.Stream) : IO (List Nat) := do
  (← readInts s).mapM fun i => do
    if i < 0 then throw (IO.userError "出现负数索引")
    return i.toNat

abbrev Limits := Std.HashMap Int (Int × Int × Int)

def invalid (limits : Limits) (a b : Int) : Bool :=
  a == -b || (a != b && match limits[a]?, limits[b]? with
    | some (1,x,_), some (1,y,_) => x != y
    | some (2,x,y), some (2,u,v) => x == v && y == u
    | some (i,x,y), some (j,u,v) => i >= 3 && i == j && (y < u || v < x)
    | _, _ => false)

/-- 用出现最频繁的开关分支，提取所有同支共有的开关。停止继续划分时，
    仍将所有剩余选择交给同一覆盖判据。 -/
def factor : Nat → Family → Choices
  | 0, gs => .leaf gs
  | fuel+1, gs => Id.run do
    if gs.length ≤ 16 then return .leaf gs
    let mut freq : Std.HashMap Int Nat := {}
    let mut high := 0
    let mut split := 0
    for g in gs do
      for a in g do
        let n := freq.getD a 0 + 1
        freq := freq.insert a n
        if n > high then
          high := n
          split := a
    if high ≤ 1 then return .leaf gs
    let (yes,no) := gs.partition (·.contains split)
    let some first := yes.head? | return .leaf gs
    let common := first.filter (fun a => yes.all (·.contains a))
    let rest := yes.map (fun g => g.filter (fun a => !common.contains a))
    return .fork common (factor fuel rest) (factor fuel no)

/-- 每个候选只挂到一个罕见开关，所有候选都含的开关是整桶的必要条件。
    达到分桶深度后仍逐个检查剩余编号。任何命中都要回查完整反证。 -/
def cutIndex (cores : Array Core) : Nat → List Nat → Cuts
  | 0, ids => .leaf ids
  | fuel+1, ids => Id.run do
    let size := ids.length
    if size ≤ 12 then return .leaf ids
    let mut freq : Std.HashMap Int Nat := {}
    for j in ids do
      for a in ((cores[j]?).map Core.keys).getD [] do freq := freq.insert a (freq.getD a 0 + 1)
    let mut buckets : Std.HashMap Int (List Nat) := {}
    for j in ids do
      let mut low := size
      let mut split := 0
      for a in ((cores[j]?).map Core.keys).getD [] do
        let n := freq.getD a size
        if n < low then
          low := n
          split := a
      if low == size then return .leaf ids
      buckets := buckets.insert split (j :: buckets.getD split [])
    let mut tree : Cuts := .leaf []
    for (a,items) in buckets do tree := .fork a (cutIndex cores fuel items) tree
    for (a,n) in freq do
      if n == size then tree := .fork a tree (.leaf [])
    return tree

def checkOne (s : IO.FS.Stream) : IO Unit := do
  let nl::nf::nr::nu::nc::extra ← readCounts s | throw (IO.userError "覆盖范围计数错误")
  if extra.length > 1 then throw (IO.userError "额外的覆盖计数")
  let mut limits : Limits := {}
  for _ in [:nl] do
    let [a,k,x,y] ← readInts s | throw (IO.userError "输入限制格式错误")
    limits := limits.insert a (k,x,y)
  let mut menu : Std.HashMap Int (List (Law Int)) := {}
  let mut upper : Std.HashMap Int Choices := {}
  let given ← readInts s
  if given.length != nf then throw (IO.userError "输入域大小错误")
  for a in given do
    menu := menu.insert a [⟨[], some a⟩]
    upper := upper.insert a (.leaf [[a]])
  for _ in [:nr] do
    let k::head::body ← readInts s | throw (IO.userError "律表格式错误")
    let rule : Law Int := ⟨body, if head == 0 then none else some head⟩
    menu := menu.insert k (rule :: menu.getD k [])
    if head != 0 then upper := upper.insert head (.leaf [[]])
  for _ in [:nu] do
    let [x,n] ← readInts s | throw (IO.userError "上界计数错误")
    let mut family := []
    for _ in [:n.toNat] do
      family := (← readInts s) :: family
    let tree := factor 48 family
    unless (tree.rows.map (fun g => g.mergeSort)).mergeSort == family.mergeSort do
      throw (IO.userError "支持集合的分支索引有遗漏")
    upper := upper.insert x tree
  -- 旧版五项计数后直接列完整模型。第六项若给出，则先列补入表，每组按撤项顺序引用。
  let mut additions : Array Bag := #[]
  for _ in [:extra.headD 0] do additions := additions.push (← readInts s)
  let external := Std.HashSet.ofList given
  -- 只有允许相反项的输入和列有方本、顺序、日数限制的输入可能互斥。
  -- 对一份核心本身的合法性仍由 checkCore 检查完整开关集。
  let restricted := Std.HashSet.ofList
    (given.filter fun a => limits.contains a || external.contains (-a))
  let d : Menu := ⟨menu, invalid limits, restricted.contains⟩
  let mut cores : Array Core := #[]
  let mut cuts : Std.HashMap Int (List Nat) := {}
  let mut count := 0
  for i in [:nc] do
    let ks ← readInts s
    let [a] ← readInts s | throw (IO.userError "缺少索引")
    let steps ← readCounts s
    let mut ms := []
    if extra.isEmpty then
      for _ in ks do ms := (← readInts s) :: ms
    else
      let ids ← readCounts s
      if ids.length != ks.length then throw (IO.userError "撤项见证数错误")
      let facts := ks.filter external.contains
      for k in ks, j in ids do
        let some added := additions[j]? | throw (IO.userError "补入表编号越界")
        ms := ((facts.filter (· != k)) ++ added) :: ms
    count := count + ks.length
    unless checkCore d ⟨ks, steps, ms.reverse⟩ do
      throw (IO.userError s!"语义组 {i} 反证或逐删模型错误")
    cores := cores.push ⟨ks, [], []⟩
    cuts := cuts.insert a (i :: cuts.getD a [])
  let indexed := cuts.map (fun _ ids => cutIndex cores 6 ids)
  unless saturated d ⟨upper, cores, indexed⟩ do
    throw (IO.userError "语义组覆盖封闭性错误")
  IO.println s!"已回放 {nc} 组极小冲突、{count} 个逐删模型、{nr} 个律分支。"

def main : IO Unit := do
  let s ← IO.getStdin
  let [n] ← readCounts s | throw (IO.userError "配置数量错误")
  if n == 0 then throw (IO.userError "至少需要一份配置")
  for _ in [:n] do checkOne s
  unless (← s.getLine).isEmpty do throw (IO.userError "尾部存在未核验数据")
