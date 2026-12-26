import MedicalHarness.Global.Interpretation.FamilyCertificate

/-! 对完整分类表的整组支持作独立同步重算。每一轮只用上一轮已知的支持。
    按 FamilyCertificate 的方程复算有向闭包、拒绝和同一有符号判断的正反相遇。
    低支不选当前开关，高支选它。0 是空族，1 是仅含空集的族。 -/

namespace ReplayFamilies

structure Node where
  rank : Nat
  low : Nat
  high : Nat
  deriving DecidableEq, BEq, Hashable, Inhabited

structure Diagram where
  nodes : Array Node
  index : Std.HashMap Node Nat := {}
  cuts : Std.HashMap (Nat × Nat) Nat := {}
  sums : Std.HashMap (Nat × Nat) Nat := {}
  products : Std.HashMap (Nat × Nat) Nat := {}

abbrev Check := StateT Diagram (Except String)

def start (n : Nat) : Diagram := { nodes := #[⟨n,0,0⟩,⟨n,0,0⟩] }

def readNode (i : Nat) : Check Node := do
  let some x := (← get).nodes[i]? | throw s!"节点不存在 {i}"
  return x

def make (k a b : Nat) : Check Nat := do
  if b == 0 then return a
  let t : Node := ⟨k,a,b⟩
  if let some n := (← get).index[t]? then return n
  unless k < (← readNode a).rank && k < (← readNode b).rank do
    throw "子图的变量次序无效"
  let i := (← get).nodes.size
  modify fun d => {d with nodes := d.nodes.push t, index := d.index.insert t i}
  return i

def pair (a b : Nat) := if a < b then (a,b) else (b,a)

/-- 去掉含有另一族任一成员的集合。两子图在首变量不同处分别递归。 -/
def cut (a b : Nat) : Nat → Check Nat
  | 0 => throw "去超集的递归超过变量数"
  | depth+1 => do
    if a == 0 || a == b || b == 1 then return 0
    if a == 1 || b == 0 then return a
    if let some n := (← get).cuts[(a,b)]? then return n
    let x ← readNode a
    let y ← readNode b
    if y.rank < x.rank then return ← cut a y.low depth
    let low ← cut x.low (if x.rank == y.rank then y.low else b) depth
    let mut high ← cut x.high (if x.rank == y.rank then y.low else b) depth
    if x.rank == y.rank then high ← cut high y.high depth
    let z ← make x.rank low high
    modify fun d => {d with cuts := d.cuts.insert (a,b) z}
    return z

def bothSides (n i : Nat) (x : Node) : Nat × Nat :=
  if n == x.rank then (x.low,x.high) else (i,0)

def join (a b : Nat) : Nat → Check Nat
  | 0 => throw "并集递归超过变量数"
  | depth+1 => do
    if a == b || b == 0 || a == 1 then return a
    if a == 0 || b == 1 then return b
    let key := pair a b
    if let some n := (← get).sums[key]? then return n
    let x ← readNode a
    let y ← readNode b
    let v := min x.rank y.rank
    let (l,r) := bothSides v a x
    let (u,w) := bothSides v b y
    let off ← join l u depth
    let on ← join r w depth
    let z ← make v off (← cut on off depth)
    modify fun d => {d with sums := d.sums.insert key z}
    return z

def product (a b : Nat) : Nat → Check Nat
  | 0 => throw "合取递归超过变量数"
  | depth+1 => do
    if a == 0 || b == 0 then return 0
    if a == b || b == 1 then return a
    if a == 1 then return b
    let key := pair a b
    if let some n := (← get).products[key]? then return n
    let x ← readNode a
    let y ← readNode b
    let v := min x.rank y.rank
    let (l,r) := bothSides v a x
    let (u,w) := bothSides v b y
    let off ← product l u depth
    -- 高支覆盖左取、右取、同取三种。共同开关只写一次。
    let left ← product r u depth
    let right ← product w (← join r l depth) depth
    let on ← join left right depth
    let z ← make v off (← cut on off depth)
    modify fun d => {d with products := d.products.insert key z}
    return z

def trim : Check Unit := do
  if (← get).cuts.size + (← get).products.size + (← get).sums.size > 600000 then
    modify fun d => {d with cuts := {}, products := {}, sums := {}}

abbrev Values := Std.HashMap Int Nat
structure Rule where
  result : Int
  owners : List Nat
  required : List Int
  deriving Inhabited

structure Certificate where
  width : Nat
  graph : Array Node
  seeds : List (Int × Nat)
  rules : Array Rule
  opposites : List Int
  mutex : List (Nat × Nat)
  upper : List (Int × Nat)
  root : Nat
  count : Nat
  releases : Nat

def foldPairs (ids : Array Nat) (depth : Nat) : Check Nat := do
  let mut xs := ids
  for _ in [:ids.size] do
    if xs.size ≤ 1 then break
    let mut next := #[]
    for i in [:xs.size:2] do
      let x ← join xs[i]! (xs[i+1]?.getD 0) depth
      next := next.push x
      trim
    xs := next
  return xs[0]?.getD 0

def step (d blocked : Nat) (m : Values) (guard : Nat) (needs : List Int) : Check Nat := do
  if needs.any (fun k => m.getD k 0 == 0) then return 0
  let mut value := guard
  for x in needs.reverse do
    value ← product value (m.getD x 0) d
  return ← cut value blocked d

def validate (c : Certificate) : Check Nat := do
  let d := c.width+3
  let mut counts := #[0,1]
  let mut totals := #[0,0]
  for t in c.graph do
    unless t.high > 0 && t.low < counts.size && t.high < counts.size &&
        (← make t.rank t.low t.high) == counts.size do throw "非规范的节点编号"
    counts := counts.push (counts[t.low]! + counts[t.high]!)
    totals := totals.push (totals[t.low]! + totals[t.high]! + counts[t.high]!)
  unless c.root < counts.size && c.count == counts[c.root]! && c.releases == totals[c.root]! do
    throw "极小数或逐删位置不符"
  let mut invalid := 0
  for (a,b) in c.mutex do
    let term ← product (← make a 0 1) (← make b 0 1) d
    invalid ← join invalid term d
  let mut rules := #[]
  for r in c.rules do
    if r.owners.isEmpty || r.required.isEmpty then throw "空的来源或条件"
    let mut guard := 0
    for k in r.owners do guard ← join guard (← make k 0 1) d
    rules := rules.push (guard,r)
  let mut values : Values := {}
  for (x,i) in c.seeds do
    if x == 0 || values.contains x then throw "外给项重复"
    values := values.insert x (← make i 0 1)
  let mut rounds := 0
  let mut stable := false
  for _ in [:rules.size+1] do
    let mut updated := values
    let mut changed := false
    rounds := rounds+1
    for (guard,r) in rules do
      if r.result == 0 then continue
      let old := updated.getD r.result 0
      let added ← step d invalid values guard r.required
      let result ← join old added d
      if old != result then
        updated := updated.insert r.result result
        changed := true
      trim
    values := updated
    if !changed then
      stable := true
      break
  unless stable do throw "支持族未闭合"
  let mut printed : Std.HashSet Int := {}
  for (atom,want) in c.upper do
    if printed.contains atom || want ≥ counts.size || values.getD atom 0 != want then
      throw s!"结论 {atom} 的支持与同步闭包不同"
    printed := printed.insert atom
  for (a,_) in values do
    unless printed.contains a do throw "支持表缺少原子"
  let mut causes := #[]
  for (guard,r) in rules do
    if r.result != 0 then continue
    let z ← step d invalid values guard r.required
    if z != 0 then causes := causes.push z
    trim
  for x in c.opposites do
    let z ← step d invalid values 1 [x,-x]
    if z != 0 then causes := causes.push z
    trim
  let result ← foldPairs causes.reverse d
  unless result == c.root do throw "反证极小族与整表不符"
  return rounds

def ints (s : IO.FS.Stream) : IO (List Int) := do
  let raw ← s.getLine
  if raw.isEmpty then throw (IO.userError "整组证书提前结束")
  let text := raw.trimAscii.toString
  if text.isEmpty then return []
  (text.splitOn " ").mapM fun w =>
    match w.toInt? with
    | some n => pure n
    | none => throw (IO.userError "整数格式错误")

def natural (a : Int) : IO Nat := do
  if a < 0 then throw (IO.userError "自然数栏出现负数")
  return a.toNat

def nats (s : IO.FS.Stream) : IO (List Nat) := do (← ints s).mapM natural

def atomPair (s : IO.FS.Stream) : IO (Int × Nat) := do
  let [a,k] ← ints s | throw (IO.userError "原子与编号应为两列")
  return (a,← natural k)

def runOne (s : IO.FS.Stream) : IO Unit := do
  let [width,nn,ns,nr,nm,nu,root,count,releases] ← nats s | throw (IO.userError "整组证书计数错误")
  let mut graph := #[]
  for _ in [:nn] do
    let [k,l,r] ← nats s | throw (IO.userError "节点应有三列")
    graph := graph.push (Node.mk k l r)
  let mut seeds := []
  for _ in [:ns] do seeds := (← atomPair s)::seeds
  let mut rules := #[]
  for _ in [:nr] do
    let h::n::args ← ints s | throw (IO.userError "缺规则")
    let m ← natural n
    let keys ← (args.take m).mapM natural
    rules := rules.push (Rule.mk h keys (args.drop m))
  let opposites ← ints s
  let mut mutex := []
  for _ in [:nm] do
    let [a,b] ← nats s | throw (IO.userError "互斥格式错误")
    mutex := (a,b)::mutex
  let mut upper := []
  for _ in [:nu] do upper := (← atomPair s)::upper
  let c : Certificate := ⟨width,graph,seeds,rules,opposites,mutex,upper,root,count,releases⟩
  match (validate c).run (start width) with
  | .error e => throw (IO.userError e)
  | .ok (rounds,_) =>
    IO.println s!"已回放 {count} 组完整来源极小反证及 {releases} 个逐删位置，同步闭包 {rounds} 轮。"

end ReplayFamilies

def main : IO Unit := do
  let s ← IO.getStdin
  let [n] ← ReplayFamilies.nats s | throw (IO.userError "缺少配置数")
  if n == 0 then throw (IO.userError "空证书")
  for _ in [:n] do ReplayFamilies.runOne s
  unless (← s.getLine).isEmpty do throw (IO.userError "整组证书尾部存在遗漏")
