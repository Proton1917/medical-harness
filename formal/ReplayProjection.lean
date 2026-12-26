import MedicalHarness.Unified.Elimination

/-! 分书消元回放，输入来自 tools/unified_elimination.py --stream。
    候选方只给原表、可见列、消元顺序、删行证明与反模型。
    全体配对、末表及逆向见证在这里由已证明的算法重算。 -/
open MedicalHarness.Unified.Elimination

namespace ProjectionReader

def line (s : IO.FS.Stream) : IO String := do
  let raw ← s.getLine
  if raw.isEmpty then throw (IO.userError "消元证书提前结束")
  return raw.trimAscii.toString

def words (s : IO.FS.Stream) : IO (List String) := do
  let text ← line s
  if text.isEmpty then return []
  return text.splitOn " "

def naturals (s : IO.FS.Stream) : IO (List Nat) := do
  (← words s).mapM fun x =>
    match x.toNat? with
    | some i => pure i
    | none => throw (IO.userError s!"非法自然数 {x}")

def vector (s : IO.FS.Stream) (n : Nat) : IO (List Nat) := do
  let mut xs := #[]
  for _ in [:(n+2047)/2048] do
    for x in ← naturals s do xs := xs.push x
  unless xs.size == n do throw (IO.userError "列数不符")
  return xs.toList

def row (s : IO.FS.Stream) : IO Row := do
  let mut prev := 1
  let mut r := []
  for x in ← words s do
    let some i := x.toInt? | throw (IO.userError s!"非法文字 {x}")
    unless prev < i.natAbs do throw (IO.userError "子句键必须从二起严格递增")
    prev := i.natAbs
    r := (prev,decide (0 < i)) :: r
  return r.reverse

def rows (s : IO.FS.Stream) (n : Nat) : IO (Array Row) := do
  let mut rs := Array.emptyWithCapacity n
  for _ in [:n] do rs := rs.push (← row s)
  return rs

def hints (s : IO.FS.Stream) : IO Rows := do
  let [n] ← naturals s | throw (IO.userError "缺少提示行数")
  return (← rows s n).toList

def model (s : IO.FS.Stream) : IO Model := do
  let xs ← naturals s
  let m := Std.HashSet.ofList xs
  unless m.size == xs.length && xs.all (· > 1) do throw (IO.userError "模型非规范")
  return m

def readGroups (s : IO.FS.Stream) (n : Nat) : IO (List Group) := do
  let mut gs := []
  for _ in [:n] do
    let [k] ← naturals s | throw (IO.userError "缺少同值组长度")
    let mut g := []
    for _ in [:k] do
      let key :: values ← naturals s | throw (IO.userError "缺少同值组键")
      g := (key,values) :: g
    gs := g :: gs
  return gs

def certificate (s : IO.FS.Stream) (source : Array Row) (homeIds : List Nat)
    (nk no nr : Nat) : IO Certificate := do
  let home ← homeIds.mapM fun i =>
    match source[i]? with
    | some r => pure r
    | none => throw (IO.userError s!"分书行越界 {i}")
  let mut kept := []
  let mut omitted := []
  let mut redundant := []
  for _ in [:nk] do kept := (⟨← row s,← model s,[]⟩ : Failure) :: kept
  for _ in [:no] do
    let f : Failure := ⟨← row s,← model s,[]⟩
    omitted := (f,← hints s) :: omitted
  for _ in [:nr] do redundant := (← row s,← hints s) :: redundant
  let c : Certificate := ⟨home,kept.reverse,omitted,redundant,[],← model s⟩
  unless (Std.HashSet.ofList (listed c)).size == homeIds.length+nk+no+nr do
    throw (IO.userError "子句重复登记")
  return c

def optimized (s : IO.FS.Stream) (c : Certificate) : IO Certificate := do
  let [nk,no,nd] ← naturals s | throw (IO.userError "缺少缩句计数")
  let mut opt := c
  if nd == 0 then
    unless nk == 0 && no == 0 do throw (IO.userError "缩句行数错误")
  else
    let mut kept := []
    let mut omitted := []
    let mut derived := []
    for _ in [:nk] do kept := (⟨← row s,← model s,[]⟩ : Failure) :: kept
    for _ in [:no] do
      let f : Failure := ⟨← row s,← model s,[]⟩
      omitted := (f,← hints s) :: omitted
    for _ in [:nd] do derived := (← row s,← hints s) :: derived
    opt := { c with kept := kept.reverse, omitted, derived }
  let mut priced := []
  for f in opt.kept do
    let mut near := []
    for _ in f.row do near := (← model s) :: near
    priced := { f with neighbors := near } :: priced
  return { opt with kept := priced.reverse }

def replayOne (s : IO.FS.Stream) (source : Array Row) (vars : Model) (gs : List Group) :
    IO Unit := do
  let name ← line s
  let [patient,nv,np,nh,nk,no,nr] ← naturals s | throw (IO.userError "缺少投影范围")
  let cols ← vector s nv
  let pivots ← vector s np
  let visible := Std.HashSet.ofList (cols.flatMap (fun a => [2*a,2*a+1]))
  let allVars := pivots.foldl Std.HashSet.insert visible
  unless nv > 0 && visible.size == 2*nv && allVars.size == visible.size+np &&
      allVars.size == vars.size && vars.toList.all allVars.contains do
    throw (IO.userError s!"{name} 可见和隐去的键未完整分割原表")
  unless patient == 0 || (patient == 5006 && vars.contains patient) do
    throw (IO.userError s!"{name} 受诊者键错误")
  let full := if patient == 0 then source.toList else [(patient,true)] :: source.toList
  let p : Input := ⟨full,pivots,visible,gs⟩
  let c ← certificate s source (← vector s nh) nk no nr
  let expected ← model s
  let opt ← optimized s c
  let [count] ← naturals s | throw (IO.userError "缺少两两分离见证数")
  let mut pool := []
  for _ in [:count] do pool := (← model s) :: pool
  let some out := computed p | throw (IO.userError s!"{name} 消元次序、覆盖或结构条件错误")
  unless (opt.derived.isEmpty || accepted p c out) && accepted p opt out do
    throw (IO.userError s!"{name} 余表、冗余证明、逐撤证据或非空见证错误")
  unless minimal p opt pool do
    throw (IO.userError s!"{name} 最少行数所需的两两分离证据不成立")
  unless widths p opt do
    throw (IO.userError s!"{name} 最少文字数所需的改动证据不成立")
  let u := extend out.steps c.seed
  unless u.size == expected.size && expected.toList.all u.contains &&
      full.all (satisfied u) && gs.all (accepts u) &&
      cols.all (fun a => [2*a,2*a+1].all (fun x => u.contains x == c.seed.contains x)) do
    throw (IO.userError s!"{name} 逆填模型不符合原表或改变可见项")
  IO.println s!"已回放 {name} 全表 {full.length} 隐去 {np} 分书 {nh} 投影 {nh+nk+no+nr} 单独排除 {nk+no} 逐撤 {nk} 最少 {opt.kept.length} 文字 {costOf id (extra opt)} 冗余 {nr} 分离 {count} 逆填 {u.size}"

def batch (s : IO.FS.Stream) : IO Unit := do
  let [nf,ng,nc] ← naturals s | throw (IO.userError "缺少原表计数")
  unless nf > 0 && nc > 0 do throw (IO.userError "拒绝空批次")
  let source ← rows s nf
  let vars := Std.HashSet.ofList (source.toList.flatMap fun r => r.map Prod.fst)
  let gs ← readGroups s ng
  unless (Std.HashSet.ofList source.toList).size == nf do
    throw (IO.userError "原表有重复行")
  for _ in [:nc] do replayOne s source vars gs

end ProjectionReader

def main : IO Unit := do
  let s ← IO.getStdin
  let [1,n] ← ProjectionReader.naturals s | throw (IO.userError "缺少消元证书版本与批次数")
  unless n > 0 do throw (IO.userError "空消元证书")
  for _ in [:n] do ProjectionReader.batch s
  unless (← s.getLine).isEmpty do throw (IO.userError "存在未核验尾部数据")
