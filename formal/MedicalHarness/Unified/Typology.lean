import MedicalHarness.Unified.Constitution
import MedicalHarness.Unified.Population
import MedicalHarness.Unified.External
import MedicalHarness.Unified.Mechanism
import MedicalHarness.Studies.LS50
import MedicalHarness.Studies.LS64

/-! 分开核查表中可区分的特征、同一人的有向推断和跨规程记录。
    所有构造都只约束题中选定的投影。 -/
namespace MedicalHarness.Unified.Typology
open MedicalHarness.Studies
open Mechanism (Site ring)

/-! Wong 等表 11。每个组内九个问题各有一对固定读数。
    可以缺测，可以逐题换读法，不能给同组中的不同人另挑答案。 -/
namespace Paired

abbrev Item := Fin 9
abbrev Cell := Fin 4

structure Group where
  size : Nat
  pair : Item → Cell

def counts : List (List Nat) :=
  [[34,170,28,813],[69,524,64,391],[65,347,69,564],
   [101,328,126,491],[82,350,107,507],[45,362,60,581],
   [49,372,62,563],[40,400,25,580],[15,345,5,681]]

def need (i : Item) (j : Cell) : Nat := counts[i.val]?.getD [] |>.getD j.val 0

def amount (w : Group → Nat) (xs : List Group) := (xs.map w).sum
def mass := amount Group.size
def part (i : Item) (j : Cell) (xs : List Group) := xs.filter (fun x => x.pair i == j)
def mark (i : Item) (j : Cell) (x : Group) := if x.pair i = j then x.size else 0
def cell (i : Item) (j : Cell) := amount (mark i j)

def Fits (xs : List Group) : Prop :=
  mass xs = 1084 ∧ ∀ i j, need i j ≤ cell i j xs

private theorem split (f : Group → Nat) (xs : List Group) (p : Group → Bool) :
    amount f xs = amount f (xs.filter p) + amount f (xs.filter fun x => !p x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases test : p x <;> simp [amount,test] at ih ⊢ <;> omega

private theorem four (f : Group → Nat) (xs : List Group) (i : Item) :
    amount f xs = amount f (part i 0 xs) + amount f (part i 1 xs) +
      amount f (part i 2 xs) + amount f (part i 3 xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have all : ∀ j : Cell, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases all (x.pair i) with a|a|a|a <;>
      simp [amount,part,a] at ih ⊢ <;> omega

private theorem cell_eq (i : Item) (j : Cell) (xs : List Group) :
    cell i j xs = mass (part i j xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.pair i = j <;> simp [cell,mark,mass,amount,part,h] at ih ⊢ <;> omega

private theorem cells (xs : List Group) (i : Item) :
    mass xs = cell i 0 xs + cell i 1 xs + cell i 2 xs + cell i 3 xs := by
  simp only [cell_eq]
  exact four _ _ _

private theorem units (xs : List Group) : amount (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [amount] at ih ⊢; omega

private theorem lengths (xs : List Group) (i : Item) :
    xs.length = (part i 0 xs).length + (part i 1 xs).length +
      (part i 2 xs).length + (part i 3 xs).length := by
  simpa only [units] using four (fun _ => 1) xs i

private theorem positive (xs : List Group) (i : Item) (j : Cell)
    (h : 0 < cell i j xs) : 0 < (part i j xs).length := by
  rw [cell_eq] at h
  cases hpart : part i j xs with
  | nil => simp [hpart,mass,amount] at h
  | cons => simp

/-- 去掉特禀项医师判入的两格，剩下两格至少留有 1026 人。 -/
def rare (x : Group) := x.pair 8 == 0 || x.pair 8 == 2

private theorem tiny (xs : List Group) (ok : Fits xs) :
    mass (xs.filter rare) ≤ 58 ∧ 2 ≤ (xs.filter rare).length := by
  have a : 15 ≤ cell 8 0 xs := ok.2 8 0
  have b : 345 ≤ cell 8 1 xs := ok.2 8 1
  have c : 5 ≤ cell 8 2 xs := ok.2 8 2
  have d : 681 ≤ cell 8 3 xs := ok.2 8 3
  have h₀ := positive xs 8 0 (by omega)
  have h₂ := positive xs 8 2 (by omega)
  have sizes : mass (xs.filter rare) = cell 8 0 xs + cell 8 2 xs := by
    clear a b c d h₀ h₂ ok
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have all : ∀ j : Cell, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases all (x.pair 8) with e|e|e|e <;>
        simp [mass,amount,cell,rare,mark,e] at ih ⊢ <;> omega
  have lens : (xs.filter rare).length = (part 8 0 xs).length + (part 8 2 xs).length := by
    clear a b c d h₀ h₂ ok sizes
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have all : ∀ j : Cell, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases all (x.pair 8) with e|e|e|e <;> simp [rare,part,e] at ih ⊢ <;> omega
  have := cells xs 8
  have := ok.1
  omega

private theorem whole (xs : List Group) (one : xs.length = 1)
    (large : 271 < mass xs) (cap : mass xs ≤ cell 0 3 xs + 271) :
    mass xs = cell 0 3 xs := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
  by_cases h : x.pair 0 = 3 <;> simp [mass,cell,amount,mark,h] at * <;> omega

/-- 仅凭平和、气虚、特禀三项，六组也无法覆盖九项所需的全部配对人数。 -/
theorem at_least_seven (xs : List Group) (ok : Fits xs) : 7 ≤ xs.length := by
  apply Nat.le_of_not_lt
  intro short
  let s := xs.filter rare
  let t := xs.filter (fun x => !rare x)
  obtain ⟨hs,ns⟩ : mass s ≤ 58 ∧ 2 ≤ s.length := tiny xs ok
  have ls : xs.length = s.length + t.length := by
    simpa only [units,s,t] using split (fun _ => 1) xs rare
  have sum (i : Item) (j : Cell) : cell i j xs = cell i j s + cell i j t :=
    split _ _ _
  have bound : cell 0 3 xs ≤ 852 := by
    have a : 34 ≤ cell 0 0 xs := ok.2 0 0
    have b : 170 ≤ cell 0 1 xs := ok.2 0 1
    have c : 28 ≤ cell 0 2 xs := ok.2 0 2
    have := cells xs 0
    have := ok.1
    omega
  have a : 69 ≤ cell 1 0 xs := ok.2 1 0
  have b : 524 ≤ cell 1 1 xs := ok.2 1 1
  have c : 64 ≤ cell 1 2 xs := ok.2 1 2
  have d : 391 ≤ cell 1 3 xs := ok.2 1 3
  rw [sum] at a b c d bound
  have cs := cells s 1
  have h0 := positive t 1 0 (by omega)
  have h1 := positive t 1 1 (by omega)
  have h2 := positive t 1 2 (by omega)
  have h3 := positive t 1 3 (by omega)
  have lens := lengths t 1
  have total : mass xs = mass s + mass t := split _ _ _
  have low : 813 ≤ cell 0 3 xs := ok.2 0 3
  rw [sum] at low
  have := ok.1
  have := cells s 0
  have cap : mass t ≤ cell 0 3 t + 271 := by omega
  have split₁ := cells t 1
  have split₂ : cell 0 3 t = cell 0 3 (part 1 0 t) + cell 0 3 (part 1 1 t) +
      cell 0 3 (part 1 2 t) + cell 0 3 (part 1 3 t) := four _ _ _
  have le (j : Cell) : cell 0 3 (part 1 j t) ≤ cell 1 j t := by
    rw [cell_eq 1 j]
    have := cells (part 1 j t) 0
    omega
  have := le 0
  have := le 1
  have := le 2
  have := le 3
  have full₁ : cell 1 1 t = cell 0 3 (part 1 1 t) := by
    rw [cell_eq 1 1]
    apply whole _ (by omega) <;> rw [←cell_eq] <;> omega
  have full₃ : cell 1 3 t = cell 0 3 (part 1 3 t) := by
    rw [cell_eq 1 3]
    apply whole _ (by omega) <;> rw [←cell_eq] <;> omega
  omega

def group (n : Nat) (v : List Cell) : Group := ⟨n, fun i => v.getD i.val 0⟩

/-- 只作可达性见证。每列按量表、医师的双是、仅前、仅后、双否排列。 -/
def witness : List Group :=
  [group 516 [3,1,3,3,3,3,3,3,3], group 283 [3,3,1,1,1,1,1,1,1],
   group 102 [1,3,0,0,0,1,1,1,3], group 70 [1,0,2,2,1,3,0,0,1],
   group 64 [0,2,1,2,2,2,2,3,3], group 30 [2,1,3,1,2,0,3,2,0],
   group 19 [3,3,3,1,2,0,3,1,2]]

set_option maxHeartbeats 800000 in
theorem reaches : Fits witness := by
  unfold Fits
  decide

theorem sharp (k : Nat) : (∃ xs, Fits xs ∧ xs.length ≤ k) ↔ 7 ≤ k :=
  ⟨fun ⟨xs,h,hk⟩ => Nat.le_trans (at_least_seven xs h) hk,
   fun hk => ⟨witness,reaches,hk⟩⟩

/-- 任何单个古典指标在同一批人中判入 k 人。允许分别与两个规程有至多 u、v 个不同。
    x、y、z、w 分别是四个已配对格中这个古典指标为真的人数。 -/
def compatible (a b c d k u v : Nat) :=
  ∃ x y z w : Nat, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ w ≤ d ∧ x+y+z+w = k ∧
    a+b+k ≤ 2*(x+y)+u ∧ a+c+k ≤ 2*(x+z)+v

/-- 给定两段边际，分别容许多少差异，等价于至少需要多少个共同判入者。 -/
def floorHits (r k budget : Nat) := (r+k+1-budget)/2

private theorem divide (x t p q b c : Nat) (lo : x ≤ t) (hi : t ≤ x+b+c)
    (hp : p ≤ t ∧ p ≤ x+b) (hq : q ≤ t ∧ q ≤ x+c) (both : p+q ≤ x+t) :
    ∃ y z : Nat, y ≤ b ∧ z ≤ c ∧ x+y+z = t ∧ p ≤ x+y ∧ q ≤ x+z := by
  exact ⟨max (p-x) (t-x-c),t-x-max (p-x) (t-x-c),by omega⟩

theorem simultaneous (a b c d k u v : Nat) :
    compatible a b c d k u v ↔
    k ≤ a+b+c+d ∧ floorHits (a+b) k u ≤ min k (a+b) ∧
    floorHits (a+c) k v ≤ min k (a+c) ∧
    floorHits (a+b) k u + floorHits (a+c) k v ≤ min a k + min (a+b+c) k := by
  unfold floorHits
  constructor
  · rintro ⟨x,y,z,w,h⟩
    omega
  · intro h
    let x := min a k
    let t := min (a+b+c) k
    obtain ⟨y,z,hy,hz,sum,hp,hq⟩ :=
      divide x t ((a+b+k+1-u)/2) ((a+c+k+1-v)/2) b c
        (by unfold x t; omega) (by unfold x t; omega) (by unfold x t; omega)
        (by unfold x t; omega) h.2.2.2
    refine ⟨x,y,z,k-t,by unfold x; omega,hy,hz,by unfold t; omega,?_,?_,?_⟩
    · rw [sum]
      unfold t
      omega
    · omega
    · omega

/-- 不知道古典指标的边际人数时，允许的不同总数至少覆盖两种规程的分歧。
    反过来可把每个分歧交给其中一边。 -/
theorem free_size (a b c d u v : Nat) :
    (∃ k, compatible a b c d k u v) ↔ b+c ≤ u+v := by
  constructor
  · rintro ⟨k,x,y,z,w,h⟩
    omega
  · intro h
    refine ⟨a+(b-u)+(min c (u-b)),a,b-u,min c (u-b),0,?_⟩
    omega

theorem nine_obstructions : ∀ i : Item, 0 < need i 1 + need i 2 := by decide

theorem common_value_fails (i : Item) (k : Nat) :
    ¬compatible (need i 0) (need i 1) (need i 2) (need i 3) k 0 0 := by
  intro h
  have bound := (free_size _ _ _ _ 0 0).mp ⟨k,h⟩
  have := nine_obstructions i
  omega

theorem same_number :
    compatible 34 170 28 813 105 99 99 ∧
    ¬compatible 34 170 28 813 106 99 99 ∧
    (∀ k u v, compatible 34 170 28 813 k u v → 198 ≤ u+v) := by
  simp only [simultaneous,floorHits]
  refine ⟨by decide,by decide,?_⟩
  intro k u v h
  omega

theorem matches_external :
    (External.hongKong.map (fun r => [r.yes,r.no])).flatten =
      [need 1 0,need 1 1,need 1 2,need 1 3] := by decide

/-- 表 4 以人计的类型数分布和逐型边际。量表编号与表 11 一致。 -/
def items : List Item := [0,1,2,3,4,5,6,7,8]
def labels (g : Group) := items.filter fun j => (g.pair j).val < 2
def base (xs : List Group) :=
  mass xs = 1080 ∧
  items.map (fun j => amount (fun g => if (labels g).length = j.val then g.size else 0) xs) =
    [15,364,120,103,98,91,90,102,97] ∧
  items.map (fun j => cell j 0 xs + cell j 1 xs) = [215,607,420,439,444,411,432,451,371]

def exclusive (xs : List Group) :=
  xs.all (fun g => !(labels g).contains 0 || labels g == [0]) = true

def signature (n : Nat) (survey doctor : List Item) : Group :=
  ⟨n,fun i => if survey.contains i then (if doctor.contains i then 0 else 1)
               else (if doctor.contains i then 2 else 3)⟩

def eleven : List Group := [
  signature 15 [] [],signature 364 [1] [],signature 120 [4,8] [],signature 98 [3,4,5,7] [],
  signature 91 [0,2,6,7,8] [],signature 102 [1,2,3,4,5,6,7] [],signature 97 [0,2,3,4,5,6,7,8] [],
  signature 51 [1,2,5] [],signature 52 [2,3,6] [],signature 27 [0,1,2,3,4,6] [],
  signature 63 [1,3,5,6,7,8] []]

def thirteen : List Group := [
  signature 15 [] [],signature 215 [0] [],signature 97 [1,2,3,4,5,6,7,8] [],
  signature 149 [1] [],signature 91 [2,4,5,6,7] [],signature 90 [1,3,4,6,7,8] [],
  signature 102 [1,2,3,5,6,7,8] [],signature 2 [5,6] [],signature 118 [3,4] [],
  signature 32 [2,3,8] [],signature 71 [1,5,7] [],signature 48 [1,2,4,5] [],
  signature 50 [1,2,6,8] []]

def twelve : List Group := [
  signature 15 [] [1,2,7,8],signature 364 [1] [],signature 120 [3,6] [4],signature 103 [4,5,7] [3],
  signature 102 [0,2,3,4,6,7,8] [3],signature 97 [1,2,3,4,5,6,7,8] [],
  signature 46 [2,5,7,8] [0,3,5,7],signature 52 [2,3,4,5] [1,4],
  signature 23 [0,1,5,6,8] [1,2,7,8],signature 68 [1,2,3,7,8] [2,5,6],
  signature 35 [0,4,5,6,7,8] [0,2,4],signature 55 [0,1,2,4,5,6] [1,6]]

set_option maxHeartbeats 1500000 in
theorem baseline_witnesses :
    base eleven ∧ eleven.length = 11 ∧ ¬exclusive eleven ∧
    base thirteen ∧ thirteen.length = 13 ∧ exclusive thirteen := by
  unfold base exclusive
  decide

def linked (xs : List Group) :=
  base xs ∧ ∀ i j, need i j ≤ cell i j xs

set_option maxHeartbeats 1500000 in
theorem joined_witness : linked twelve ∧ twelve.length = 12 := by
  unfold linked base
  decide

def fourteen : List Group := [
  signature 15 [] [1,8],signature 34 [0] [0,7],signature 181 [0] [],
  signature 97 [1,2,3,4,5,6,7,8] [],signature 149 [1] [3],signature 120 [2,8] [4],
  signature 91 [1,3,5,6,7] [2,3],signature 90 [1,2,4,5,6,7] [4],
  signature 25 [3,4,7] [],signature 78 [1,3,4] [1,5,6],signature 46 [2,3,5,7] [0,5,7],
  signature 52 [2,4,6,8] [1,2,6],signature 15 [1,2,3,4,6,7,8] [2,3,8],
  signature 87 [1,3,4,5,6,7,8] []]

set_option maxHeartbeats 1500000 in
theorem joined_exclusive : linked fourteen ∧ exclusive fourteen ∧ fourteen.length = 14 := by
  unfold linked base exclusive
  decide

/-- 表 4 以外的四人不足以填平和项任何一个量表判入格。
    若平和独占，表 4 中至少有两个量表答案相同而医师记录不同的组。 -/
theorem balanced_split (a b : Nat) (xa : need 0 0 ≤ a+4) (xb : need 0 1 ≤ b+4) :
    30 ≤ a ∧ 166 ≤ b := by
  change 34 ≤ a+4 at xa
  change 170 ≤ b+4 at xb
  omega

/-- 不借用任意真实受试者的古典标签。拆组不动任何输出，可令二十五组全部非空。
    第一组和第二组交换后同样满足两表，量表是否判入气虚的回答却互异。 -/
def extra : List Group :=
  List.replicate 11 (signature 1 [] [1,2,7,8]) ++
    [signature 3 [] [1,2,7,8],signature 363 [1] []] ++ twelve.drop 2
def first := signature 1 [] [1,2,7,8]
def second := signature 1 [1] []
def full (xs : List Group) :=
  linked xs ∧ xs.length = 25 ∧ xs.all (fun x => 0 < x.size) = true

set_option maxHeartbeats 2500000 in
theorem two_assignments :
    full (first :: second :: extra) ∧ full (second :: first :: extra) ∧
    first.size = second.size ∧ 1 ∉ labels first ∧ 1 ∈ labels second := by
  unfold full linked base
  decide

end Paired

/-! 二十五人。五个形位沿用已有生序。每行内的 0 是首名，1 至 4 为左上、左下、右上、右下。 -/
namespace Shapes

structure Profile where
  sectionId : Nat
  hand : Bool
  largeHead : Bool
  autumn : Bool
  eager : Bool
  sway : Bool

/-- 最后两列仅指原段有没有相应文字。实际患者不作缺字即阴性的解释。 -/
def profile (i : Site) : Profile :=
  match i with
  | 0 => ⟨0,false,false,false,false,false⟩
  | 1 => ⟨1,true, false,false,true, true⟩
  | 2 => ⟨2,false,true, true, false,false⟩
  | 3 => ⟨2,true, false,true, true, false⟩
  | _ => ⟨1,false,true, true, false,true⟩

def left (p : Site) := if p = 0 then none else some (p.val ≤ 2 |> decide)
def upper (p : Site) := if p = 0 then none else some (p == 1 || p == 3)

/-- 经名去掉手足。首名与分列的共分组关系须回到原表核对。 -/
def branch (i p : Site) : String :=
  let names := if p = 0 then ["厥陰","少陰","太陰"] else ["少陽","太陽","陽明"]
  names.getD (profile i).sectionId ""

def address (i p : Site) : String × String × String :=
  ((left p).elim "" (fun b => if b then "左" else "右"),
   (if (profile i).hand then "手" else "足") ++ branch i p,
   (upper p).elim "" (fun b => if b then "上" else "下"))

def source := LS64.families.flatMap fun g => (g.central, "", g.channel, "") :: g.positions
def ordered := ring.flatMap fun i => ring.map fun p =>
  (source.find? fun row => row.2 == address i p).map Prod.fst

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem table :
    source.map Prod.fst = LS64.names ∧ (source.map Prod.snd).Nodup ∧
    ordered = (["上角","大角","判角","釱角","左角","上徵","質徵","質判","右徵","少徵",
      "上宮","大宮","加宮","少宮","左宮","上商","釱商","右商","左商","少商",
      "上羽","桎","少羽","大羽","眾"].map some) ∧ ordered.Nodup := by decide

theorem reading_tests :
    (∀ i j p, branch i p = branch j p ↔ (profile i).sectionId = (profile j).sectionId) ∧
    (∀ p q, left p = left q → upper p = upper q → p = q) ∧
    (∀ i, (profile i).eager = (profile i).hand) ∧
    (∀ i, (profile i).sway = true ↔ (profile i).sectionId = 1) := by decide

abbrev Offset := Site → Prop

/-- D 在全表固定。每一记录的实见色可用 D 中任一偏移。
    检验的是相同颜色能否来自两种形，不按求解结果改色。 -/
def overlap (D : Offset) (i j : Site) :=
  ∃ a b, D a ∧ D b ∧ i + a = j + b

def clear (D : Offset) (d : Site) := ¬ ∃ a b, D a ∧ D b ∧ a = d + b

def adjacent (i j : Site) := i + 1 == j || j + 1 == i

private theorem shift : ∀ i j a b : Site, i ≠ j →
    ((i+a = j+b ∨ i+b = j+a) ↔
    (a = (if adjacent i j then 1 else 2) + b ∨ b = (if adjacent i j then 1 else 2) + a)) :=
  by decide

theorem colour_iff (D : Offset) (i j : Site) (ne : i ≠ j) :
    ¬ overlap D i j ↔ clear D (if adjacent i j then 1 else 2) := by
  constructor
  · rintro h ⟨a,b,p,q,e⟩
    rcases (shift i j a b ne).mpr (.inl e) with u|u
    · exact h ⟨a,b,p,q,u⟩
    · exact h ⟨b,a,q,p,u⟩
  · rintro h ⟨a,b,p,q,e⟩
    rcases (shift i j a b ne).mp (.inl e) with u|u
    · exact h ⟨a,b,p,q,u⟩
    · exact h ⟨b,a,q,p,u⟩

/-- 阴阳经组、手足、头大小、能否秋冬、摇字、相邻色分离、相隔两位色分离。 -/
def separates (x a b t y u v : Prop) (i j : Site) : Prop :=
  i = j ∨
  (x ∧ (profile i).sectionId ≠ (profile j).sectionId) ∨
  (a ∧ (profile i).hand ≠ (profile j).hand) ∨
  (b ∧ (profile i).largeHead ≠ (profile j).largeHead) ∨
  (t ∧ (profile i).autumn ≠ (profile j).autumn) ∨
  (y ∧ (profile i).sway ≠ (profile j).sway) ∨
  (if adjacent i j then u else v)

/-- 全部极小项，手足与原段“急心”在此有限文字表上有同一划分。 -/
def basis (x a b t y u v : Prop) : Prop :=
  (x ∧ a) ∨ (x ∧ b) ∨ (u ∧ v) ∨ (x ∧ t ∧ u) ∨
  (a ∧ b ∧ y) ∨ (a ∧ b ∧ v) ∨ (a ∧ t ∧ y) ∨ (a ∧ t ∧ v) ∨
  (a ∧ y ∧ v) ∨ (b ∧ t ∧ y) ∨ (b ∧ y ∧ v) ∨ (t ∧ y ∧ u)

private theorem each (P : Site → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  refine ⟨fun h => ⟨h _,h _,h _,h _,h _⟩, ?_⟩
  rintro ⟨a,b,c,d,e⟩ i
  have hi := Mechanism.basis.1 i
  simp [ring] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 900000 in
theorem all_pairs (x a b t y u v : Prop) :
    (∀ i j, separates x a b t y u v i j) ↔ basis x a b t y u v := by
  simp only [each]
  simp +decide [separates,basis]
  grind (splits := 45)

structure Menu where
  side : Prop
  level : Prop
  channel : Prop
  limb : Prop
  head : Prop
  seasons : Prop
  eager : Prop
  sway : Prop
  hue : Prop

def same (m : Menu) (D : Offset) (i j p q : Site) :=
  (m.side → left p = left q) ∧ (m.level → upper p = upper q) ∧
  (m.channel → branch i p = branch j q) ∧
  (m.limb → (profile i).hand = (profile j).hand) ∧
  (m.head → (profile i).largeHead = (profile j).largeHead) ∧
  (m.seasons → (profile i).autumn = (profile j).autumn) ∧
  (m.eager → (profile i).eager = (profile j).eager) ∧
  (m.sway → (profile i).sway = (profile j).sway) ∧ (m.hue → overlap D i j)

def identifies (m : Menu) (D : Offset) :=
  ∀ i j p q, same m D i j p q → i = j ∧ p = q

private theorem fixed (m : Menu) (D : Offset) (i j p : Site) :
    (same m D i j p p → i = j) ↔
    separates m.channel (m.limb ∨ m.eager) m.head m.seasons m.sway
      (m.hue ∧ clear D 1) (m.hue ∧ clear D 2) i j := by
  by_cases eq : i = j
  · simp [eq,separates]
  have colour := colour_iff D i j eq
  simp only [same,separates,reading_tests.1,reading_tests.2.2.1]
  cases h : adjacent i j <;> simp [h] at colour ⊢ <;> grind

/-- 任意偏移集、任意可见字段。给出全部二十五名可同时恢复的充分必要条件。 -/
theorem identifies_iff (m : Menu) (D : Offset) (live : ∃ d, D d) :
    identifies m D ↔ m.side ∧ m.level ∧
    basis m.channel (m.limb ∨ m.eager) m.head m.seasons m.sway
      (m.hue ∧ clear D 1) (m.hue ∧ clear D 2) := by
  rw [← all_pairs]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := live
    have s : overlap D 0 0 := ⟨d,d,hd,hd,rfl⟩
    refine ⟨Classical.byContradiction fun n => ?_,Classical.byContradiction fun n => ?_,?_⟩
    · exact (by decide : (1 : Site) ≠ 3) (h 0 0 1 3
        ⟨fun u => (n u).elim,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
         fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => s⟩).2
    · exact (by decide : (1 : Site) ≠ 2) (h 0 0 1 2
        ⟨fun _ => rfl,fun u => (n u).elim,fun _ => rfl,fun _ => rfl,fun _ => rfl,
         fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => s⟩).2
    · exact fun i j => (fixed m D i j 1).mp fun z => (h i j 1 1 z).1
  · rintro ⟨l,r,cover⟩ i j p q h
    obtain rfl := reading_tests.2.1 p q (h.1 l) (h.2.1 r)
    exact ⟨(fixed m D i j p).mpr (cover i j) h,rfl⟩

def three (i : Site) := i = 0 ∨ i = 2 ∨ i = 3

theorem three_blocked : ¬clear three 1 ∧ ¬clear three 2 :=
  ⟨fun h => h ⟨3,2,by simp [three],by simp [three],rfl⟩,
   fun h => h ⟨2,0,by simp [three],by simp [three],rfl⟩⟩

theorem robust (m : Menu) (word : ¬m.eager) (gait : ¬m.sway) :
    identifies m three ↔ m.side ∧ m.level ∧ m.channel ∧ (m.limb ∨ m.head) := by
  rw [identifies_iff m three ⟨0,Or.inl rfl⟩]
  simp [basis,word,gait,three_blocked.1,three_blocked.2]
  grind

end Shapes


namespace Five

/-- 只按多阴、多阳、和平三组读。区别无阳与少阳另用一个读数。
    对“多陽而少陰”与“多陽少陰”仅在这个投影上略去“而”。 -/
def balance (i : Site) := i.val / 2
def zeroYang (i : Site) := i == 0

theorem source :
    LS71.types.map Prod.snd =
      ["多陰而無陽","多陰少陽","多陽而少陰","多陽少陰","其陰陽之氣和"] ∧
    (LSMore.instruction.take 5).map (fun r => r.result.2) =
      ["好内恶出动而后之","见人有荣乃反愠怒","好言大事事败无悔","好为外交而不内附","与时变化尊则谦谦"] ∧
    ((LSMore.instruction.drop 5).take 3).map (fun r => r.result.2) =
      ["立而躁险行而似伏","反身折腘","立好仰行好摇"] ∧
    ring.map balance = [0,0,1,1,2] ∧ ring.map zeroYang = [true,false,false,false,false] :=
  by decide

/-- 每个原型各选一条原文中的可查特征。观察可按位选取，互斥须另有前提。
    seen 表示取得了这个问题的确切有无，不能从未记填否。 -/
structure Panel where
  seen : Site → Prop
  excludes : Site → Site → Prop
  live : ∀ i, ¬excludes i i

def Fits (p : Panel) (i : Site) (s : Site → Prop) :=
  s i ∧ ∀ a b, s a → s b → ¬p.excludes a b

def overlap (p : Panel) (i j : Site) :=
  ∃ r s, Fits p i r ∧ Fits p j s ∧ ∀ k, p.seen k → (r k ↔ s k)

def splits (p : Panel) (i j : Site) :=
  (p.seen i ∨ p.seen j) ∧ (p.excludes i j ∨ p.excludes j i)

theorem nonempty (p : Panel) (i : Site) : Fits p i (· = i) :=
  ⟨rfl,fun _ _ h k => h.symm ▸ k.symm ▸ p.live i⟩

/-- 未知按可补全处理。若没有另行证明的互斥，可让两份记录同时具备两项。 -/
theorem overlap_iff (p : Panel) (i j : Site) : overlap p i j ↔ ¬splits p i j := by
  constructor
  · rintro ⟨r,s,⟨hi,hr⟩,⟨hj,hs⟩,eq⟩ ⟨a|a,b|b⟩
    · exact hs _ _ ((eq i a).mp hi) hj b
    · exact hs _ _ hj ((eq i a).mp hi) b
    · exact hr _ _ hi ((eq j a).mpr hj) b
    · exact hr _ _ ((eq j a).mpr hj) hi b
  · intro h
    by_cases known : p.seen i ∨ p.seen j
    · have ok : ∀ a b, (a = i ∨ a = j) → (b = i ∨ b = j) → ¬p.excludes a b := by
        intro a b left right e
        have := p.live i
        have := p.live j
        unfold splits at h
        grind
      exact ⟨fun k => k=i ∨ k=j,fun k => k=i ∨ k=j,⟨.inl rfl,ok⟩,⟨.inr rfl,ok⟩,
        fun _ _ => Iff.rfl⟩
    · exact ⟨(· = i),(· = j),nonempty p i,nonempty p j,fun k sk => by grind⟩

def identifies (z : Prop) (posture habit : Panel) :=
  ∀ i j, balance i = balance j → (z → zeroYang i = zeroYang j) →
    overlap posture i j → overlap habit i j → i = j

/-- 对任意两套观察范围和互斥关系，分别检查阴组和阳组。 -/
theorem identifies_iff (z : Prop) (p h : Panel) :
    identifies z p h ↔
      (z ∨ splits p 0 1 ∨ splits h 0 1) ∧ (splits p 2 3 ∨ splits h 2 3) := by
  have pairs : ∀ i j : Site, balance i = balance j → i = j ∨
      (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by decide
  have rev (u : Panel) (i j : Site) (e : overlap u i j) : overlap u j i := by
    obtain ⟨x,y,l,r,g⟩ := e
    exact ⟨y,x,r,l,fun k a => (g k a).symm⟩
  constructor
  · intro a
    constructor
    · apply Classical.byContradiction
      intro n
      exact (by decide : (0 : Site) ≠ 1) (a 0 1 rfl (fun q => (n (.inl q)).elim)
        ((overlap_iff _ _ _).mpr (fun q => n (.inr (.inl q))))
        ((overlap_iff _ _ _).mpr (fun q => n (.inr (.inr q)))))
    · apply Classical.byContradiction
      intro n
      exact (by decide : (2 : Site) ≠ 3) (a 2 3 rfl (fun _ => rfl)
        ((overlap_iff _ _ _).mpr (fun q => n (.inl q)))
        ((overlap_iff _ _ _).mpr (fun q => n (.inr q))))
  · rintro ⟨a,b⟩ i j eq zero px hx
    have left := (overlap_iff p i j).mp px
    have right := (overlap_iff h i j).mp hx
    have left' := (overlap_iff p j i).mp (rev _ _ _ px)
    have right' := (overlap_iff h j i).mp (rev _ _ _ hx)
    have no : zeroYang 0 ≠ zeroYang 1 := by decide
    rcases pairs i j eq with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind

def positiveOnly : Panel := ⟨fun _ => True,fun _ _ => False,by simp⟩

theorem both_open :
    overlap positiveOnly 2 3 ∧ ¬identifies True positiveOnly positiveOnly := by
  simp [overlap_iff,identifies_iff,splits,positiveOnly]

end Five

/-! 岁数只比较明列的数。不同篇的年龄表不作共同诊断量。 -/
theorem calendar :
    LSMore.ages.filter (SW01.ages 7 7).contains = [7] ∧
    LSMore.ages.filter (SW01.ages 8 8).contains = [16] ∧
    LSMore.ages.filter (LS50.ages.map Prod.fst).contains = [] ∧
    (SW01.ages 7 7).filter (LS50.ages.map Prod.fst).contains = [] ∧
    (SW01.ages 8 8).filter (LS50.ages.map Prod.fst).contains = [40] ∧
    (SW01.ages 7 7).filter (SW01.ages 8 8).contains = [] ∧
    LS50.ageMark 60 = some "心氣始衰" ∧ 61 ∈ LSMore.ages ∧ LS50.ageMark 61 = none := by
  decide

/-- 同一人可在不同岁数给出不同的表中读数。只按固定人型作答，不可能恢复年忌。 -/
theorem age_changes {A : Type} (person : A) :
    ¬ ∃ f : A → Prop, ∀ year : Nat, year = 60 ∨ year = 61 →
        (f person ↔ year ∈ LSMore.ages) := by
  rintro ⟨f,h⟩
  exact (by decide : 60 ∉ LSMore.ages) ((h 60 (.inl rfl)).mp ((h 61 (.inr rfl)).mpr (by decide)))

theorem distinct_ages :
    (Population.schedule 7).2.1 ∈ LSMore.ages ∧
    (Population.schedule 8).2.2.1 ∈ LSMore.ages ∧
    (Population.schedule 7).2.2.1 ∉ LSMore.ages ∧
    (Population.schedule 8).2.1 ∉ LSMore.ages := by decide


namespace Organs

open LSMore

def rows (i : Site) := match i with
  | 0 => liverForm
  | 1 => heartForm
  | 2 => spleenForm
  | 3 => lungForm
  | _ => kidneyForm

def shades (i : Site) := ["青","赤","黄","白","黑"].getD i.val ""
def traits := ["小","大","高","下","坚","脆","端正","偏倾"]

/-- 只在旧表这一处按 LSA.2583.a 的采用读法接续。底本记录和旧题不动。 -/
def adopted (r : Case) :=
  if r.line = 2583 ∧ r.result = ("形态","心下坚") then "心坚" else r.result.2

def chain (i : Site) := ((rows i).drop 8).zip ((rows i).take 8)

def coherent (i : Site) (useReading : Bool) (r : Case × Case) : Bool :=
  r.1.given == ["候" ++ Mechanism.organ i] && r.2.given == [Mechanism.organ i] &&
  r.1.result.1 == "形态" && r.2.result.1 == "本藏所述" &&
  (if useReading then adopted r.1 else r.1.result.2) == Mechanism.organ i ++ r.2.focus

set_option maxHeartbeats 1000000 in
theorem full_table :
    (∀ i : Site, (rows i).length = 16 ∧
      (chain i).map (fun r => r.2.focus) = traits ∧
      ((chain i).map (fun r => r.1.focus)).take 2 = [shades i ++ "色小理","粗理"] ∧
      (chain i).all (coherent i true)) ∧
    (ring.flatMap (fun i => ((chain i).filter fun r => !coherent i false r).map
      (fun r => (r.1.line,r.1.focus,r.1.result.2)))) = [(2583,"𩩲𩨗长","心下坚")] ∧
    (ring.map shades).Nodup := by decide

abbrev Axis := Fin 8
abbrev Form := Site → Axis → Prop

/-- 固定同人同窗。direct 为原表各候的独立完整前件。
    shade 是另一观察中确已辨出的色位。转入本篇仍分别查部位和语义。 -/
structure Input where
  direct : Form
  shade : Site
  fine : Prop
  useColour : Site → Prop
  useCoarse : Site → Prop
  exclusive : Site → Prop
  loose : Prop
  coarse : Prop
  thin : Prop
  weak : Prop

def seed (e : Input) (i : Site) (a : Axis) :=
  e.direct i a ∨ (a = 0 ∧ e.fine ∧ e.useColour i ∧ i = e.shade) ∨
  (a = 1 ∧ e.coarse ∧ e.useCoarse i)

def allFive (s : Form) (a : Axis) := ∀ i, s i a

def consistent (e : Input) :=
  ∀ i, e.exclusive i → seed e i 0 → ¬seed e i 1

/-- general 按八种“五藏皆”分别记录原段所述。第 1 位为五脏皆大的一组判断。
    只保留大小相斥这个可撤项假设，其他相斥关系不自行补入。 -/
def Fits (e : Input) (s : Form) (general : Axis → Prop) (openSkin wind bi : Prop) :=
  (∀ i a, seed e i a → s i a) ∧
  (∀ i, e.exclusive i → s i 0 → ¬s i 1) ∧
  (∀ a, allFive s a → general a) ∧
  Constitution.Valid e.loose e.coarse e.thin e.weak openSkin wind bi

theorem least (e : Input) (ok : consistent e) :
    Fits e (seed e) (allFive (seed e)) (e.loose ∨ e.coarse ∧ e.thin)
      (e.weak ∧ (e.loose ∨ e.coarse ∧ e.thin)) (e.coarse ∧ e.weak) :=
  ⟨fun _ _ => id,ok,fun _ => id,Constitution.least _ _ _ _⟩

theorem compatible (e : Input) :
    (∃ s g l w b, Fits e s g l w b) ↔ consistent e := by
  constructor
  · rintro ⟨s,g,l,w,b,h,x,_⟩ i ex a c
    exact x i ex (h _ _ a) (h _ _ c)
  · exact fun ok => ⟨_,_,_,_,_,least e ok⟩

/-- 任意多个脏位和“皆”判断的精确肯定闭包。 -/
theorem forced (e : Input) (ok : consistent e) (wanted : Form) (allWanted : Axis → Prop) :
    (∀ s g l w b, Fits e s g l w b →
      (∀ i a, wanted i a → s i a) ∧ (∀ a, allWanted a → g a)) ↔
    (∀ i a, wanted i a → seed e i a) ∧ (∀ a, allWanted a → allFive (seed e) a) := by
  constructor
  · exact fun h => h _ _ _ _ _ (least e ok)
  · rintro ⟨f,k⟩ s g l w b ⟨d,_,z,_⟩
    exact ⟨fun i a p => d i a (f i a p),fun a p => z a (fun i => d i a (k a p i))⟩

theorem five_large_and_both (e : Input) (ok : consistent e) :
    (∀ s g l w b, Fits e s g l w b → g 1 ∧ w ∧ b) ↔
    e.weak ∧ e.coarse ∧ (e.loose ∨ e.thin) ∧
      ∀ i, e.direct i 1 ∨ e.useCoarse i := by
  constructor
  · intro h
    obtain ⟨g,⟨m,l⟩,c,_⟩ := h _ _ _ _ _ (least e ok)
    refine ⟨m,c,l.imp id And.right,fun i => ?_⟩
    have p := g i
    simp [seed,c] at p
    exact p
  · rintro ⟨m,c,h,d⟩ s g l w b ⟨base,_,gen,v⟩
    refine ⟨gen 1 (fun i => base i 1 ?_), (Constitution.forcedPair _ _ _ _).mpr ⟨m,c,h⟩ l w b v⟩
    exact (d i).imp id (fun p => .inr ⟨rfl,c,p⟩)

/-- 固定一个色位时，其余四脏必须逐一补证。该位也可由独立资料得到。 -/
theorem five_small (e : Input) :
    allFive (seed e) 0 ↔
      (e.direct e.shade 0 ∨ e.fine ∧ e.useColour e.shade) ∧
      ∀ i, i ≠ e.shade → e.direct i 0 := by
  simp [allFive,seed]
  grind

theorem four_more (i : Site) : (ring.filter (· != i)).length = 4 := by
  have count : ∀ j : Site, (ring.filter (· != j)).length = 4 := by decide
  exact count i

/-- 两个互斥名录可各有黑色所见。这里只比较太阴一项与水形一组。
    太阴的厚皮与两处黑色是否对齐，各有开关。 -/
structure Black where
  taiyin : Prop
  water : Prop
  useTaiyin : Prop
  useWater : Prop
  useSkin : Prop
  directDark : Prop
  directThick : Prop
  fine : Prop

def dark (e : Black) := e.directDark ∨ e.taiyin ∧ e.useTaiyin ∨ e.water ∧ e.useWater
def thick (e : Black) := e.directThick ∨ e.taiyin ∧ e.useSkin

def Joint (e : Black) (skin pulse large small kidney : Prop) :=
  (thick e → skin) ∧ LSMore.Outer skin pulse large small ∧
  (dark e ∧ e.fine → kidney)

theorem joint_iff (e : Black) :
    (∀ s p l a k, Joint e s p l a k → l ∧ a ∧ k) ↔
    thick e ∧ dark e ∧ e.fine := by
  constructor
  · intro h
    have v : Joint e (thick e) (thick e) (thick e) (thick e) (dark e ∧ e.fine) :=
      ⟨id,⟨id,id,id⟩,id⟩
    exact ⟨(h _ _ _ _ _ v).1,(h _ _ _ _ _ v).2.2⟩
  · rintro ⟨t,d,f⟩ s p l a k ⟨u,v,h⟩
    exact ⟨(LSMore.paired v (u t)).1,(LSMore.paired v (u t)).2,h ⟨d,f⟩⟩

def fromTaiyin : Black := ⟨True,False,True,False,True,False,False,True⟩
def fromWater : Black := ⟨False,True,False,True,False,False,False,True⟩

theorem separated :
    LS71.Assignment fromTaiyin.taiyin fromTaiyin.water False False False False ∧
    LS71.Assignment fromWater.taiyin fromWater.water False False False False ∧
    Joint fromTaiyin True True True True True ∧
    Joint fromWater False False False False True ∧
    Joint fromWater True True True True True ∧
    ¬ Joint fromWater False False False False False := by
  simp [LS71.Assignment,fromTaiyin,fromWater,Joint,dark,thick,LSMore.Outer]

end Organs


namespace Hangzhou

/-- Wu 等表 2。沿用分主型的兼夹与不兼夹人数，再配上同一行的另有倾向数。 -/
abbrev Row := External.Row × Nat
def rows : List Row := External.hangzhou.zip [927,595,562,381,292,166,64,51]
def n (r : Row) := External.size r.1
def a (r : Row) := r.1.yes
def b (r : Row) := r.2
def lo (r : Row) := a r + b r - n r
def hi (r : Row) := a r

def eligible (r : Row) := a r < b r ∧ b r < n r ∧ n r < a r+b r ∧ lo r+1 < hi r

/-- x 为兼夹又另有倾向人数。另三格依次为仅兼夹、仅倾向、两项均无。 -/
def cells (r : Row) (x : Nat) :=
  ∃ u v w : Nat, x+u = a r ∧ x+v = b r ∧ x+u+v+w = n r

def support (r : Row) (x : Nat) :=
  (if 0 < x then 1 else 0) + (if x < a r then 1 else 0) +
  (if x < b r then 1 else 0) + (if a r + b r < n r + x then 1 else 0)

def interior (r : Row) (x : Nat) := if lo r < x ∧ x < hi r then 1 else 0

theorem range (r : Row) (h : eligible r) (x : Nat) :
    cells r x ↔ lo r ≤ x ∧ x ≤ hi r := by
  unfold eligible lo hi at *
  constructor
  · rintro ⟨u,v,w,z⟩
    omega
  · intro k
    exact ⟨a r-x,b r-x,n r+x-(a r+b r),by omega⟩

theorem three_or_four (r : Row) (h : eligible r) (x : Nat) (p : cells r x) :
    support r x = 3 + interior r x := by
  rw [range _ h] at p
  unfold eligible support interior lo hi at *
  repeat' first | omega | split

def valid (rs : List Row) (x : Row → Nat) := ∀ r ∈ rs, eligible r ∧ cells r (x r)
def extra (rs : List Row) (x : Row → Nat) := (rs.map fun r => interior r (x r)).sum
def full (rs : List Row) (x : Row → Nat) := (rs.map fun r => support r (x r)).sum

theorem exact_sum (rs : List Row) (x : Row → Nat) (h : valid rs x) :
    full rs x = 3 * rs.length + extra rs x := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have c := h r (by simp)
    have sub := ih (fun i hi => h i (by simp [hi]))
    simp only [full,extra,List.map_cons,List.sum_cons,List.length_cons,
      three_or_four r c.1 _ c.2] at sub ⊢
    omega

theorem counts :
    rows.length = 8 ∧ (rows.map n).sum = 4500 ∧ (rows.map lo).sum = 926 ∧
    (rows.map hi).sum = 2388 ∧
    rows.all (fun r => a r < b r && b r < n r && n r < a r+b r && lo r+1 < hi r) :=
  by decide

theorem extremes :
    valid rows lo ∧ valid rows hi ∧ valid rows (fun r => lo r + 1) ∧
    full rows lo = 24 ∧ full rows hi = 24 ∧ full rows (fun r => lo r + 1) = 32 := by
  have ok : ∀ r ∈ rows, eligible r := by
    intro r hr
    have := List.all_eq_true.mp counts.2.2.2.2 r hr
    simpa [eligible, and_assoc] using this
  refine ⟨?_,?_,?_,by decide,by decide,by decide⟩
  all_goals
    intro r hr
    have h := ok r hr
    refine ⟨h,(range _ h _).mpr ?_⟩
    try dsimp only
    unfold eligible at h
    omega

/-- 另保留平和及仅倾向两种实际非空记录，因而二十五个单值输入不够。
    即使把两张互斥名录接成三十个输入，仍需至多四行有四格。 -/
theorem capacity (x : Row → Nat) (h : valid rows x) :
    25 < 2 + full rows x ∧ (2 + full rows x ≤ 30 ↔ extra rows x ≤ 4) := by
  rw [exact_sum _ _ h,counts.1]
  omega

end Hangzhou

end MedicalHarness.Unified.Typology
