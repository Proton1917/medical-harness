import MedicalHarness.Unified.Expansion
import MedicalHarness.Unified.RecipeFactors
import MedicalHarness.Unified.Core
import MedicalHarness.Global.Interpretation.Alternatives
import MedicalHarness.Global.Coverage
import MedicalHarness.Global.Books.BC
import MedicalHarness.Studies.SH06A
import MedicalHarness.Studies.SH06C
import MedicalHarness.Studies.SH11B
import MedicalHarness.Studies.JG02B
import MedicalHarness.Studies.JG06
import MedicalHarness.Studies.WB02K
import MedicalHarness.Studies.WB03F
import MedicalHarness.Studies.WB03H
import MedicalHarness.Studies.WB05B
import MedicalHarness.Studies.WBMoreNotes1
import MedicalHarness.Studies.WBMoreNotes2

/-! 性味相同的各主体可有不同的整组记载。逐项肯否、共同补全和方内加减分开比较。 -/
namespace MedicalHarness.Unified.HerbAction
open MedicalHarness.Studies BCCore

section Evidence
variable {X K Q : Type}

/-- 每题含条件、作用域和对象。未记一题不限制其回答。 -/
abbrev Within (s t : Q → Prop) := Global.Joint.Within s t
def Allowed (p n v : Q → Prop) := Within p v ∧ ∀ q, n q → ¬v q
def FitsAll (p n m : X → Q → Prop) := ∀ x, Allowed (p x) (n x) (m x)
def Consistent (p n : X → Q → Prop) := ∀ x q, p x q → ¬n x q

variable (p n : X → Q → Prop) (key : X → K)

theorem compatible (h : Consistent p n) : FitsAll p n p :=
  fun x => ⟨fun _ u => u, fun q a b => h x q b a⟩

private theorem vary_row (h : Consistent p n) (x : X) {v : Q → Prop}
    (hv : Allowed (p x) (n x) v) :
    ∃ m, FitsAll p n m ∧ m x = v ∧ ∀ y, y ≠ x → m y = p y := by
  obtain ⟨m,⟨_,hm⟩,hx,rest⟩ := Global.Interpretation.Alternatives.vary
    (fun _ => none) (fun i => Allowed (p i) (n i)) x rfl p
    ⟨fun _ _ e => by contradiction,compatible p n h⟩ v hv
  exact ⟨m,hm,hx,rest⟩

/-- 给定一组可见性味。所有题必须由同一主体支持，余行可同取最小补全。 -/
theorem joint_iff (h : Consistent p n) (k : K) (v : Q → Prop) :
    (∃ m, FitsAll p n m ∧ ∃ x, key x = k ∧ m x = v) ↔
    ∃ x, key x = k ∧ Allowed (p x) (n x) v := by
  constructor
  · rintro ⟨m,hm,x,hk,rfl⟩
    exact ⟨x,hk,hm x⟩
  · rintro ⟨x,hk,hx⟩
    obtain ⟨m,hm,eq,_⟩ := vary_row p n h x hx
    exact ⟨m,hm,x,hk,eq⟩

/-- 不增补任何医学假设时，由共同属性可以肯定的最大集合恰为记录交集。 -/
theorem guaranteed_iff (h : Consistent p n) (k : K) (q : Q) :
    (∀ m, FitsAll p n m → ∀ x, key x = k → m x q) ↔ ∀ x, key x = k → p x q :=
  ⟨fun a => a p (compatible p n h), fun a _ hm x e => (hm x).1 q (a x e)⟩

/-- 同类药物共用一个补全的充要条件。它可以把同类其他药物的记载强加给本药。 -/
theorem uniform_iff :
    (∃ f : K → Q → Prop, FitsAll p n (fun x => f (key x))) ↔
    ∀ x y, key x = key y → ∀ q, p x q → ¬n y q := by
  have per (q : Q) := Core.signed (fun x => p x q) (fun x => n x q) key
  constructor
  · rintro ⟨f,h⟩ x y e q
    exact (per q).mp ⟨fun k => f k q,fun z => (h z).1 q,fun z => (h z).2 q⟩ x y e
  · intro h
    have ex q := (per q).mpr (fun x y e => h x y e q)
    obtain ⟨f,fit⟩ := (Core.fixed _).mpr ex
    exact ⟨fun k q => f q k,fun x => ⟨fun q => (fit q).1 x,fun q => (fit q).2 x⟩⟩

/-- 要保留原先每一种联合补全，任意两个同类异物必须逐题同为明肯或同为明否。 -/
theorem conservative_iff (h : Consistent p n) :
    (∀ m, FitsAll p n m → ∃ f : K → Q → Prop, ∀ x, f (key x) = m x) ↔
    ∀ x y, x ≠ y → key x = key y → ∀ q, (p x q ∧ p y q) ∨ (n x q ∧ n y q) := by
  simp only [show ∀ m : X → Q → Prop,
    (∃ f : K → Q → Prop, ∀ x, f (key x) = m x) ↔ Core.Determines (fun _ => True) key m
      from fun m => by simpa using Core.recover_iff (fun _ => True) key m]
  constructor
  · intro all x y ne eq q
    have same := congrFun (all p (compatible p n h) x y trivial trivial eq) q
    have step (a b : X) (diff : b ≠ a) (e : key a = key b)
        (no : ¬p b q) : n a q := by
      apply Classical.byContradiction
      intro missing
      obtain ⟨m,ok,left,rest⟩ := vary_row p n h a (v := fun r => ¬n a r)
        ⟨fun r => h a r,fun _ u v => v u⟩
      apply no
      rw [← rest b diff,← all m ok a b trivial trivial e,left]
      exact missing
    by_cases a : p x q
    · exact Or.inl ⟨a,same.mp a⟩
    · exact Or.inr ⟨step x y (Ne.symm ne) eq (mt same.mpr a),step y x ne eq.symm a⟩
  · intro all m ok x y _ _ eq
    by_cases same : x = y
    · exact congrArg m same
    funext q
    rcases all x y same eq q with ⟨a,b⟩|⟨a,b⟩
    · simp [(ok x).1 q a,(ok y).1 q b]
    · simp [(ok x).2 q a,(ok y).2 q b]
end Evidence

section Positive
variable {Q A B X : Type}

/-- 只有正面记录时，整组可能回答是各记录向上扩充所得的并。 -/
abbrev Answers (r : (Q → Prop) → Prop) (v : Q → Prop) := Global.Joint.Covered r v

theorem covers_iff (r t : (Q → Prop) → Prop) :
    (∀ v, Answers r v → Answers t v) ↔
    ∀ s, r s → ∃ u, t u ∧ Within u s := by
  constructor
  · exact fun h s hs => h s ⟨s,hs,fun _ a => a⟩
  · rintro h v ⟨s,hs,sv⟩
    obtain ⟨u,hu,us⟩ := h s hs
    exact ⟨u,hu,fun q a => sv q (us q a)⟩

/-- 即使允许用原表外的记录作基底，原表中按包含极小的每一组都不可省略。 -/
theorem indispensable (r t : (Q → Prop) → Prop) (same : ∀ v, Answers r v ↔ Answers t v)
    (s : Q → Prop) (hs : r s) (minimal : ∀ u, r u → Within u s → u = s) : t s := by
  obtain ⟨w,hw,ws⟩ := (covers_iff _ _).mp (fun v => (same v).mp) _ hs
  obtain ⟨u,hu,uw⟩ := (covers_iff _ _).mp (fun v => (same v).mpr) _ hw
  have e := minimal u hu (fun q a => ws q (uw q a))
  subst u
  have eq : w = s := funext fun q => propext ⟨ws q,uw q⟩
  exact eq ▸ hw

/-- 分别补全主治和功效后任意合用，恰需同一主体能同时容纳这两组答案。 -/
theorem split_iff (d : X → A → Prop) (e : X → B → Prop) :
    (∀ a b, (∃ x, Within (d x) a) → (∃ y, Within (e y) b) →
      ∃ z, Within (d z) a ∧ Within (e z) b) ↔
    ∀ x y, ∃ z, Within (d z) (d x) ∧ Within (e z) (e y) := by
  constructor
  · exact fun h x y => h _ _ ⟨x,fun _ u => u⟩ ⟨y,fun _ u => u⟩
  · rintro h a b ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨z,hz,kz⟩ := h x y
    exact ⟨z,fun q u => hx q (hz q u),fun q u => hy q (kz q u)⟩
end Positive

section Decisions
variable {X K Q : Type}

/-- 每行有自身的加减指示。只让同一比较范围内、同一可见属性的行竞争。
    单调指已取得的正面依据可以继续使用。未记并不给出反面依据。 -/
def MonotoneRead (tests : Q → Prop) (read : K → (Q → Prop) → Prop) :=
  ∀ k a b, (∀ q, tests q → a q → b q) → read k a → read k b

/-- 对每个容许补全都要得到同一加减方向。下界来自加方最小补全和去方最大补全，
    反向直接用正面记录给出一个可实现的单调读法。 -/
theorem monotone_iff (key : X → K) (add : X → Prop) (p n : X → Q → Prop)
    (h : Consistent p n) (tests : Q → Prop) :
    (∃ read, MonotoneRead tests read ∧
      ∀ x v, Allowed (p x) (n x) v → (read (key x) v ↔ add x)) ↔
    ∀ x y, key x = key y → add x → ¬add y → ∃ q, tests q ∧ p x q ∧ n y q := by
  classical
  constructor
  · rintro ⟨read,mono,eq⟩ x y same ax ny
    have pos := (eq x _ (compatible p n h x)).mpr ax
    have neg : Allowed (p y) (n y) (fun q => ¬n y q) :=
      ⟨fun q => h y q, fun _ u v => v u⟩
    apply Classical.byContradiction
    intro no
    apply ny
    apply (eq y _ neg).mp
    rw [same] at pos
    exact mono _ _ _ (fun q t a b => no ⟨q,t,a,b⟩) pos
  · intro separate
    refine ⟨fun k v => ∃ x, key x = k ∧ add x ∧ ∀ q, tests q → p x q → v q,?_,?_⟩
    · rintro k a b sub ⟨x,e,u,w⟩
      exact ⟨x,e,u,fun q t hq => sub q t (w q t hq)⟩
    · intro y v ok
      refine ⟨?_,fun a => ⟨y,rfl,a,fun q _ => ok.1 q⟩⟩
      rintro ⟨x,e,u,w⟩
      apply Classical.byContradiction
      intro miss
      obtain ⟨q,t,hq,nq⟩ := separate x y e u miss
      exact ok.2 q nq (w q t hq)


/-- 不限制读法的单调性时，两行在任一方向有明确相反的已测证据就足够。
    必要性用两行的正证据在所测项上取并。 -/
theorem robust_iff (key : X → K) (add : X → Prop) (p n : X → Q → Prop)
    (h : Consistent p n) (tests : Q → Prop) :
    (∃ read : K → (Q → Prop) → Prop, ∀ x v, Allowed (p x) (n x) v →
      (read (key x) (fun q => tests q ∧ v q) ↔ add x)) ↔
    ∀ x y, key x = key y → add x → ¬add y →
      ∃ q, tests q ∧ ((p x q ∧ n y q) ∨ (n x q ∧ p y q)) := by
  let ok (z : X × (Q → Prop)) := Allowed (p z.1) (n z.1) z.2
  let obs (z : X × (Q → Prop)) := (key z.1,fun q => tests q ∧ z.2 q)
  have criterion := Core.signed (fun z => ok z ∧ add z.1) (fun z => ok z ∧ ¬add z.1) obs
  constructor
  · rintro ⟨read,fit⟩ x y e hx hy
    have disjoint := criterion.mp ⟨Function.uncurry read,
      fun z h => (fit _ _ h.1).mpr h.2,fun z h v => h.2 ((fit _ _ h.1).mp v)⟩
    apply Classical.byContradiction
    intro no
    let a := fun q => p x q ∨ tests q ∧ p y q
    let b := fun q => p y q ∨ tests q ∧ p x q
    have left : Allowed (p x) (n x) a := by
      refine ⟨fun _ u => .inl u,?_⟩
      rintro q v (u|⟨t,u⟩)
      · exact h x q u v
      · exact no ⟨q,t,.inr ⟨v,u⟩⟩
    have right : Allowed (p y) (n y) b := by
      refine ⟨fun _ u => .inl u,?_⟩
      rintro q v (u|⟨t,u⟩)
      · exact h y q u v
      · exact no ⟨q,t,.inl ⟨u,v⟩⟩
    apply disjoint (x,a) (y,b) _ ⟨left,hx⟩ ⟨right,hy⟩
    refine Prod.ext e ?_
    change (fun q => tests q ∧ a q) = (fun q => tests q ∧ b q)
    funext q
    apply propext
    simp only [a,b]
    grind only
  · intro separate
    obtain ⟨f,yes,no⟩ := criterion.mpr (by
      rintro ⟨x,a⟩ ⟨y,b⟩ eq ⟨left,hx⟩ ⟨right,hy⟩
      obtain ⟨q,t,opposed⟩ := separate x y (congrArg Prod.fst eq) hx hy
      have same := congrFun (congrArg Prod.snd eq) q
      rcases opposed with ⟨u,v⟩|⟨u,v⟩
      · exact right.2 q v (same.mp ⟨t,left.1 q u⟩).2
      · exact left.2 q u (same.mpr ⟨t,right.1 q v⟩).2)
    exact ⟨Function.curry f,fun x v h =>
      ⟨fun seen => Classical.byContradiction fun neg => no (x,v) ⟨h,neg⟩ seen,
       fun pos => yes (x,v) ⟨h,pos⟩⟩⟩

/-- 同一药物的一切固定属性在两个背景上都一样时，任何只读这些属性的函数均失败。 -/
theorem opposite {A B : Type} (x y : X) (read : X → A) (answer : X → B)
    (eq : read x = read y) (ne : answer x ≠ answer y) :
    ¬∃ f : A → B, ∀ z, f (read z) = answer z := by
  letI : Nonempty B := ⟨answer x⟩
  rintro ⟨f,h⟩
  exact ne ((Core.recover_iff (fun _ => True) read answer).mp
    ⟨f,fun z _ => h z⟩ x y trivial trivial eq)
end Decisions

section Organs
open Expansion.Tastes

/-- 按本草第一轮逐字记录重算。六个宾语保持原词，不将肝胆气替成肝气。 -/
def terms (s : Subject) (kind : Kind) :=
  (s.cells.filter (·.kind == kind)).map Cell.term

def traits (s : Subject) := (terms s .taste, terms s .nature, terms s .toxicity)

structure Occurrence where
  name : String
  flavour : String
  action : String
  target : String
  deriving DecidableEq

def focused (s : Subject) : List Occurrence :=
  s.cells.filterMap fun c =>
    if c.kind == .effect && ["肝氣","心氣","脾氣","肺氣","腎氣","肝膽氣"].contains c.term
    then some ⟨s.name,String.join (terms s .taste),c.verb,c.term⟩
    else none

def entries : List Occurrence := [
  ⟨"赤芝","苦","益","心氣"⟩, ⟨"黑芝","鹹","益","腎氣"⟩,
  ⟨"青芝","酸","補","肝氣"⟩, ⟨"白芝","辛","益","肺氣"⟩, ⟨"黃芝","甘","益","脾氣"⟩,
  ⟨"赤石英","苦","補","心氣"⟩,
  ⟨"青石脂","甘","養","肝膽氣"⟩, ⟨"赤石脂","甘","養","心氣"⟩,
  ⟨"黃石脂","甘","養","脾氣"⟩, ⟨"白石脂","甘","養","肺氣"⟩, ⟨"黑石脂","甘","養","腎氣"⟩,
  ⟨"玄參","苦","補","腎氣"⟩, ⟨"沙參","苦","益","肺氣"⟩,
  ⟨"石南","辛","養","腎氣"⟩, ⟨"粟米","鹹","養","腎氣"⟩, ⟨"羚羊角","鹹","安","心氣"⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem census : BC346.allRows.flatMap (fun d => d.all.flatMap focused) = entries := by decide

def color := five "青" "赤" "黃" "白" "黑"
def hue (x : Occurrence) := sites.find? fun i =>
  ["芝","石英","石脂"].any fun s => x.name == color i ++ s

/-- 仅问宾语中点到哪个脏，仍保留胆字。从四十九难取五色次序。 -/
def denotes (x : Occurrence) (o : Fin 5) : Bool :=
  x.target == organ o ++ "氣" || (o == 0 && x.target == "肝膽氣")
def agrees (x : Occurrence) (j : Fin 6) :=
  sites.any fun o => denotes x o && x.flavour == taste (row j o)

def counts (xs : List Occurrence) :=
  (List.finRange 6).map fun j => xs.countP (fun x => agrees x j)

set_option maxHeartbeats 2000000 in
theorem six_tables :
    NJ48.attributes[0]? = some ["肝主色","青","赤","黄","白","黑"] ∧
    counts (entries.take 5) = [5,0,0,0,1,3] ∧ counts entries = [8,3,3,3,4,5] ∧
    (["益","養","補","安"].map fun a => counts (entries.filter (·.action == a))) =
      [[4,1,1,1,1,2],[2,1,2,2,1,2],[2,0,0,0,1,1],[0,1,0,0,1,0]] ∧
    (∀ j, agrees ⟨"白石脂","甘","養","肺氣"⟩ j = false) := by decide

/- 前五芝的色与味同变。石脂五条的味性毒性相同，单凭这些输入不能区分所养对象。 -/
set_option maxHeartbeats 1200000 in
theorem contrast :
    (∀ x ∈ entries.take 5, ∃ o, hue x = some o ∧ x.flavour = taste (row 0 o)) ∧
    (∀ x ∈ entries, ∀ o, hue x = some o → denotes x o = true) ∧
    ((entries.filter fun x => (hue x).isSome).length = 11) ∧
    (∀ d ∈ (BC090.rows.drop 14).take 5, traits d.main = (["甘"],["平"],["無毒"])) ∧
    (∀ x ∈ (entries.drop 6).take 5, x.action = "養" ∧ x.flavour = "甘") := by decide

def readTarget (c : Option (Fin 5)) (a : String) : String :=
  match c with
  | some i => if i == 0 && a == "養" then "肝膽氣" else organ i ++ "氣"
  | none => if a == "安" then "心氣" else if a == "益" then "肺氣" else "腎氣"

/-- 对这十六个已记宾语，给出充分且必要的补项。未提该类宾语的其余药不参加。 -/
def observed (c a : Bool) (x : Occurrence) :=
  (if c then hue x else none,if a then x.action else "")

theorem minimal_read (c a : Bool) :
    (∃ f : Option (Fin 5) × String → String, ∀ x ∈ entries,
      f (observed c a x) = x.target) ↔ c = true ∧ a = true := by
  constructor
  · intro h
    have det := (Core.recover_iff (· ∈ entries) (observed c a) Occurrence.target).mp h
    have distinct (i j : Fin entries.length) (ne : entries[i].target ≠ entries[j].target) :
        observed c a entries[i] ≠ observed c a entries[j] :=
      fun eq => ne (det _ _ (List.get_mem _ i) (List.get_mem _ j) eq)
    have color := distinct ⟨7,by decide⟩ ⟨8,by decide⟩ (by decide)
    have action := distinct ⟨11,by decide⟩ ⟨12,by decide⟩ (by decide)
    cases c <;> cases a <;>
      first | exact ⟨rfl,rfl⟩ | exact (color rfl).elim | exact (action rfl).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun x => readTarget x.1 x.2,by decide⟩

/-- 两组反例中，增加味、性、毒性，仍分别不能替代色或动作。 -/
theorem same_traits :
    traits BC121.rows[12].main = (["苦"],["微寒"],["無毒"]) ∧
    traits BC161.rows[11].main = traits BC121.rows[12].main ∧
    traits BC090.rows[15].main = traits BC090.rows[16].main ∧
    entries[7].action = entries[8].action ∧ entries[7].target ≠ entries[8].target ∧
    hue entries[11] = hue entries[12] ∧ entries[11].target ≠ entries[12].target := by decide

/- 即使按行挑列，仍有一条无可选列。若各动作分别固定一列，至多九条相合。 -/
def hits (a : String) (j : Fin 6) :=
  entries.countP (fun x => x.action == a && agrees x j)

set_option maxHeartbeats 2000000 in
theorem ceiling :
    entries.filter (fun x => !((List.finRange 6).any (agrees x))) = [entries[9]] ∧
    (∀ a b c d, hits "益" a + hits "養" b + hits "補" c + hits "安" d ≤ 9) ∧
    hits "益" 0 + hits "養" 0 + hits "補" 0 + hits "安" 1 = 9 := by
  refine ⟨by decide,?_,by decide⟩
  intro a b c d
  have ha := (by decide : ∀ i, hits "益" i ≤ 4) a
  have hb := (by decide : ∀ i, hits "養" i ≤ 2) b
  have hc := (by decide : ∀ i, hits "補" i ≤ 2) c
  have hd := (by decide : ∀ i, hits "安" i ≤ 1) d
  omega
end Organs

section Encoding
open RecipeFactors

/-- 比较色、味两种首坐标。色值 5 只表示不在这五色系列。
    后两轴始终为原动作、原宾语。 -/
def cell (byColor : Bool) (x : Occurrence) : Row :=
  (if byColor then ((hue x).map Fin.val).getD 5 else
      ["酸","苦","甘","辛","鹹"].idxOf x.flavour,
    ["益","養","補","安"].idxOf x.action,
    ["肝氣","心氣","脾氣","肺氣","腎氣","肝膽氣"].idxOf x.target)

def data (byColor : Bool) := (entries.map (cell byColor)).eraseDups

def boxes (byColor : Bool) : List Box :=
  if byColor then
    [([0],[1],[5]),([0],[2],[0]),([1],[0,1,2],[1]),([2],[0,1],[2]),([3],[0,1],[3]),
     ([4],[0,1],[4]),([3,5],[0],[3]),([5],[1,2],[4]),([5],[3],[1])]
  else
    [([0],[2],[0]),([1],[2],[1,4]),([2],[0,1],[2]),([2],[1],[1,2,3,4,5]),
     ([1,3],[0],[3]),([2,3,4],[1],[4]),([4],[0,1],[4]),([4],[3],[1]),([1],[0],[1,3])]

def pack (byColor : Bool) : List Row :=
  if byColor then
    [(0,1,5),(0,2,0),(5,3,1),(2,0,2),(3,1,3),(5,0,3),(4,0,4),(5,1,4),(1,0,1)]
  else
    [(0,2,0),(4,3,1),(1,2,4),(1,0,1),(3,0,3),(2,0,2),(4,0,4),(3,1,4),(2,1,1)]

set_option maxHeartbeats 3000000 in
theorem equal_cost (v : Bool) : Minimum (data v) [0,1,2] 9 := by
  cases v
  · exact ⟨boxes_upper _ (boxes false) (by decide) (by decide),
      fun k => lower_bound _ _ k (pack false) (by decide) (by decide)⟩
  · exact ⟨boxes_upper _ (boxes true) (by decide) (by decide),
      fun k => lower_bound _ _ k (pack true) (by decide) (by decide)⟩

/- 同为九个共享标记，一种首坐标和动作可决定宾语，另一种不能。 -/
set_option maxHeartbeats 1000000 in
theorem different_answers :
    (∀ x ∈ data true, ∀ y ∈ data true, x.1 = y.1 → x.2.1 = y.2.1 → x.2.2 = y.2.2) ∧
    (2,1,1) ∈ data false ∧ (2,1,2) ∈ data false ∧
    (data true).length = 15 ∧ (data false).length = 16 := by decide

end Encoding

section Transfers
open WBCore

/-- 逐一回到原方前件与加减。局部前件以该方已成立为背景。 -/
theorem changes :
    WB02K.paths[34] = ⟨923,["自利","腹满","小便清长","脉濡而小"],["病在太阴、加减附子理中汤"]⟩ ∧
    WBMoreNotes2.notes02K[19] = ⟨924,["偏湿","脏阴无热"],["理中去人参甘草加茯苓厚朴"]⟩ ∧
    WB03H.paths[2] = ⟨1276,["久痢","小便不通","厌食欲呕"],["加减理阴煎"]⟩ ∧
    JG06.branches[28].needs = ["黄耆建中汤","腹满"] ∧
    JG06.branches[28].conclusion = "去枣加茯苓" ∧
    SH06C.readings[34].groups = [["腹痛"]] ∧ SH06C.readings[34].claim = "去黄芩加芍药" ∧
    SH11B.readings[23].groups = [["小便利"]] ∧ SH11B.readings[23].claim = "去茯苓" ∧
    SH11B.readings[35].groups = [["小便不利"]] ∧ SH11B.readings[35].claim = "加茯苓" :=
  by decide

/-- 两组去加对照。第一个参数选本处成对列出的药，第二个参数选所加或所去者。 -/
def pair (sweet add : Bool) : Subject :=
  if sweet then (if add then BC064.rows[6].main else BC001.rows[4].main)
  else (if add then BC121.rows[9].main else BC121.rows[19].main)

def notes (s : Subject) :=
  (s.cells.filter (fun c => c.kind == .effect || c.kind == .indication)).map
    (fun c => (c.kind,c.guardText,c.verb,c.term))

def distinctNotes (sweet side : Bool) :=
  (notes (pair sweet side)).filter fun q => !(notes (pair sweet (!side))).contains q

theorem pair_sources :
    (([false,true].map fun b => ((pair b false).name,(pair b true).name)) =
      [("黃芩","芍藥"),("甘草","茯苓")]) ∧
    traits (pair true true) = (["甘"],["平"],["無毒"]) ∧
    traits (pair true false) = traits (pair true true) ∧
    traits (pair false false) = (["苦"],["平"],["無毒"]) ∧
    traits (pair false true) = (["苦"],["平"],["有小毒"]) ∧
    traits BC079.rows[1].main = traits (pair true true) := by decide

/- 两组所加者均明载而所去者未列的相同记录。反向没有一项。
    这是对记载做差，不主张未列的作用在现实中为假。 -/
set_option maxHeartbeats 1500000 in
theorem two_clues :
    ((distinctNotes false true).filter fun q => (distinctNotes true true).contains q) =
      [(.indication,"","","寒熱"),(.effect,"","利","小便")] ∧
    ((distinctNotes false false).filter fun q => (distinctNotes true false).contains q) = [] :=
  by decide

theorem sweet_obstruction (K : Type) (background : K) :
    ¬∃ f : K × (List String × List String × List String) → Bool,
      ∀ added, f (background,traits (pair true added)) = added :=
  opposite false true (fun b => (background,traits (pair true b))) id
    (congrArg (fun v => (background,v)) pair_sources.2.2.1) (by decide)

/-- 若所问是未定的实际属性，取两药都具备所有正面属性的共同补全即已足够反驳。
    加与去只指所考的方内指令。 -/
theorem open_limit {Q : Type} (pos : Bool → Q → Prop) :
    ¬∃ f : (Q → Prop) → Bool, ∀ added v, Within (pos added) v → f v = added := by
  rintro ⟨f,h⟩
  exact opposite false true (fun _ (_ : Q) => True) id rfl Bool.false_ne_true
    ⟨f,fun added => h added _ (fun _ _ => trivial)⟩

theorem receivers :
    has BC281.rows ⟨298,.main,"雷丸",.effect,"","利","丈夫"⟩ = true ∧
    has BC281.rows ⟨298,.main,"雷丸",.effect,"","不利","女子"⟩ = true ∧
    has BC281.rows ⟨298,.main,"雷丸",.effect,"作膏摩","除","小兒百病"⟩ = true ∧
    answers WB05B.paths[12] ["吴瑭","产后","虚寒"] = ["不可用白芍"] ∧
    answers WB05B.paths[13] ["吴瑭","产后","虚热"] = ["宜用白芍收阴"] ∧
    answers WB05B.paths[12] ["吴瑭","产后"] = [] ∧
    answers WB05B.paths[13] ["吴瑭","产后"] = [] :=
  ⟨BC281.ointmentRecorded1,BC281.ointmentRecorded2,BC281.ointmentRecorded3,by decide⟩

theorem ephedra :
    SH06A.readings[17].groups = [["微利"]] ∧ SH06A.readings[17].claim = "去麻黄加荛花" ∧
    SH06A.readings[20].groups = [["喘"]] ∧ SH06A.readings[20].claim = "去麻黄加杏仁" ∧
    JG02B.branches[19].needs = ["防己黄耆汤","喘"] ∧
    JG02B.branches[19].conclusion = "加麻黄半两" ∧
    answers WB03F.paths[13] ["本条秋湿冬寒","脉数有汗"] = ["小青龙去麻辛"] ∧
    answers WB03F.paths[14] ["本条秋湿冬寒","大汗出"] = ["倍桂枝减干姜加麻黄根"] ∧
    has BC079.rows ⟨80,.part,"葉",.effect,"覆麻黃","能令","出汗"⟩ = true ∧
    has BC079.rows ⟨80,.main,"大棗",.effect,"","能令","出汗"⟩ = false := by decide

/-- 两个校疑的最短障碍。第一条试把单味主治强制为方中必留，第二条试由加药反推
    单味主治。分别保留校疑采信、对象与范围对齐、采纳方文和强推法四项。 -/
def Bridges (accept same useRule force inFormula treat : Bool → Prop) :=
  (accept false → same false → treat false) ∧
  (accept true → same true → ¬treat true) ∧
  (useRule false → ¬inFormula false) ∧ (useRule true → inFormula true) ∧
  (force false → treat false → inFormula false) ∧
  (force true → inFormula true → treat true)

theorem bridge_iff (accept same useRule force : Bool → Prop) :
    (∃ inFormula treat, Bridges accept same useRule force inFormula treat) ↔
      ∀ i, ¬(accept i ∧ same i ∧ useRule i ∧ force i) := by
  constructor
  · rintro ⟨u,t,a,b,c,d,e,f⟩ (_|_) ⟨x,y,z,w⟩
    · exact c z (e w (a x y))
    · exact b x y (f w (d z))
  · intro off
    refine ⟨fun i => if i then useRule true else force false ∧ accept false ∧ same false,
      fun i => if i then force true ∧ useRule true else accept false ∧ same false,
      fun x y => ⟨x,y⟩,?_,?_,id,fun w h => ⟨w,h⟩,fun w z => ⟨w,z⟩⟩
    · rintro x y ⟨w,z⟩
      exact off true ⟨x,y,z,w⟩
    · rintro z ⟨w,x,y⟩
      exact off false ⟨x,y,z,w⟩
end Transfers

section FormulaGuard
open WBCore

/- 在杏苏散的制本与方论都已给定时，热甚加黄芩另有“泄瀉腹滿者不用”。
   三处谓词先各取自己的证据。兼字与分项能否读回合称，方向分别试验。 -/
theorem scutellaria :
    traits BC121.rows[19].main = (["苦"],["平"],["無毒"]) ∧
    has BC121.rows ⟨140,.main,"黃芩",.indication,"","","泄利"⟩ = true ∧
    WBMoreNotes1.notes01I[3] = ⟨393,["杏苏散","兼泄泻腹满"],["加苍术厚朴"]⟩ ∧
    WBMoreNotes1.notes01I[5] = ⟨393,["杏苏散","热甚"],["加黄芩"]⟩ ∧
    WBMoreNotes1.notes01I[6] = ⟨393,["杏苏散","泄泻腹满"],["不用黄芩"]⟩ := by decide

/-- u 是合称，c 是带兼字的读法，d、b 是泄泻和腹满两项。 -/
structure Signs where
  u : Prop
  c : Prop
  d : Prop
  b : Prop

structure Links where
  pack : Prop
  loose : Prop
  full : Prop
  withToJoint : Prop
  jointToWith : Prop

def le (x y : Signs) := (x.u → y.u) ∧ (x.c → y.c) ∧ (x.d → y.d) ∧ (x.b → y.b)

def aligned (r : Links) (x : Signs) :=
  (r.pack → x.d → x.b → x.u) ∧ (r.loose → x.u → x.d) ∧ (r.full → x.u → x.b) ∧
  (r.withToJoint → x.c → x.u) ∧ (r.jointToWith → x.u → x.c)

def close (r : Links) (x : Signs) : Signs :=
  let u := x.u ∨ (r.pack ∧ x.d ∧ x.b) ∨ (r.withToJoint ∧ x.c)
  ⟨u, x.c ∨ (r.jointToWith ∧ u), x.d ∨ (r.loose ∧ u), x.b ∨ (r.full ∧ u)⟩

theorem least (r : Links) (x : Signs) :
    le x (close r x) ∧ aligned r (close r x) ∧
      ∀ y, le x y → aligned r y → le (close r x) y := by
  refine ⟨⟨Or.inl,Or.inl,Or.inl,Or.inl⟩,?_,?_⟩
  · refine ⟨?_,fun a b => .inr ⟨a,b⟩,fun a b => .inr ⟨a,b⟩,?_,fun a b => .inr ⟨a,b⟩⟩
    · rintro p (d|⟨_,u⟩) (b|⟨_,v⟩)
      · exact .inr (.inl ⟨p,d,b⟩)
      · exact v
      · exact u
      · exact u
    · rintro p (t|⟨_,v⟩)
      · exact .inr (.inr ⟨p,t⟩)
      · exact v
  · rintro y ⟨a,b,c,d⟩ ⟨p,l,f,w,j⟩
    have u : (close r x).u → y.u := by
      rintro (e | ⟨e,g,h⟩ | ⟨e,g⟩)
      · exact a e
      · exact p e (c g) (d h)
      · exact w e (b g)
    exact ⟨u,fun h => h.elim b (fun t => j t.1 (u t.2)),
      fun h => h.elim c (fun t => l t.1 (u t.2)),
      fun h => h.elim d (fun t => f t.1 (u t.2))⟩

/-- 只查有据的正反要求。同一黄芩剂次的加与去互斥是另加的解释。 -/
def avoids (no v : Signs) (heat exclusive add remove : Prop) :=
  (no.u → ¬v.u) ∧ (no.c → ¬v.c) ∧ (no.d → ¬v.d) ∧ (no.b → ¬v.b) ∧
  (heat → no.u → add) ∧ (v.d → v.b → remove) ∧ (exclusive → add → ¬remove)

theorem guard_iff (r : Links) (x no : Signs) (heat exclusive : Prop) :
    (∃ v add remove, le x v ∧ aligned r v ∧ avoids no v heat exclusive add remove) ↔
    avoids no (close r x) heat exclusive (heat ∧ no.u) ((close r x).d ∧ (close r x).b) := by
  constructor
  · rintro ⟨v,a,b,s,t,h⟩
    have m := (least r x).2.2 v s t
    unfold le at m
    unfold avoids at *
    grind only
  · exact fun h => ⟨_,_,_,(least r x).1,(least r x).2.1,h⟩

/-- 给足热甚与两项、明否合称时，唯一必要的正向词义限制是“两项到合称”。
    单独排斥加与去也可拒绝这一输入，但不解释合称。 -/
theorem overlap_iff (r : Links) (heat exclusive : Prop) :
    (∃ v a b, le ⟨False,False,True,True⟩ v ∧ aligned r v ∧
      avoids ⟨True,False,False,False⟩ v heat exclusive a b) ↔
      ¬r.pack ∧ ¬(heat ∧ exclusive) := by
  rw [guard_iff]
  simp only [avoids,close]
  grind only
end FormulaGuard

end MedicalHarness.Unified.HerbAction
