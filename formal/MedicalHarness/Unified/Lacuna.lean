import MedicalHarness.Global.Interpretation.Alternatives
import MedicalHarness.Unified.Core

/-! 从有平行文字的候选位推导计数界限。相同条号可以指不同段。
逐书所列拟方只在所说的药列层面做配对。 -/
namespace MedicalHarness.Unified.Lacuna

/-- 先固定有序候选域。真为略去该项，不能靠交换次序增加解释数。 -/
def omissions : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n+1, 0 => (omissions n 0).map (false :: ·)
  | n+1, k+1 => (omissions n (k+1)).map (false :: ·) ++ (omissions n k).map (true :: ·)

theorem omissions_iff (n k : Nat) (xs : List Bool) :
    xs ∈ omissions n k ↔ xs.length = n ∧ xs.count true = k := by
  induction n generalizing k xs with
  | zero => cases k <;> cases xs <;> simp [omissions]
  | succ n ih =>
    cases k <;> cases xs with
    | nil => simp [omissions]
    | cons a xs => cases a <;> simp [omissions,ih]

theorem omissions_nodup (n k : Nat) : (omissions n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [omissions]
  | succ n ih =>
    cases k with
    | zero => exact (ih 0).map (false :: ·) (fun _ _ h e => h (List.cons.inj e).2)
    | succ k =>
      rw [omissions,List.nodup_append]
      refine ⟨(ih (k+1)).map (false :: ·) (fun _ _ h e => h (List.cons.inj e).2),
        (ih k).map (true :: ·) (fun _ _ h e => h (List.cons.inj e).2),?_⟩
      intro x hx y hy h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      cases h

/-- 只递推计数，不构造指数大小的全集。 -/
def counts : Nat → Nat × Nat × Nat
  | 0 => (0,0,0)
  | n+1 =>
    let c := counts n
    (c.1+1,c.2.1+c.1,c.2.2+c.2.1)

theorem omission_count (n : Nat) :
    (omissions n 0).length = 1 ∧ (omissions n 1).length = (counts n).1 ∧
    (omissions n 2).length = (counts n).2.1 ∧ (omissions n 3).length = (counts n).2.2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    simp [omissions,counts,h0,h1,h2,h3]

def pinned := [49,58,59,60,61,67,69,76,77,79,80,93,168,212]
def free := [21,22,45,91,98,103,104,105,107,118,123,134,137,139,140,147,149,
  153,159,160,161,162,163,164,194,195,219,221,228,238,250,257,258,279,354,359,380]

theorem forty_eight :
    (pinned ++ free).Nodup ∧ pinned.length + free.length = 48 + 3 ∧
    (omissions free.length 3).length = 7770 ∧ (omissions (pinned ++ free).length 3).length = 20825 := by
  refine ⟨by decide,rfl,?_,?_⟩
  · rw [(omission_count _).2.2.2]; rfl
  · rw [(omission_count _).2.2.2]; rfl

/-- 先前条号共二十九个。两段另分与同篇存段计入分别为三个开关。 -/
def previous := [48,75,76,203,211,259,89,20,25,26,29,57,62,63,64,65,66,68,
  70,71,72,73,82,157,165,233,248,353,254]

def sweat (fork29 fork75 localText : Bool) :=
  previous.length + fork29.toNat + fork75.toNat + localText.toNat

theorem previous_iff (a b : Bool) :
    previous.Nodup ∧ (sweat a b false = 31 ↔ a ∧ b) ∧
    (sweat a b true = 31 ↔ a ≠ b) := by cases a <;> cases b <;> decide

/-- 两份索引必须共享分段。〔76〕前段水药、后段虚烦的条号相同。
    若一条只能归一个题头，则这两份带锚的回指不可能同时实现。 -/
theorem overlap :
    previous.filter (fun j => (pinned ++ free).contains j) = [76] ∧
    76 ∈ pinned ∧
    (76,1) ≠ ((76,2) : Nat × Nat) := by decide

theorem clause_exclusion {A : Type} (owner : Nat → A) {a b : A}
    (first : owner 76 = a) (second : owner 76 = b) : a = b := first.symm.trans second

/-- 〔120〕、〔121〕、〔324〕、〔330〕四个平行段。
    坚持太阳篇、或要求第四段的禁令动作也相同，会分别漏掉不同位置。 -/
def parallel (sunOnly sameAction : Bool) :=
  [120,121] ++ (if sunOnly then [] else [324]) ++ (if sunOnly || sameAction then [] else [330])

theorem four_limit (s a : Bool) :
    (parallel s a).length = 4 ↔ s = false ∧ a = false := by cases s <;> cases a <;> decide

/-- 保留〔166〕主句、方禁、〔324〕前后两支。是否把开方与给药对齐，
    是否采平行篇虚家禁吐，均由跨病例的两个前提决定。 -/
def Guarded (align transfer main supplied lost weak chest cold : Prop) :=
  ∃ prescribe noGive advise noEmesis : Prop,
    (main → prescribe) ∧ (supplied → lost ∨ weak → noGive) ∧
    (main → advise) ∧ (chest → advise) ∧ (cold → noEmesis) ∧
    (transfer → weak → noEmesis) ∧ (align → supplied → prescribe → ¬noGive) ∧
    (advise → ¬noEmesis)

theorem guard_iff (a t m s l w c d : Prop) :
    Guarded a t m s l w c d ↔
      ¬(a ∧ m ∧ s ∧ (l ∨ w)) ∧ ¬((m ∨ c) ∧ (d ∨ (t ∧ w))) := by
  constructor
  · rintro ⟨_,_,_,_,rx,ban,main,prior,after,pair,localBan,exclusive⟩
    constructor
    · rintro ⟨ha,hm,hs,hw⟩
      exact localBan ha hs (rx hm) (ban hs hw)
    · rintro ⟨mc,dt⟩
      exact exclusive (mc.elim main prior) (dt.elim after fun tw => pair tw.1 tw.2)
  · rintro ⟨first,second⟩
    exact ⟨m,s ∧ (l ∨ w),m ∨ c,d ∨ (t ∧ w),id,fun hs hw => ⟨hs,hw⟩,
      Or.inl,Or.inr,Or.inl,fun ht hw => .inr ⟨ht,hw⟩,
      fun ha hs hm h => first ⟨ha,hm,hs,h.2⟩,fun mc dt => second ⟨mc,dt⟩⟩

/-- 虚家没有另给制本时，方禁对齐本身不造成禁吐。 -/
theorem supply_matters (a t : Prop) :
    Guarded a t True False False True False False ↔ ¬t := by simp [guard_iff]

/-- 三、四坐标沿用旧表，限拟方的大类。按《悬解》《高注》《歌括》《发微》顺序。 -/
def pairs : List (Nat × Nat) := [(0,2),(1,0),(1,3),(2,1)]

theorem paired_image :
    pairs.Nodup ∧ pairs.length = 4 ∧
    (∀ x ∈ [0,1,2], x ∈ pairs.map Prod.fst) ∧
    (∀ y ∈ [0,1,2,3], y ∈ pairs.map Prod.snd) ∧
    (0,0) ∉ pairs := by decide

theorem second_identifies {x y z : Nat} (h : (x,z) ∈ pairs) (k : (y,z) ∈ pairs) : x = y := by
  -- 只用胶姜汤一侧查第一条相合记录，逐一核实它也回答其余同类记录。
  let lookup j := ((pairs.find? fun p => p.2 == j).map Prod.fst).getD pairs.length
  have det := (Core.recover_iff (· ∈ pairs) Prod.snd Prod.fst).mp ⟨lookup,by decide⟩
  exact det (x,z) (y,z) h k rfl

theorem first_loses :
    (1,0) ∈ pairs ∧ (1,3) ∈ pairs ∧ (0 : Nat) ≠ 3 := by decide

/-- 单一全局来源。两个问题分别可按一本书回答，不能各自挑一本再说同出一书。 -/
theorem scope_obstruction :
    (∃ p ∈ pairs, p.1 = 0) ∧ (∃ p ∈ pairs, p.2 = 0) ∧
    ¬∃ p ∈ pairs, p.1 = 0 ∧ p.2 = 0 := by
  obtain ⟨_,_,first,second,missing⟩ := paired_image
  refine ⟨List.mem_map.mp (first 0 (by decide)),List.mem_map.mp (second 0 (by decide)),?_⟩
  rintro ⟨⟨a,b⟩,h,rfl,rfl⟩
  exact missing h

end MedicalHarness.Unified.Lacuna
