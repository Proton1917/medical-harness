import MedicalHarness.Studies.SH07C
import MedicalHarness.Studies.SH08C
import MedicalHarness.Studies.SH08E
import MedicalHarness.Studies.SH10
import MedicalHarness.Studies.WB01B

/-! 同案复诊的两项记录。原文、编者按和人工判读见连续医案留出检验。
书名和段号只标识证据。预测函数不接收出处、后诊或处置结果。 -/
namespace MedicalHarness.Unified.CaseSeries

open MedicalHarness.Studies
open MedicalHarness.Studies.WBCore

/-! ## 白虎汤原方的两项禁令 -/

/-- 脉浮、发热、无汗、表未解的合取还要限定在伤寒语境。
    吴氏四条分别取现成的第九条分支。 -/
def zhong (cold floating hot dry : Bool) (outside : Option Bool) : Bool :=
  cold && (SH07C.indications floating hot dry false outside).1

def wu (given : List String) : Prop :=
  ∃ r ∈ [WB01B.paths[12], WB01B.paths[13], WB01B.paths[14], WB01B.paths[15]],
    "不可与白虎" ∈ answers r given

theorem wu_iff (g : List String) :
    wu g ↔ "脉浮弦而细" ∈ g ∨ "脉沉" ∈ g ∨ "不渴" ∈ g ∨ "汗不出" ∈ g := by
  simp [wu, answers_iff, WB01B.paths]

/-- 同一诊次且无汗可以转作汗不出时，前一条触发足以触发后一条。 -/
theorem guard_transfer {c p f s : Bool} {o : Option Bool} {g : List String}
    (h : zhong c p f s o) (aligned : s → "汗不出" ∈ g) : wu g := by
  simp [zhong, SH07C.indications] at h
  exact (wu_iff _).mpr (.inr (.inr (.inr (aligned h.2.1.2))))

theorem guard_limits :
    (zhong true true true true true ∧ wu ["汗不出"]) ∧
    (¬zhong true true true false true ∧ wu ["不渴"]) ∧
    (zhong true true true true true ∧ ¬wu []) ∧
    (¬zhong false true true true true ∧ wu ["汗不出"]) := by
  simp [wu_iff, zhong, SH07C.indications]

/-- W197 额汗和身汗分开。既有第236条的第一支在两种投影下不同。
    这里只比较证据槽。阳明、齐颈而还等没有就此被给定。 -/
theorem sweat_site (neck urine drink : Bool) :
    (SH08E.verdict true true false true neck urine drink).1 = true ∧
    (SH08E.verdict false true false true neck urine drink).1 = false ∧
    (SH08E.verdict false true false true neck urine drink).2 =
      (neck && urine && drink) := by simp [SH08E.verdict]

/-! ## 逐诊转录

    第一位身热，第二位汗出。p 肯定，m 明否，x 未定。
    每一小列是一案，不跨列取相邻诊对。 -/

abbrev Sign := Option Bool
abbrev Report := Sign × Sign
abbrev Address := Nat × Nat
abbrev Row := Address × Report
abbrev Link := Row × Row

def z (n : Nat) (r : Report) : Row := ((0,n),r)
def w (n : Nat) (r : Report) : Row := ((1,n),r)
def pp : Report := (true,true)
def pm : Report := (true,false)
def px : Report := (true,none)
def mp : Report := (false,true)
def mx : Report := (false,none)
def xp : Report := (none,true)
def xm : Report := (none,false)
def xx : Report := (none,none)

def zhang : List (List Row) := [
  [z 2 pp, z 4 xx, z 6 xx, z 8 xx, z 10 xx, z 12 xx, z 14 xx],
  [z 16 pm, z 18 pm, z 20 xm, z 22 px, z 24 xx, z 26 xx, z 28 xx, z 30 xx, z 32 xx,
   z 34 xx, z 36 xx, z 38 xx, z 40 pp, z 42 px, z 45 xx, z 47 xp, z 49 mp, z 51 xx, z 53 xx],
  [z 55 pp, z 57 px, z 59 xp],
  [z 61 pp, z 63 pp, z 65 px, z 68 xx],
  [z 70 px, z 72 pp],
  [z 74 px, z 76 px],
  [z 78 xx],
  [z 80 xx],
  [z 82 px, z 84 xm],
  [z 86 px, z 88 xx],
  [z 90 px],
  [z 92 xx, z 95 xp, z 97 xx],
  [z 99 xx],
  [z 101 xx],
  [z 103 pm, z 106 pp],
  [z 108 px],
  [z 110 xx],
  [z 112 px],
  [z 115 px, z 117 px],
  [z 119 px, z 121 mx],
  [z 124 pp, z 126 xx],
  [z 128 xx, z 130 xx, z 132 xx, z 134 xx, z 136 xx],
  [z 138 pm],
  [z 140 xx],
  [z 142 xx],
  [z 145 xx, z 147 xx],
  [z 149 xx],
  [z 151 px],
  [z 153 xx],
  [z 155 pp]]

def wang : List (List Row) := [
  [w 1 pm],
  [w 4 xx, w 6 xx, w 9 px, w 13 xx, w 16 xx, w 19 xx, w 21 xx],
  [w 24 px, w 29 xx],
  [w 32 xx, w 35 xx, w 38 xx, w 41 xx, w 44 mx, w 47 xx],
  [w 49 xp, w 51 xx, w 54 xp, w 56 xp],
  [w 59 xp],
  [w 62 pp],
  [w 64 xx, w 66 xx, w 68 xx],
  [w 71 xx],
  [w 73 pp, w 76 xp, w 78 xx, w 82 px, w 85 xx, w 87 xx, w 90 xx, w 92 xx,
   w 95 xx, w 98 xx, w 100 xx, w 102 xx, w 105 xp, w 107 px],
  [w 110 xx, w 113 xx, w 116 xx, w 119 xx, w 122 xx, w 125 xx],
  [w 127 xx],
  [w 130 xx, w 132 xp, w 136 xp, w 140 xx],
  [w 142 xx],
  [w 145 pm],
  [w 149 pm, w 153 pm, w 154 mp],
  [w 157 xx],
  [w 160 xx, w 163 mp],
  [w 165 xx, w 167 xx, w 170 xx],
  [w 174 xx, w 177 xx],
  [w 179 xx, w 183 xx, w 185 xx, w 190 xx],
  [w 192 pp],
  [w 194 pm],
  [w 197 pp],
  [w 204 xx]]

def links (cases : List (List Row)) : List Link :=
  cases.flatMap fun series => series.zip series.tail

def allLinks := links (zhang ++ wang)

def totals (cases : List (List Row)) : List Nat :=
  [cases.length, cases.flatten.length, cases.countP (fun c => 1 < c.length),
   (links cases).length, (links cases).countP (fun e => e.2.2.1.isSome)]

theorem denominators :
    totals zhang = [30,74,15,44,13] ∧ totals wang = [25,72,13,47,7] ∧
    totals (zhang ++ wang) = [55,146,28,91,20] := by decide

/-! ## 固定规则与事后下界 -/

abbrev Guess := Report → Sign

def persist (r : Report) : Sign := r.1
def afterSweat (r : Report) : Sign :=
  if r.1 == some true then r.2.map (!·) else none

def wrong (p : Guess) (e : Link) : Nat :=
  match p e.1.2, e.2.2.1 with
  | some a, some b => if a == b then 0 else 1
  | _, _ => 0

def mass (cost : Link → Nat) (d : List Link) := (d.map cost).sum
def width (p : Guess) (e : Link) : Nat := if (p e.1.2).isSome then 1 else 2

def trial (p : Guess) (d : List Link) :=
  [d.countP (fun e => (p e.1.2).isSome),
   d.countP (fun e => (p e.1.2).isSome && e.2.2.1.isSome),
   mass (wrong p) d, mass (width p) d]

theorem scores :
    trial persist allLinks = [27,12,2,155] ∧
    trial afterSweat allLinks = [12,8,5,170] ∧
    trial (fun _ => none) allLinks = [0,0,0,182] := by decide

/-- 只比较有记录的下诊。未知不对恢复函数强加答案。
    给定任意输入表示，固定单值恢复的充要条件是没有同输入异答。 -/
theorem recovery_iff {I : Type} (seen : I → Bool → Prop) :
    (∃ f : I → Bool, ∀ i y, seen i y → f i = y) ↔
      ∀ i, ¬ (seen i true ∧ seen i false) := by
  classical
  constructor
  · rintro ⟨f,h⟩ i ⟨a,b⟩
    exact Bool.noConfusion ((h i _ a).symm.trans (h i _ b))
  · intro h
    refine ⟨fun i => decide (seen i true), ?_⟩
    rintro i (_|_) a
    · exact decide_eq_false (fun b => h i ⟨b,a⟩)
    · exact decide_eq_true a

/-- 即使允许看本书在该案内此前每一诊的两项记录，徐、杨两案
    首次留存的记录仍完全相同，下一诊相反。 -/
theorem history_loss (decode : List Report → Bool) :
    [z 115 px, z 117 px] ∈ zhang ∧ [z 119 px, z 121 mx] ∈ zhang ∧
    ¬ (some (decode [(z 115 px).2]) = (z 117 px).2.1 ∧
       some (decode [(z 119 px).2]) = (z 121 mx).2.1) := by
  refine ⟨by decide, by decide, ?_⟩
  change ¬ (some (decode [px]) = some true ∧ some (decode [px]) = some false)
  simp

theorem sub_mass {a b : List Link} (h : a.Sublist b) (f : Link → Nat) :
    mass f a ≤ mass f b := by
  unfold mass
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons₂ x _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem pointwise_mass (f g : Link → Nat) (h : ∀ e, f e ≤ g e) (a : List Link) :
    mass f a ≤ mass g a := by
  unfold mass
  induction a with
  | nil => exact Nat.le_refl _
  | cons e _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h e) ih

/-- 按原序摘出十个不同诊对。相同输入各有相反结局，其中两项都未定者有两对。 -/
def conflicts : List Link := [
  (z 16 pm, z 18 pm), (z 38 xx, z 40 pp), (z 47 xp, z 49 mp),
  (z 115 px, z 117 px), (z 119 px, z 121 mx), (w 6 xx, w 9 px),
  (w 41 xx, w 44 mx), (w 105 xp, w 107 px), (w 153 pm, w 154 mp),
  (w 160 xx, w 163 mp)]

theorem observed_floor (p : Report → Bool) :
    5 ≤ mass (wrong (some ∘ p)) allLinks := by
  have h := sub_mass (show conflicts.Sublist allLinks by decide) (wrong (some ∘ p))
  have pair (a : Bool) :
      (if a == true then 0 else 1) + (if a == false then 0 else 1) = 1 := by
    cases a <;> decide
  have hp : mass (wrong (some ∘ p)) conflicts = 5 := by
    simp only [mass, conflicts, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      wrong, Function.comp_apply, z, w, pp, pm, mp, px, mx, xx, xp]
    have a := pair (p (true,false))
    have b := pair (p (none,none))
    have c := pair (p (none,true))
    have d := pair (p (true,none))
    omega
  exact hp ▸ h

def mixed (r : Report) : Bool := r == pm || r == xx || r == xp || r == px
def envelope (r : Report) : Sign := if mixed r then none else true

/-- 必须全中时，相同输入不能按实际结局选择是否加宽。 -/
theorem forced_broad (p : Guess) (hit : ∀ e ∈ allLinks, wrong p e = 0) :
    ∀ r, mixed r → p r = none := by
  have both (r : Report) (a b : Link) (am : a ∈ allLinks) (bm : b ∈ allLinks)
      (ra : a.1.2 = r) (rb : b.1.2 = r)
      (ya : a.2.2.1 = some true) (yb : b.2.2.1 = some false) :
      p r = none := by
    have ha := hit a am
    have hb := hit b bm
    rw [wrong, ra, ya] at ha
    rw [wrong, rb, yb] at hb
    cases he : p r with
    | none => rfl
    | some v => cases v <;> simp [he] at ha hb
  intro r hr
  simp only [mixed, Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with ((rfl|rfl)|rfl)|rfl
  · exact both pm (z 16 pm,z 18 pm) (w 153 pm,w 154 mp) (by decide) (by decide) rfl rfl rfl rfl
  · exact both xx (w 6 xx,w 9 px) (w 41 xx,w 44 mx) (by decide) (by decide) rfl rfl rfl rfl
  · exact both xp (w 105 xp,w 107 px) (z 47 xp,z 49 mp) (by decide) (by decide) rfl rfl rfl rfl
  · exact both px (z 115 px,z 117 px) (z 119 px,z 121 mx) (by decide) (by decide) rfl rfl rfl rfl

theorem width_floor (p : Guess) (hit : ∀ e ∈ allLinks, wrong p e = 0) :
    172 ≤ mass (width p) allLinks := by
  have h : mass (width envelope) allLinks = 172 := by decide
  rw [← h]
  apply pointwise_mass
  intro e
  by_cases m : mixed e.1.2
  · simp [width, envelope, m, forced_broad p hit _ m]
  · simp [width, envelope, m]; split <;> decide

theorem observed_sharp :
    trial (fun _ => true) allLinks = [91,20,5,91] ∧
    trial envelope allLinks = [10,5,0,172] ∧
    (∀ e ∈ allLinks, wrong envelope e = 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro e h
  exact of_decide_eq_true (List.all_eq_true.mp
    (show allLinks.all (fun a => decide (wrong envelope a = 0)) by decide) e h)

/-! ## 对同案每一诊只补全一次

    可以借全案资料事后补缺，不能改动明载值。一诊既是前一对的结局，
    又是后一对的输入，两处调用同一函数。 -/

abbrev Point := Bool × Bool
abbrev Fill := Address → Point
abbrev Rule := Point → Bool

def complete (m : Fill) (r : Row) : Point :=
  (r.2.1.getD (m r.1).1, r.2.2.getD (m r.1).2)

def miss (f : Rule) (s : Point) (b : Bool) : Nat := if f s == b then 0 else 1
def charge (f : Rule) (m : Fill) (e : Link) : Nat :=
  miss f (complete m e.1) (complete m e.2).1

def walk (f : Rule) (x : Point) : List Point → Nat
  | [] => 0
  | y :: ys => miss f x y.1 + walk f y ys

/-- 若有热时有汗、无汗都只能继以有热，则任意长轨迹都不能无误抵达无热。 -/
theorem drop_cost (f : Rule) (s t : Bool) (xs : List Point) :
    1 ≤ miss f (true,false) true + miss f (true,true) true +
      walk f (true,s) (xs ++ [(false,t)]) := by
  by_cases a : f (true,false) = true
  · by_cases b : f (true,true) = true
    · have h (s : Bool) : f (true,s) = true := by cases s <;> assumption
      simp only [miss, a, b, beq_self_eq_true, if_true, Nat.zero_add]
      induction xs generalizing s with
      | nil => simp [walk, miss, h]
      | cons x xs ih =>
        rcases x with ⟨u,v⟩
        cases u <;> simp [walk, miss, h]
        exact ih v
    · simp [miss, b]; omega
  · simp [miss, a]; omega

theorem same_case (f : Rule) :
    miss f (true,false) true + miss f (true,false) false = 1 := by
  unfold miss
  cases f (true,false) <;> decide

def obstacles : List Link := [
  (z 16 pm, z 18 pm), (z 40 pp, z 42 px), (z 42 px, z 45 xx),
  (z 45 xx, z 47 xp), (z 47 xp, z 49 mp),
  (z 55 pp, z 57 px), (z 103 pm, z 106 pp), (z 119 px, z 121 mx),
  (w 149 pm, w 153 pm), (w 153 pm, w 154 mp)]

theorem latent_floor (f : Rule) (m : Fill) : 3 ≤ mass (charge f m) allLinks := by
  apply Nat.le_trans _ (sub_mass (show obstacles.Sublist allLinks by decide) (charge f m))
  have a := drop_cost f (m (0,42)).2 true [complete m (z 45 xx), complete m (z 47 xp)]
  have b := drop_cost f (m (0,119)).2 (m (0,121)).2 []
  have c := same_case f
  simp only [List.cons_append, List.nil_append, walk, mass, obstacles, charge, complete, z, w,
    pp, pm, mp, px, mx, xx, xp, Option.getD, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil] at a b ⊢
  omega

/-- 只用作事后相容见证。未知身热在 W04、W18 和 Z02 已退后的尾段取无；
    其余取有。明载值优先于此填法。 -/
def witness (k : Address) : Point :=
  (!(if k.1 == 1 then [32,35,38,41,47,160].contains k.2 else [51,53].contains k.2), false)

theorem latent_sharp :
    mass (charge Prod.fst witness) allLinks = 3 ∧
    (allLinks.filter fun e => charge Prod.fst witness e == 1).map (fun e => e.1.1) =
      [(0,47),(0,119),(1,153)] := by decide

/-! ## 第二次留出的吴氏两门。书面连续与日期、发作有据分开检验。 -/

def f (n : Nat) (r : Report) : Row := ((2,n),r)
def c (n : Nat) (r : Report) : Row := ((3,n),r)

def wind : List (List Row) := [
  [f 1 xx, f 4 xx, f 7 xx, f 10 xx, f 13 xx, f 16 xx],
  [f 17 xp, f 20 xx, f 25 xx, f 28 xx, f 31 xx],
  [f 33 xp],
  [f 38 xx],
  [f 41 xx],
  [f 44 xx],
  [f 47 xx, f 50 mx],
  [f 51 xx],
  [f 53 xx, f 55 xp, f 58 xx, f 60 xx, f 61 xx]]

def cold : List (List Row) := [
  [c 1 xx, c 4 xx, c 7 xx, c 9 xx, c 11 xx, c 14 mx, c 17 mx, c 20 xx],
  [c 23 xp, c 26 xx, c 29 xx, c 31 xx, c 36 xx, c 37 xx, c 40 xx, c 43 xx],
  [c 46 xp, c 49 xx, c 51 xm, c 54 xx],
  [c 57 xx, c 64 xx, c 65 xx, c 68 xx, c 74 xx, c 75 px],
  [c 78 px, c 80 px],
  [c 82 px, c 84 px, c 86 xx, c 88 px, c 90 xx, c 92 xx, c 94 xx, c 96 xx,
   c 99 xx, c 101 xx, c 103 xx, c 105 xx],
  [c 108 xx, c 111 xx, c 113 xx, c 115 xx, c 118 xx, c 119 xx],
  [c 121 xm]]

def alignedCold : List Link :=
  (links cold).filter fun e => ![9,11,14,49,65,78,92].contains e.1.1.2

theorem other_books :
    totals wind = [9,23,4,14,1] ∧ totals cold = [8,47,7,39,6] ∧
    alignedCold.length = 32 ∧
    trial persist (links wind) = [0,0,0,28] ∧
    trial persist (links cold) = [6,3,0,72] ∧
    trial persist alignedCold = [4,1,0,60] ∧
    trial afterSweat (links wind ++ links cold) = [0,0,0,106] := by decide

theorem frozen :
    trial (fun _ => true) (links wind) = [14,1,1,14] ∧
    trial envelope (links wind) = [0,0,0,28] ∧
    trial (fun _ => true) (links cold) = [39,6,2,39] ∧
    trial envelope (links cold) = [3,1,1,75] ∧
    trial (fun _ => true) alignedCold = [32,3,0,32] ∧
    trial envelope alignedCold = [2,0,0,62] := by decide

/-- C86 的“自利不渴”给出两项。C88 追述旧候，当前已利止，
    不能从当诊口不渴补出自利。Z63 即使已给转矢气，仍缺试药经历。 -/
theorem episode_guards :
    SH10.readings[5].line = 998 ∧
    SH10.readings[5].groups = [["自利"],["不渴"]] ∧
    SHCore.fires SH10.readings[5] SHCore.firstOnly ∧
    ¬SHCore.fires SH10.readings[5] (SHCore.withoutGroup 0) ∧
    ¬SHCore.fires SH10.readings[5] (SHCore.withoutGroup 1) ∧
    SH08C.permit false true = none ∧ SH08C.permit true true = some true := by decide

/-- 不渴仅收本诊原称。严格读法不拆兼脉，不用局部无汗补全身无汗。
    本语料没有满足另两项脉名的原称，故仅据另外两项计数。 -/
def thirstAbsent : List Address :=
  [(0,108),(1,44),(2,17),(2,53),(3,84),(3,86),(3,88)]

def restricted (r : Row) : Bool :=
  r.2.2 == some false || thirstAbsent.contains r.1

theorem restricted_iff (r : Row) :
    restricted r ↔ wu ((if r.2.2 == some false then ["汗不出"] else []) ++
      if thirstAbsent.contains r.1 then ["不渴"] else []) := by
  rw [wu_iff]
  unfold restricted
  cases r.2.2 <;> cases h : thirstAbsent.contains r.1 <;> simp_all <;>
    split <;> simp_all

theorem triggered :
    ((zhang ++ wang ++ wind ++ cold).flatten.filter restricted).map Prod.fst =
      [(0,16),(0,18),(0,20),(0,84),(0,103),(0,108),(0,138),
       (1,1),(1,44),(1,145),(1,149),(1,153),(1,194),
       (2,17),(2,53),(3,51),(3,84),(3,86),(3,88),(3,121)] := by decide

def visits := (zhang ++ wang ++ wind ++ cold).flatten

/-- 不拆浮数、浮弦，不把一侧或一部的浮补成总脉。 -/
def floating : List Address :=
  [(2,7),(2,13),(2,17),(2,51),(3,108),(3,113),(3,115),(3,121)]

def alignedPulse (r : Row) := floating.contains r.1 && r.2.2 == some false

/-- 先放宽到不要求伤寒与表未解。浮、无汗仅在 C121 同见，身热未定。
    缺证只使该推导不触发，不表示病人没有发热或医者允许用方。 -/
theorem no_joint_support (r : Row) (hr : r ∈ visits) (domain : Bool) (o : Sign) :
    ¬zhong domain (floating.contains r.1) (r.2.1 == some true) (r.2.2 == some false) o := by
  have only : visits.filter alignedPulse = [c 121 xm] := by decide
  intro h
  simp only [zhong, SH07C.indications, Bool.and_eq_true] at h
  have key : r ∈ visits.filter alignedPulse := by
    simp only [List.mem_filter, alignedPulse, Bool.and_eq_true]
    exact ⟨hr, h.2.1.1.1, h.2.1.2⟩
  rw [only, List.mem_singleton] at key
  subst r
  exact Bool.noConfusion h.2.1.1.2

/-- 另试不分侧的兼脉可投到沉特征。这里只比较诊次集合。 -/
def sunken : List Address :=
  [(0,28),(0,121),(1,6),(1,44),(2,4),(2,10),(3,86),(3,88),(3,90),(3,105)]

theorem pulse_sensitivity :
    (visits.filter alignedPulse) = [c 121 xm] ∧
    (visits.filter (fun r => !restricted r && sunken.contains r.1)).map Prod.fst =
      [(0,28),(0,121),(1,6),(2,4),(2,10),(3,90),(3,105)] ∧
    (visits.filter (fun r => restricted r || sunken.contains r.1)).length = 27 := by decide

end MedicalHarness.Unified.CaseSeries
