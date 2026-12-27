import MedicalHarness.Unified.Measurement
import MedicalHarness.Unified.Irredundance
import MedicalHarness.Unified.Mechanism
import MedicalHarness.Unified.Trajectories
import MedicalHarness.Global.Books.NJ.Routes
import MedicalHarness.Global.Books.NJ.Original

/-! 固定顺序与时间原点，比较《素问》《灵枢》七条病传。
    原句片段仅作观察记录，另核对《难经》的所胜和传子两条路径。 -/
namespace MedicalHarness.Unified.CourseMatching
open MedicalHarness.Studies MedicalHarness.Global.Books.NJ

/-- 两组时标中哪些事件同指须事前给出。第二时标加平移量后放到第一轴上。 -/
def align (anchors : List (Nat × Nat)) (shift : Int) :=
  ∀ p ∈ anchors, (p.1 : Int) = (p.2 : Int) + shift

theorem align_iff (anchors : List (Nat × Nat)) :
    (∃ d, align anchors d) ↔
    ∀ p ∈ anchors, ∀ q ∈ anchors, p.1 + q.2 = q.1 + p.2 := by
  constructor
  · rintro ⟨d,h⟩ p a q b
    have := h p a
    have := h q b
    omega
  · intro h
    cases anchors with
    | nil => exact ⟨0,by simp [align]⟩
    | cons p l =>
      refine ⟨(p.1 : Int) - p.2,?_⟩
      intro q a
      have := h p (by simp) q a
      omega

/-- 每一对锚点给出一段允许平移量。有限多组时不必枚举时间轴。 -/
theorem windows (w : List (Int × Int)) :
    (∃ d, ∀ p ∈ w, p.1 ≤ d ∧ d ≤ p.2) ↔ ∀ p ∈ w, ∀ q ∈ w, p.1 ≤ q.2 := by
  constructor
  · rintro ⟨d,h⟩ p a q b
    exact Int.le_trans (h p a).1 (h q b).2
  · intro h
    induction w with
    | nil => exact ⟨0,by simp⟩
    | cons p t ih =>
      obtain ⟨d,k⟩ := ih fun x a y b => h x (by simp [a]) y (by simp [b])
      refine ⟨max p.1 (min p.2 d),?_⟩
      intro q b
      have hpp := h p (by simp) p (by simp)
      have hpq := h p (by simp) q b
      have hqp := h q b p (by simp)
      rcases List.mem_cons.mp b with rfl|a
      · omega
      · have := k q a
        omega

def marks (t : Nat) : List Nat → List Nat
  | [] => [t]
  | d::ds => t :: marks (t+d) ds

theorem marks_injective (t u : Nat) (xs ys : List Nat) :
    marks t xs = marks u ys ↔ t = u ∧ xs = ys := by
  induction xs generalizing t u ys with
  | nil =>
    cases ys with
    | nil => simp [marks]
    | cons d ys => cases ys <;> simp [marks]
  | cons a xs ih =>
    cases ys with
    | nil => cases xs <;> simp [marks]
    | cons b ys =>
      simp only [marks,List.cons.injEq,ih]
      constructor
      · rintro ⟨rfl,e,rfl⟩
        exact ⟨rfl,by omega,rfl⟩
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,rfl⟩

abbrev Pair := SW65.Transfer × LS42.Course

def calendar (p : Pair) :=
  (marks 0 p.1.intervals).zip (marks 0 (X18.intervals p.2))

def winter (p : Pair) :=
  p.1.winter = (if p.2.winter = "雞鳴" then "鸡鸣" else p.2.winter)

def compatible (adopt : Bool) (p : Pair) :=
  (∃ d, align (calendar p) d) ∧ winter p ∧ p.1.summer = X18.summer p.2 adopt

theorem all_clocks {p : Pair} (h : p ∈ X18.matched) :
    (calendar p).length = 5 ∧
    (∀ d, align (calendar p) d ↔ d = 0 ∧ p.1.origin ≠ "胃") ∧
    (∀ adopt, compatible adopt p ↔ p.1.origin ≠ "胃" ∧ (p.1.origin ≠ "肾" ∨ adopt)) := by
  have checked : X18.matched.all (fun q =>
      (calendar q).length == 5 && (calendar q)[0]? == some (0,0) &&
      ((calendar q).all (fun a => a.1 == a.2)) == (q.1.origin != "胃") &&
      (q.1.winter == (if q.2.winter = "雞鳴" then "鸡鸣" else q.2.winter)) == (q.1.origin != "胃") &&
      (q.1.summer == X18.summer q.2 false) == (q.1.origin != "肾") &&
      q.1.summer == X18.summer q.2 true) := by decide
  have c := List.all_eq_true.mp checked p h
  simp only [Bool.and_eq_true,beq_iff_eq] at c
  obtain ⟨⟨⟨⟨⟨len,first⟩,days⟩,win⟩,sm⟩,sum⟩ := c
  have all : align (calendar p) 0 ↔ p.1.origin ≠ "胃" := by
    simpa [align,List.all_eq_true,Int.ofNat_inj] using congrArg (fun b => b = true) days
  have w : winter p ↔ p.1.origin ≠ "胃" := by
    simpa [winter] using congrArg (fun b => b = true) win
  have s : p.1.summer = X18.summer p.2 false ↔ p.1.origin ≠ "肾" := by
    simpa using congrArg (fun b => b = true) sm
  have eq (d) : align (calendar p) d ↔ d = 0 ∧ p.1.origin ≠ "胃" := by
    constructor
    · intro a
      have z := a (0,0) (List.mem_of_getElem? first)
      have dz : d = 0 := by simpa using z.symm
      exact ⟨dz,all.mp (dz ▸ a)⟩
    · rintro ⟨rfl,hg⟩
      exact all.mpr hg
  refine ⟨len,eq,?_⟩
  intro adopt
  cases adopt
  · simp [compatible,eq,w,s]
  · simp [compatible,eq,w,sum]

/-- 胃组的全部可保锚点子集。起点与前三处一致，末点须独立平移四日。 -/
theorem gastric_anchors :
    calendar X18.matched[5] = [(0,0),(5,5),(8,8),(13,13),(19,15)] ∧
    ∀ l : List (Nat × Nat), (∀ p ∈ l, p ∈ calendar X18.matched[5]) →
      ((∃ d, align l d) ↔ (∀ p ∈ l, p.1 = p.2) ∨ ∀ p ∈ l, p = (19,15)) := by
  have row : calendar X18.matched[5] = [(0,0),(5,5),(8,8),(13,13),(19,15)] := by decide
  refine ⟨row,?_⟩
  intro l h
  rw [row] at h
  constructor
  · rintro ⟨d,k⟩
    by_cases z : d = 0
    · exact .inl fun p a => by have := k p a; omega
    · right
      intro p a
      have t := k p a
      have i := h p a
      simp only [List.mem_cons,List.not_mem_nil,or_false] at i
      rcases i with rfl|rfl|rfl|rfl|rfl <;> simp at t ⊢ <;> omega
  · rintro (a|b)
    · exact ⟨0,fun p m => by simp [a p m]⟩
    · exact ⟨4,fun p m => by rw [b p m]; decide⟩

theorem gastric_error (radius : Nat) :
    (∃ d : Int, - (radius : Int) ≤ d ∧ d ≤ radius ∧
      - (radius : Int) ≤ 19 - (15 + d) ∧ 19 - (15 + d) ≤ radius) ↔ 2 ≤ radius := by
  constructor
  · rintro ⟨d,h⟩
    omega
  · intro h
    exact ⟨2,by omega⟩


/-- 《素问》1320 至 1326 行。只截取三次转变各自的原句，不改字形。
    与独立列出的《灵枢》部位按起病处和步次配准。 -/
def signs : List (String × List String) := [
  ("心",["欬","脇支痛","閉塞不通，身痛體重"]),
  ("肺",["脇支滿痛","身重體痛","脹"]),
  ("肝",["體重身痛","脹","腰脊少腹痛脛痠"]),
  ("脾",["脹","少腹腰脊痛脛痠","背𦛗筋痛小便閉"]),
  ("肾",["背𦛗筋痛小便閉","腹脹","兩脇支痛"]),
  ("胃",["少腹腰脊痛䯒痠","背𦛗筋痛小便閉","身體重"]),
  ("膀胱",["少腹脹腰脊痛䯒痠","腹脹","身體痛"])]

structure Visit where
  origin : String
  prior : String
  gap : Nat
  words : String
  site : String
  deriving DecidableEq

def visits (p : Pair) : List Visit :=
  ((Routes.steps p.2).zip (p.1.intervals.zip ((signs.lookup p.1.origin).getD []))).map
    fun ((u,v),d,s) => ⟨p.1.origin,u,d,s,v⟩

def rows := X18.matched.flatMap visits

theorem intact :
    signs.map Prod.fst = SW65.transfers.map SW65.Transfer.origin ∧
    (X18.matched.all fun p =>
      (visits p).length == 3 &&
      (visits p).map Visit.gap == p.1.intervals.take 3 &&
      (visits p).map Visit.gap == p.2.visits.map Prod.fst &&
      (visits p).map Visit.words == ((signs.lookup p.1.origin).getD []) &&
      (visits p).map (fun v => (v.prior,v.site)) == Routes.steps p.2) ∧
    rows.length = 21 := by decide

/-- 允许任意日数编码。只在实际记录上要求恢复目的部位。 -/
def decodes {B C : Type} (key : Visit → B) (gap : Nat → C) :=
  ∃ f : B → C → String, ∀ v ∈ rows, f (key v) (gap v.gap) = v.site

theorem fiber_iff {B C : Type} (key : Visit → B) (gap : Nat → C) :
    decodes key gap ↔ ∀ x ∈ rows, ∀ y ∈ rows,
      key x = key y → gap x.gap = gap y.gap → x.site = y.site := by
  have pair : decodes key gap ↔
      ∃ f : B × C → String, ∀ x ∈ rows, f (key x,gap x.gap) = x.site :=
    ⟨fun ⟨f,h⟩ => ⟨fun t => f t.1 t.2,h⟩,fun ⟨f,h⟩ => ⟨fun b c => f (b,c),h⟩⟩
  rw [pair,Core.recover_iff (· ∈ rows) (fun x => (key x,gap x.gap)) Visit.site]
  constructor
  · exact fun h x a y b e d => h x y a b (Prod.ext e d)
  · exact fun h x y a b e => h x a y b (Prod.mk.inj e).1 (Prod.mk.inj e).2

def clash (key : Visit → String) (ls : List Visit) :=
  ls.flatMap fun x => (ls.filter fun y =>
    key x == key y && x.site != y.site).map (fun y => (x.gap,y.gap))

theorem clash_iff {C : Type} (key : Visit → String) (gap : Nat → C) :
    decodes key gap ↔ ∀ p ∈ clash key rows, gap p.1 ≠ gap p.2 := by
  rw [fiber_iff]
  constructor
  · intro f p h
    obtain ⟨x,a,q⟩ := List.mem_flatMap.mp h
    obtain ⟨y,b,rfl⟩ := List.mem_map.mp q
    obtain ⟨k,t⟩ := List.mem_filter.mp b
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at t
    exact fun d => t.2 (f x a y k t.1 d)
  · intro h x a y b e d
    apply Classical.byContradiction
    intro n
    exact h (x.gap,y.gap) (List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨b,by simp [e,n]⟩,rfl⟩⟩) d

set_option maxHeartbeats 1800000 in
theorem conflicts :
    clash Visit.words rows = [(3,1),(1,3)] ∧
    clash Visit.prior rows = [(1,3),(3,1),(3,1),(3,1),(3,1),(1,3),(1,3),(1,3)] := by
  decide

theorem time_code {C : Type} (gap : Nat → C) :
    (decodes Visit.words gap ↔ gap 1 ≠ gap 3) ∧
    (decodes Visit.prior gap ↔ gap 1 ≠ gap 3) := by
  rw [clash_iff,clash_iff,conflicts.1,conflicts.2]
  simp [ne_comm]

theorem exact_witness :
    (⟨"肾","膂膀胱",3,"腹脹","心"⟩ : Visit) ∈ rows ∧
    (⟨"膀胱","肾",1,"腹脹","小肠"⟩ : Visit) ∈ rows ∧
    (⟨"心","心",1,"欬","肺"⟩ : Visit) ∈ rows ∧
    (⟨"肾","心",3,"兩脇支痛","小肠"⟩ : Visit) ∈ rows := by decide

theorem independent_loss :
    ¬ decodes Visit.words (fun _ => ()) ∧ ¬ decodes Visit.prior (fun _ => ()) ∧
    decodes Visit.words (· == 1) ∧ decodes Visit.prior (· == 1) := by
  exact ⟨fun h => (time_code _).1.mp h rfl,fun h => (time_code _).2.mp h rfl,
    (time_code _).1.mpr (by decide),(time_code _).2.mpr (by decide)⟩


/-- 每次扣除整条同起病处路径。每步按已知前站计分。 -/
def seen {B : Type} [DecidableEq B] (key : Visit → String) (g : Nat → B) (x : Visit) :=
  rows.any fun y => decide (x.origin ≠ y.origin ∧ key x = key y ∧ g x.gap = g y.gap)

def score {B : Type} [DecidableEq B] (key : Visit → String) (g : Nat → B) :=
  (rows.filter (seen key g)).length

theorem coarsen {B C : Type} [DecidableEq B] [DecidableEq C]
    (key : Visit → String) (g : Nat → B) (f : B → C) :
    score key g ≤ score key (f ∘ g) := by
  have mono (x : Visit) : seen key g x → seen key (f ∘ g) x := by
    simp only [seen,List.any_eq_true,decide_eq_true_eq,Function.comp_apply]
    rintro ⟨y,a,o,k,t⟩
    exact ⟨y,a,o,k,congrArg f t⟩
  suffices ∀ l : List Visit,
      (l.filter (seen key g)).length ≤ (l.filter (seen key (f ∘ g))).length from this rows
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    by_cases a : seen key g x
    · simpa [a,mono x a] using ih
    · simp only [List.filter_cons,if_neg a]
      split <;> first | exact ih | exact Nat.le_succ_of_le ih

def splitDays (two five : Bool) (n : Nat) :=
  if n = 1 then false else if n = 2 then two else if n = 5 then five else true

def experiment (g : Nat → Bool) :=
  (score Visit.prior g,score Visit.words g)

set_option maxHeartbeats 3000000 in
theorem trials :
    experiment (splitDays false false) = (12,6) ∧
    experiment (splitDays false true) = (13,5) ∧
    experiment (splitDays true false) = (12,6) ∧
    experiment (splitDays true true) = (14,5) := by decide

theorem same_score (key : Visit → String) (g f : Nat → Bool)
    (eq : ∀ x ∈ rows, g x.gap = f x.gap) : score key g = score key f := by
  unfold score
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  unfold seen
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor <;> rintro ⟨y,a,o,k,t⟩ <;> exact ⟨y,a,o,k,by simpa [eq x hx,eq y a] using t⟩

/-- 对任意精细的日数编码，只要能精确恢复本表，跨起病处复用的上界就不超过这两个数。 -/
theorem transfer_bound {B : Type} [DecidableEq B] (g : Nat → B) (h : g 1 ≠ g 3) :
    score Visit.prior g ≤ 14 ∧ score Visit.words g ≤ 6 := by
  let f := fun b => decide (b ≠ g 1)
  let k := f ∘ g
  have dom : rows.all (fun v => [1,2,3,5].contains v.gap) := by decide
  have high (key : Visit → String) : score key g ≤ score key (splitDays (k 2) (k 5)) := by
    apply Nat.le_trans (coarsen key g f)
    apply Nat.le_of_eq
    apply same_score
    intro x a
    have t := List.all_eq_true.mp dom x a
    simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with t|t|t|t <;> simp [t,splitDays,k,f,Ne.symm h]
  have b : ∀ i j, score Visit.prior (splitDays i j) ≤ 14 ∧
      score Visit.words (splitDays i j) ≤ 6 := by
    intro i j
    change (experiment (splitDays i j)).1 ≤ 14 ∧ (experiment (splitDays i j)).2 ≤ 6
    cases i <;> cases j <;> simp [trials.1,trials.2.1,trials.2.2.1,trials.2.2.2]
  exact ⟨Nat.le_trans (high _) (b _ _).1,Nat.le_trans (high _) (b _ _).2⟩

/-- 输入只含《素问》起病处和到达各段的间隔。查表失败保留未知，绝不借用本组后继。 -/
def replay (g : Nat → Bool) (train : List Visit) (prior : String) :
    List Nat → Option (List String)
  | [] => some []
  | d :: ds => do
    let hit ← train.find? (fun v => v.prior == prior && g v.gap == g d)
    let tail ← replay g train hit.site ds
    return hit.site :: tail

def reconstruct (g : Nat → Bool) (exclude : Bool) (p : Pair) :=
  replay g (rows.filter (fun x => !exclude || x.origin != p.1.origin))
    p.1.origin (p.1.intervals.take 3)

def recovered (g : Nat → Bool) (exclude : Bool) :=
  (X18.matched.filter fun p =>
    reconstruct g exclude p == some ((Routes.steps p.2).map Prod.snd)).map (·.1.origin)

set_option maxHeartbeats 3000000 in
theorem recursive_recovery :
    recovered (splitDays true true) false = SW65.transfers.map SW65.Transfer.origin ∧
    recovered (splitDays false false) true = ["肺","脾"] ∧
    recovered (splitDays false true) true = ["肝","胃"] ∧
    recovered (splitDays true false) true = ["肺","脾"] ∧
    recovered (splitDays true true) true = ["肝","胃"] := by decide


/-- 允许细站移动而脏类不动。保留五脏标识，映射只用于比较传法。 -/
def fixed (π : String → String) :=
  π "心" = "心" ∧ π "肺" = "肺" ∧ π "肝" = "肝" ∧ π "脾" = "脾" ∧ π "肾" = "肾"

def rawEdges := rows.map (fun x => (x.prior,x.site))

def weak (law : NJ53.Edges) (π : String → String) :=
  ∀ e ∈ rawEdges, π e.1 = π e.2 ∨ (π e.1,π e.2) ∈ law

def strict (law : NJ53.Edges) (π : String → String) :=
  ∀ e ∈ rawEdges, (π e.1,π e.2) ∈ law

def basis : NJ53.Edges :=
  [("心","肺"),("肺","肝"),("肝","脾"),("脾","胃"),("胃","肾"),("肾","膂膀胱"),
   ("膂膀胱","心"),("心","小肠"),("膀胱","肾"),("肾","小肠"),("小肠","心")]

theorem basis_iff (e) : e ∈ rawEdges ↔ e ∈ basis := by
  have h : rawEdges.all (fun p => basis.contains p) ∧ basis.all (fun p => rawEdges.contains p) :=
    by decide
  exact ⟨fun a => List.contains_iff_mem.mp (List.all_eq_true.mp h.1 _ a),
    fun a => List.contains_iff_mem.mp (List.all_eq_true.mp h.2 _ a)⟩

theorem no_strict (π : String → String) (h : fixed π) : ¬ strict NJ53.overcomes π := by
  intro s
  have a := s ("脾","胃") ((basis_iff _).mpr (by decide))
  have b := s ("胃","肾") ((basis_iff _).mpr (by decide))
  obtain ⟨_,_,_,p,k⟩ := h
  simp [NJ53.overcomes,p] at a
  simp [NJ53.overcomes,a,k] at b

theorem no_child (π : String → String) (h : fixed π) : ¬ weak NJ53.nourishes π := by
  intro s
  have a := s ("心","肺") ((basis_iff _).mpr (by decide))
  simp [NJ53.nourishes,h.1,h.2.1] at a

def options (π : String → String) :=
  (π "胃" = "脾" ∨ π "胃" = "肾") ∧
  (π "膂膀胱" = "肾" ∨ π "膂膀胱" = "心") ∧
  (π "膀胱" = "脾" ∨ π "膀胱" = "肾") ∧ π "小肠" = "心"

theorem all_projections (π : String → String) (h : fixed π) :
    weak NJ53.overcomes π ↔ options π := by
  obtain ⟨c,l,g,p,k⟩ := h
  constructor
  · intro f
    have w := f ("脾","胃") ((basis_iff _).mpr (by decide))
    have b := f ("肾","膂膀胱") ((basis_iff _).mpr (by decide))
    have u := f ("膀胱","肾") ((basis_iff _).mpr (by decide))
    have i := f ("肾","小肠") ((basis_iff _).mpr (by decide))
    have j := f ("心","小肠") ((basis_iff _).mpr (by decide))
    simp [p,k,c,NJ53.overcomes] at w b u i j
    refine ⟨?_,?_,?_,?_⟩
    · exact w.imp Eq.symm id
    · exact b.imp Eq.symm id
    · exact u.symm
    · rcases i with t|t
      · rw [← t] at j
        simp at j
      · exact t
  · rintro ⟨w,b,u,i⟩ e a
    have eb := (basis_iff _).mp a
    simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at eb
    rcases eb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [c,l,g,p,k,i,NJ53.overcomes] <;>
      first | exact w | exact b | exact u | exact w.symm | exact b.symm | exact u.symm |
        exact w.imp Eq.symm id | exact b.imp Eq.symm id

def reading (stomach back bladder : Bool) (s : String) :=
  if s = "胃" then (if stomach then "肾" else "脾")
  else if s = "膂膀胱" then (if back then "心" else "肾")
  else if s = "膀胱" then (if bladder then "肾" else "脾")
  else if s = "小肠" then "心" else s

theorem realization (a b c : Bool) :
    fixed (reading a b c) ∧ weak NJ53.overcomes (reading a b c) := by
  have h : fixed (reading a b c) := by simp [fixed,reading]
  refine ⟨h,(all_projections _ h).mpr ?_⟩
  unfold options
  cases a <;> cases b <;> cases c <;> decide

/-- 三十五难明确列小肠、胃、膀胱和对应脏。是否把复合的膂膀胱也投到肾另议。 -/
def ascribed (π : String → String) :=
  π "小肠" = "心" ∧ π "胃" = "脾" ∧ π "膀胱" = "肾"

theorem remaining (π : String → String) (h : fixed π) (a : ascribed π) :
    weak NJ53.overcomes π ↔ π "膂膀胱" = "肾" ∨ π "膂膀胱" = "心" := by
  rw [all_projections _ h]
  simp [options,a.1,a.2.1,a.2.2]

theorem ambiguous :
    ascribed (reading false false true) ∧ ascribed (reading false true true) ∧
    reading false false true "膂膀胱" ≠ reading false true true "膂膀胱" := by
  unfold ascribed
  decide


namespace Grouped

open Trajectories.Timed

/-- 末候以可见终点 none 单列。段内未换脏的时间并入下一次换脏或末候。
    这里的 none 是终点符号；raw 另包一层 Option 区别真正省略项。 -/
def blocks (π : String → String) (last : String) (pending : List Nat) (wait : Nat) :
    List (Nat × String) → List (Block (Option String))
  | [] => [⟨pending,none,wait⟩]
  | (d,t)::rest =>
    let v := π (Routes.site t)
    if v = last then blocks π v (pending ++ [d]) wait rest
    else ⟨pending,some v,d⟩ :: blocks π v [] wait rest

theorem duration (π : String → String) (last : String) (pending : List Nat)
    (wait : Nat) (vs : List (Nat × String)) :
    elapsed ((blocks π last pending wait vs).map pack) =
      pending.sum + (vs.map Prod.fst).sum + wait := by
  induction vs generalizing last pending with
  | nil => simp [blocks,elapsed,pack]
  | cons a vs ih =>
    rcases a with ⟨d,t⟩
    rw [blocks]
    dsimp only
    split
    · rw [ih]
      simp [Nat.add_assoc]
    · simp only [List.map_cons,List.sum_cons]
      unfold elapsed at ih ⊢
      rw [List.map_cons,List.sum_cons,ih]
      simp [pack,Nat.add_assoc]

def profile (π : String → String) (r : LS42.Course) :=
  (blocks π (π (Routes.site r.start)) [] r.waits r.visits).map pack

theorem duration_exact (π : String → String) (r : LS42.Course) :
    elapsed (profile π r) = LS42.elapsed r := by
  unfold profile
  rw [duration]
  simp [LS42.elapsed]

def spine (π : String → String) (r : LS42.Course) :=
  π (Routes.site r.start) :: (profile π r).filterMap Prod.fst

def secondary (b : Bool) := reading false b true

def trace (b : Bool) :=
  LS42.routes.map (fun r =>
    (spine (secondary b) r, (profile (secondary b) r).map Prod.snd))

theorem profiles :
    trace false =
      [(["心","肺","肝","脾"],[1,3,5,3]),(["肺","肝","脾"],[3,1,15]),
       (["肝","脾","肾"],[3,8,3]),(["脾","肾"],[3,13]),(["脾","肾","心"],[5,8,2]),
       (["肾","心"],[6,6]),(["肾","心"],[6,3])] ∧
    trace true =
      [(["心","肺","肝","脾"],[1,3,5,3]),(["肺","肝","脾"],[3,1,15]),
       (["肝","脾","肾"],[3,8,3]),(["脾","肾","心"],[3,3,10]),(["脾","肾","心"],[5,3,7]),
       (["肾","心"],[3,9]),(["肾","心"],[6,3])] := by decide

/-- 所胜取换起点的前缀。没有给《难经》添加某一步应在何日发生的要求。 -/
theorem prefixes (b : Bool) (r : LS42.Course) (h : r ∈ LS42.routes) :
    let p := spine (secondary b) r
    p = NJ53.walk NJ53.overcomes (p.headD "") (p.length-1) ∧
    2 ≤ p.length ∧ p.length ≤ 4 ∧ p ≠ NJ53.walk NJ53.nourishes (p.headD "") (p.length-1) := by
  have test : LS42.routes.all (fun q =>
    let p := spine (secondary b) q
    p == NJ53.walk NJ53.overcomes (p.headD "") (p.length-1) &&
    2 ≤ p.length && p.length ≤ 4 &&
    p != NJ53.walk NJ53.nourishes (p.headD "") (p.length-1)) := by
    cases b <;> decide
  simpa [and_assoc] using List.all_eq_true.mp test _ h

theorem loss :
    spine (secondary false) LS42.routes[5] = spine (secondary false) LS42.routes[6] ∧
    Routes.steps LS42.routes[5] ≠ Routes.steps LS42.routes[6] ∧
    profile (secondary false) LS42.routes[5] ≠ profile (secondary false) LS42.routes[6] ∧
    spine (secondary false) LS42.routes[4] = spine (secondary true) LS42.routes[4] ∧
    profile (secondary false) LS42.routes[4] ≠ profile (secondary true) LS42.routes[4] ∧
    spine (secondary false) LS42.routes[3] ≠ spine (secondary true) LS42.routes[3] := by decide

theorem concordance :
    Original.explicit = ["心","肺","肝","脾","肾","心"] ∧
    (Original.explicit.drop 1 ++ ["肺"]) = NJ53.walk NJ53.overcomes "肺" 5 ∧
    spine (secondary false) LS42.routes[0] = Original.explicit.take 4 ∧
    Original.seventh = Original.explicit ++ ["肺"] ∧
    Original.sevenSteps = Original.seventh ++ ["肝"] := by decide

end Grouped


/-- 只问投影后的归类时，固定观察原句在表内究竟足不足够。 -/
def fromWords (π : String → String) :=
  ∃ f : String → String, ∀ x ∈ rows, f x.words = π x.site

set_option maxHeartbeats 1500000 in
theorem only_pair :
    (rows.flatMap fun x => (rows.filter fun y =>
       x.words == y.words && x.site != y.site).map (fun y => (x.site,y.site))) =
      [("心","小肠"),("小肠","心")] := by decide

theorem by_words_iff (π : String → String) :
    fromWords π ↔ π "心" = π "小肠" := by
  rw [fromWords,Core.recover_iff (· ∈ rows) Visit.words (fun x => π x.site)]
  refine ⟨fun h => h _ _ exact_witness.1 exact_witness.2.1 rfl,?_⟩
  intro same x y a b e
  change π x.site = π y.site
  by_cases k : x.site = y.site
  · exact congrArg π k
  have t : (x.site,y.site) ∈ [("心","小肠"),("小肠","心")] := by
    rw [← only_pair]
    exact List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨b,by simp [e,k]⟩,rfl⟩⟩
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at t
  rcases t with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> first | exact same | exact same.symm

theorem derive_from_path (π : String → String) (fix : fixed π) (law : weak NJ53.overcomes π) :
    fromWords π ∧ ¬ ∃ f : String → String, ∀ v ∈ rows, f v.prior = π v.site := by
  have c := ((all_projections π fix).mp law).2.2.2
  refine ⟨(by_words_iff _).mpr (fix.1.trans c.symm),?_⟩
  rintro ⟨f,h⟩
  have d : π "肺" = π "小肠" :=
    (h _ exact_witness.2.2.1).symm.trans (h _ exact_witness.2.2.2)
  simp [fix.2.1,c] at d

/-- 《灵枢·百病始生》第六十六另有同一完整片段。保留“伏冲之脉”与脾的区别时，
    不能只按这几个字对两个病程都作唯一归属。 -/
theorem held_out_text (π : String → String) (keep : π "伏冲之脉" ≠ π "脾") :
    ¬ ∃ f : String → String,
      (∀ x ∈ rows, f x.words = π x.site) ∧ f "體重身痛" = π "伏冲之脉" := by
  rintro ⟨f,h,p⟩
  have a : (⟨"肝","肝",3,"體重身痛","脾"⟩ : Visit) ∈ rows := by decide
  exact keep (p.symm.trans (h _ a))

theorem field_split (π : String → String) (fix : fixed π) (law : weak NJ53.overcomes π) :
    ∃ f : Bool → String → String,
      (∀ x ∈ rows, f false x.words = π x.site) ∧ f true "體重身痛" = π "伏冲之脉" := by
  obtain ⟨g,h⟩ := (derive_from_path π fix law).1
  exact ⟨fun b s => if b then π "伏冲之脉" else g s,h,rfl⟩


/-- 以一列共同记录同时实现两篇的阶段及读数。日间隔按两边独立的原表取出；
    还要保持两季时称、末候、起病处及给定候位关系。 -/
def allowed (B : String → String → Prop) (p : Pair) :=
  ∀ v ∈ visits p, B v.words v.site

abbrev Column := String × Nat × String

def both (p : Pair) (B : String → String → Prop) (adopt : Bool) :=
  ∃ l : List Column,
    l.map Prod.fst = (signs.lookup p.1.origin).getD [] ∧
    l.map (fun x => x.2.1) ++ [p.2.waits] = p.1.intervals ∧
    l.map Prod.snd = p.2.visits ∧ p.1.origin = X18.name p.2 ∧
    winter p ∧ p.1.summer = X18.summer p.2 adopt ∧
    ∀ u ∈ l, B u.1 (Routes.site u.2.2)

def columns (p : Pair) := ((signs.lookup p.1.origin).getD []).zip p.2.visits

theorem coupled {p : Pair} (h : p ∈ X18.matched) :
    (columns p).map Prod.fst = (signs.lookup p.1.origin).getD [] ∧
    (columns p).map Prod.snd = p.2.visits ∧
    (columns p).map (fun u => (u.1,Routes.site u.2.2)) =
      (visits p).map (fun v => (v.words,v.site)) := by
  have base : X18.matched.all (fun q =>
      (columns q).map Prod.fst == (signs.lookup q.1.origin).getD [] &&
      (columns q).map Prod.snd == q.2.visits &&
      (columns q).map (fun u => (u.1,Routes.site u.2.2)) ==
        (visits q).map (fun v => (v.words,v.site))) := by decide
  simpa [and_assoc] using List.all_eq_true.mp base p h

theorem unpair (l : List Column) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem joint_iff {p : Pair} (h : p ∈ X18.matched) (B : String → String → Prop) (adopt : Bool) :
    both p B adopt ↔
      (p.1.origin ≠ "胃" ∧ (p.1.origin ≠ "肾" ∨ adopt)) ∧ allowed B p := by
  have j := coupled h
  have ck : (∀ u ∈ columns p, B u.1 (Routes.site u.2.2)) ↔ allowed B p := by
    let pred := fun a : String × String => B a.1 a.2
    have e := congrArg (fun l => ∀ a ∈ l, pred a) j.2.2
    have map_all {U : Type} (l : List U) (f : U → String × String) :
        (∀ a ∈ l.map f, pred a) ↔ ∀ x ∈ l, pred (f x) :=
      Core.forall_iff (T := (· ∈ l.map f)) (U := (· ∈ l)) (p := f)
        (fun _ => List.mem_map) pred
    exact (map_all _ _).symm.trans ((Iff.of_eq e).trans (map_all _ _))
  have sums : p.1.intervals = X18.intervals p.2 ↔ ∃ d, align (calendar p) d := by
    rcases p with ⟨a,b⟩
    have full : X18.matched.all (fun u =>
        (u.1.intervals == X18.intervals u.2) == (u.1.origin != "胃")) := by decide
    have c := beq_iff_eq.mp (List.all_eq_true.mp full (a,b) h)
    simp only [(all_clocks h).2.1,exists_eq_left]
    simpa using congrArg (fun z => z = true) c
  rw [← (all_clocks h).2.2 adopt]
  unfold compatible
  rw [← sums,← ck]
  constructor
  · rintro ⟨l,a,b,c,_,e,f,g⟩
    have eq : columns p = l := by unfold columns; rw [← a,← c,unpair]
    refine ⟨⟨?_,e,f⟩,eq.symm ▸ g⟩
    unfold X18.intervals
    rw [← c,List.map_map]
    exact b.symm
  · rintro ⟨⟨a,b,c⟩,g⟩
    have start : p.1.origin = X18.name p.2 := by
      rcases p with ⟨u,v⟩
      exact (X18.match_iff.mp h).2.2
    refine ⟨columns p,j.1,?_,j.2.1,start,b,c,g⟩
    rw [a]
    unfold X18.intervals
    rw [← j.2.1,List.map_map]
    rfl

/-- 一套全表共同的分组函数给出所有兼容行的联合模型。 -/
theorem simultaneous (π : String → String) (fix : fixed π) (law : weak NJ53.overcomes π) :
    ∃ f : String → String, ∀ p ∈ X18.matched, ∀ adopt,
      both p (fun s t => f s = π t) adopt ↔ p.1.origin ≠ "胃" ∧ (p.1.origin ≠ "肾" ∨ adopt) := by
  obtain ⟨f,k⟩ := (derive_from_path π fix law).1
  refine ⟨f,?_⟩
  intro p h adopt
  rw [joint_iff h]
  exact ⟨And.left,fun a => ⟨a,fun v t => k v (List.mem_flatMap.mpr ⟨p,h,t⟩)⟩⟩

/-- 保留细站，限制为六个日数相容组仍然不能按原句唯一求站。 -/
theorem six_fail :
    ¬ ∃ f : String → String, ∀ p ∈ X18.matched, p.1.origin ≠ "胃" →
      both p (fun s t => f s = t) true := by
  rintro ⟨f,h⟩
  have a := ((joint_iff (p := X18.matched[4]) (List.getElem_mem _)
    (fun s t => f s = t) true).mp (h _ (List.getElem_mem _) (by decide))).2
  have b := ((joint_iff (p := X18.matched[6]) (List.getElem_mem _)
    (fun s t => f s = t) true).mp (h _ (List.getElem_mem _) (by decide))).2
  have k : f "腹脹" = "心" := a ⟨"肾","膂膀胱",3,"腹脹","心"⟩ (by decide)
  have u : f "腹脹" = "小肠" := b ⟨"膀胱","肾",1,"腹脹","小肠"⟩ (by decide)
  exact (by decide : "心" ≠ "小肠") (k.symm.trans u)


/-- 另加哪一段必须真换脏，可以且只能决定复合部位的归类。 -/
theorem distinguish (π : String → String) (fix : fixed π) (a : ascribed π)
    (law : weak NJ53.overcomes π) :
    (π "膂膀胱" ≠ π "心" ↔ π "膂膀胱" = "肾") ∧
    (π "肾" ≠ π "膂膀胱" ↔ π "膂膀胱" = "心") ∧
    ¬ (π "肾" ≠ π "膂膀胱" ∧ π "膂膀胱" ≠ π "心") := by
  rcases (remaining π fix a).mp law with k|k <;> simp [fix.1,fix.2.2.2.2,k]

/-- 同日数的后继记录也不自动推回同一前站。 -/
theorem reverse_failure :
    ¬ ∃ f : String → Nat → String, ∀ x ∈ rows, f x.site x.gap = x.prior := by
  rintro ⟨f,h⟩
  have x : f "肾" 5 = "胃" := h ⟨"胃","胃",5,"少腹腰脊痛䯒痠","肾"⟩ (by decide)
  have y : f "肾" 5 = "膀胱" := h ⟨"膀胱","膀胱",5,"少腹脹腰脊痛䯒痠","肾"⟩ (by decide)
  exact (by decide : "胃" ≠ "膀胱") (x.symm.trans y)

theorem coarser_support : score Visit.words (fun _ => ()) = 8 := by decide

namespace Identification

/-- 撤去《灵枢》逐步目的地，只保留《素问》起病处、症状次序、固定归属和所胜或停留。 -/
def advance (x y : String) := x == y || NJ53.overcomes.contains (x,y)

def chain (f : String → String) (x : String) : List String → Bool
  | [] => true
  | s::ss => advance x (f s) && chain f (f s) ss

def fits (f : String → String) := signs.all fun p =>
  chain f (Grouped.secondary false p.1) p.2

def expected (b : Bool) : List (String × String) :=
  [("欬","肺"),("脇支痛","肝"),("閉塞不通，身痛體重","脾"),
   ("脇支滿痛","肝"),("身重體痛","脾"),("脹","脾"),("體重身痛","脾"),
   ("腰脊少腹痛脛痠","肾"),("少腹腰脊痛脛痠","肾"),
   ("背𦛗筋痛小便閉",if b then "心" else "肾"),("腹脹","心"),("兩脇支痛","心"),
   ("少腹腰脊痛䯒痠","肾"),("身體重","心"),("少腹脹腰脊痛䯒痠","肾"),("身體痛","心")]

def target (b : Bool) (s : String) := ((expected b).lookup s).getD ""

/-- 每个必要项附一个只改该项的替代值。 -/
def tests (b : Bool) : List (String × String) :=
  [("閉塞不通，身痛體重","肝"),("身重體痛","肝"),("體重身痛","肝"),("腰脊少腹痛脛痠","脾"),
   ("背𦛗筋痛小便閉",if b then "肾" else "心"),("身體痛","肺"),("少腹脹腰脊痛䯒痠","心"),
   ("身體重",if b then "肺" else "肾"),("兩脇支痛","肺"),("脹","肾")] ++
    (if b then [] else [("少腹腰脊痛脛痠","脾"),("腹脹","肾"),("少腹腰脊痛䯒痠","脾")])

def keys := signs.flatMap Prod.snd

def altered (b : Bool) (t : String × String) (s : String) :=
  if s = t.1 then t.2 else target b s

set_option maxHeartbeats 3000000 in
theorem table (b : Bool) :
    fits (target b) ∧
    (rows.all fun v => target b v.words == Grouped.secondary b v.site) ∧
    ((expected b).map Prod.fst).Nodup ∧ (expected b).length = 16 ∧
    (keys.all fun s => ((expected b).map Prod.fst).contains s) ∧
    ((expected b).all fun p => keys.contains p.1) ∧
    ((tests b).map Prod.fst).Nodup ∧ (tests b).length = (if b then 10 else 13) := by
  cases b <;> decide

set_option maxHeartbeats 8000000 in
theorem withdrawals (b : Bool) :
    (tests b).all (fun p => keys.contains p.1 && (target b p.1 != p.2) && fits (altered b p)) := by
  cases b <;> decide

theorem forced (f : String → String) (h : fits f)
    (hp : f "閉塞不通，身痛體重" = "脾") (lp : f "身重體痛" = "脾") :
    f "欬" = "肺" ∧ f "脇支痛" = "肝" ∧ f "脇支滿痛" = "肝" := by
  have heart := List.all_eq_true.mp h signs[0] (List.getElem_mem _)
  have lung := List.all_eq_true.mp h signs[1] (List.getElem_mem _)
  simp [signs,chain,Grouped.secondary,reading,hp,lp,advance,NJ53.overcomes] at heart lung
  grind

theorem additional (f : String → String) (h : fits f)
    (a : f "脹" = "脾") (b : f "背𦛗筋痛小便閉" = "心") (c : f "兩脇支痛" = "心") :
    f "少腹腰脊痛脛痠" = "肾" ∧ f "腹脹" = "心" ∧ f "少腹腰脊痛䯒痠" = "肾" := by
  have sp := List.all_eq_true.mp h signs[3] (List.getElem_mem _)
  have ki := List.all_eq_true.mp h signs[4] (List.getElem_mem _)
  have st := List.all_eq_true.mp h signs[5] (List.getElem_mem _)
  simp [signs,chain,Grouped.secondary,reading,a,b,c,advance,NJ53.overcomes] at sp ki st
  grind


def identifies (b : Bool) (selected : String → Prop) :=
  ∀ f : String → String, fits f →
    (∀ s, selected s → f s = target b s) → ∀ s ∈ keys, f s = target b s

theorem complete (b : Bool) (f : String → String) (h : fits f)
    (giv : ∀ t ∈ tests b, f t.1 = target b t.1) :
    ∀ s ∈ keys, f s = target b s := by
  have h₁ : f "閉塞不通，身痛體重" = "脾" := by
    have eq := giv ("閉塞不通，身痛體重","肝") (by cases b <;> decide)
    exact eq.trans (by cases b <;> decide)
  have h₂ : f "身重體痛" = "脾" := by
    have eq := giv ("身重體痛","肝") (by cases b <;> decide)
    exact eq.trans (by cases b <;> decide)
  obtain ⟨i,j,k⟩ := forced f h h₁ h₂
  have rest : ∀ s ∈ keys, s ∈ (tests b).map Prod.fst ∨ s = "欬" ∨ s = "脇支痛" ∨
      s = "脇支滿痛" ∨ b = true ∧ (s = "少腹腰脊痛脛痠" ∨ s = "腹脹" ∨ s = "少腹腰脊痛䯒痠") := by
    have ok : keys.all (fun s => (tests b).any (fun t => t.1 == s) ||
        s == "欬" || s == "脇支痛" || s == "脇支滿痛" ||
        b && (s == "少腹腰脊痛脛痠" || s == "腹脹" || s == "少腹腰脊痛䯒痠")) := by
      cases b <;> decide
    intro s a
    simpa [List.mem_map,List.any_eq_true,or_assoc] using List.all_eq_true.mp ok _ a
  intro s a
  rcases rest s a with mem|rfl|rfl|rfl|⟨rfl,d⟩
  · obtain ⟨t,u,rfl⟩ := List.mem_map.mp mem
    exact giv t u
  · exact i.trans (by cases b <;> decide)
  · exact j.trans (by cases b <;> decide)
  · exact k.trans (by cases b <;> decide)
  · have more := additional f h
      (giv ("脹","肾") (by decide))
      (giv ("背𦛗筋痛小便閉","肾") (by decide))
      (giv ("兩脇支痛","肺") (by decide))
    rcases d with rfl|rfl|rfl
    · exact more.1
    · exact more.2.1
    · exact more.2.2

/-- 对任意补证选择，精确给出充分且必要的字段，包含关系下各有唯一最小集。 -/
theorem minimum (b : Bool) (selected : String → Prop) :
    identifies b selected ↔ ∀ t ∈ tests b, selected t.1 := by
  constructor
  · intro det t a
    have v := List.all_eq_true.mp (withdrawals b) t a
    simp only [Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at v
    obtain ⟨⟨m,ne⟩,fit⟩ := v
    apply Classical.byContradiction
    intro absent
    have same : ∀ s, selected s → altered b t s = target b s := by
      intro s e
      exact if_neg (show s ≠ t.1 from fun u => absent (u ▸ e))
    exact ne ((det _ fit same _ m).symm.trans (if_pos rfl))
  · intro all f h k
    exact complete b f h fun t a => k _ (all t a)

end Identification

end MedicalHarness.Unified.CourseMatching

namespace MedicalHarness.Unified.CourseMatching.Parallel
open MedicalHarness.Studies

/-- 高士宗《黄帝素问直解》七段中“传之”所指。引《病传》的话未作本人采说。
    次序、所传部位和高注各自的日数可由外书摘引逐段回查。 -/
def commentary : List (String × List String) := [
  ("心",["肺","肝","脾"]), ("肺",["肝","脾","胃"]), ("肝",["脾","胃","肾"]),
  ("脾",["胃","肾","膀胱"]), ("肾",["膀胱","胃","肝"]), ("胃",["肾","膀胱","脾"]),
  ("膀胱",["肾","胃","脾"])]

/-- 三十五难的三组归属固定。“膂膀胱”另取归肾假设。只按起病处和步次配对。 -/
def alignments := X18.matched.flatMap fun p =>
  let f := reading false false true
  ((visits p).zip ((commentary.lookup p.1.origin).getD [])).map
    fun (r,s) => (f r.site, f s)

def contrasts := alignments.filter fun e => e.1 != e.2
abbrev identified (a b : String) := (a,b) ∈ contrasts

set_option maxHeartbeats 900000 in
theorem entries :
    commentary.map Prod.fst = signs.map Prod.fst ∧
    alignments.length = 21 ∧ contrasts.length = 5 ∧
    contrasts.count ("心","脾") = 4 ∧ contrasts.count ("心","肝") = 1 ∧
    contrasts.all (fun e => e == ("心","脾") || e == ("心","肝")) := by decide

/-- 要求每站同答恰好给出两条独立的同答限制。 -/
theorem same_iff {Y : Type} (q : String → Y) :
    (∀ a b, identified a b → q a = q b) ↔ q "心" = q "脾" ∧ q "心" = q "肝" := by
  constructor
  · intro h
    exact ⟨h _ _ (by decide), h _ _ (by decide)⟩
  · rintro ⟨a,b⟩ u v e
    have hit := List.all_eq_true.mp entries.2.2.2.2.2 (u,v) e
    simp only [Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact a
    · exact b

def step (_ : Unit) (s : String) := (NJ53.overcomes.lookup s).getD s

/-- 同一问题既要在两读上同答，还要在接续所胜后同答。由一个跨读法限制
    及其后继即可迫使五脏同答。反向只需五脏内同答。 -/
theorem retained {Y : Type} (q : String → Y) :
    (∃ k : String → List Unit → Y, (∀ a b, identified a b → k a = k b) ∧
      Core.stable step k ∧ Core.Determines (fun _ => True) k q) ↔
    ∀ s ∈ ["心","肺","肝","脾","肾"], q s = q "心" := by
  rw [Core.stable_iff]
  constructor
  · intro h
    have eq := h "心" "肝" (by decide)
    have a : q "心" = q "肝" := eq []
    have b : q "肺" = q "脾" := eq [()]
    have c : q "肝" = q "肾" := eq [(),()]
    have d : q "脾" = q "心" := eq [(),(),()]
    simp [a.symm,b,c.symm,d]
  · intro h a b e w
    let five := ["心","肺","肝","脾","肾"]
    have closed : ∀ s ∈ five, step () s ∈ five := by decide
    have travel (s : String) (m : s ∈ five) : Core.forward step w s ∈ five := by
      induction w with
      | nil => exact m
      | cons i w ih => exact closed _ ih
    have hit := List.all_eq_true.mp entries.2.2.2.2.2 (a,b) e
    simp only [Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact (h _ (travel _ (by decide))).trans (h _ (travel _ (by decide))).symm

/-- 高注膀胱起病末两步给出局部障碍。允许同类停留并允许另选胃的归属，
    只要肾和脾仍指本脏，就不能把每次换脏都解释成传所胜。 -/
theorem bladder (s : String) :
    ¬(("肾" = s ∨ ("肾",s) ∈ NJ53.overcomes) ∧
      (s = "脾" ∨ (s,"脾") ∈ NJ53.overcomes)) := by
  simp [NJ53.overcomes]
  grind

end MedicalHarness.Unified.CourseMatching.Parallel

/-! 比较两种读病传的方法。按原路取余程，或只看当前脏类，合并所有见过的去向。
    以下的菜单、边与双模拟沿用 Trajectories。 -/
namespace MedicalHarness.Unified.CourseMatching.Branches
open MedicalHarness.Studies MedicalHarness.Unified.Trajectories

section General
variable {X A O C Y : Type}

/-- 固定编码后，一个出发代表在给定标签下的后继像。 -/
def after (M : System X A O) (k : X → C) (x : X) (a : A) (c : C) :=
  ∃ y, M.step x a y ∧ k y = c

/-- 不能用同码其他位置的选择代替本位置确有的选择。 -/
theorem same_code_iff (M : System X A O) (k : X → C) :
    Bisim M M (fun x y => k x = k y) ↔ ∀ x y, k x = k y →
      M.read x = M.read y ∧ M.menu x = M.menu y ∧ after M k x = after M k y := by
  constructor
  · intro b x y h
    refine ⟨congrArg Prod.fst (b.same h),congrArg (·.2.1) (b.same h),?_⟩
    funext a t
    apply propext
    constructor
    · rintro ⟨u,edge,rfl⟩
      obtain ⟨v,q,e⟩ := b.forth h edge
      exact ⟨v,q,e.symm⟩
    · rintro ⟨v,edge,rfl⟩
      obtain ⟨u,q,e⟩ := b.back h edge
      exact ⟨u,q,e⟩
  · intro h
    apply Bisim.ofMatches
    · exact fun x y e => ⟨(h x y e).1,(h x y e).2.1⟩
    · intro x y e a u p
      have pick : after M k y a (k u) := (h x y e).2.2 ▸
        (show after M k x a (k u) from ⟨u,p,rfl⟩)
      obtain ⟨v,q,l⟩ := pick
      exact ⟨v,q,l.symm⟩
    · intro y x e a v p
      have pick : after M k x a (k v) := (h x y e).2.2.symm ▸
        (show after M k y a (k v) from ⟨v,p,rfl⟩)
      exact pick

/-- 任意同答要求有共同编码，恰当每一对都在最大双模拟内。
    不要求指定的同答对本身构成等价关系，也不假定传变为函数。 -/
theorem common_iff (M : System X A O) (R : X → X → Prop) :
    (∃ C : Type, ∃ k : X → C, (∀ x y, R x y → k x = k y) ∧
      Bisim M M (fun x y => k x = k y)) ↔
      ∀ x y, R x y → (branching M).r x y := by
  constructor
  · rintro ⟨_,k,e,b⟩ x y h
    exact code_criterion M k b x y (e x y h)
  · intro h
    refine ⟨Quotient (branching M),Quotient.mk (branching M),
      fun x y p => Quotient.sound (h x y p),?_⟩
    have eq : (fun x y => Quotient.mk (branching M) x = Quotient.mk (branching M) y) =
        (branching M).r := by
      funext x y
      exact propext ⟨Quotient.exact,Quotient.sound⟩
    rw [eq]
    exact greatest M

/-- 所有标签都可询问。没有相应的边时返回不可实现。 -/
def process (read : X → O) (edge : X → A → X → Prop) : System X A O where
  read := read
  menu _ _ := True
  step := edge
  legal := fun _ _ _ _ => trivial

def pooled (edge : X → A → X → Prop) (p : X → Y) (y : Y) (a : A) (z : Y) :=
  ∃ x u, p x = y ∧ edge x a u ∧ p u = z

/-- 沿所有同部位的边任意接续，恰在同部位的原记录逐步可互换时才忠实。 -/
theorem pool_iff (edge : X → A → X → Prop) (p : X → Y) (q : Y → O) :
    Bisim (process (q ∘ p) edge) (process q (pooled edge p)) (fun x y => p x = y) ↔
    Bisim (process (q ∘ p) edge) (process (q ∘ p) edge) (fun x y => p x = p y) := by
  rw [projection_iff _ _ p (fun _ => rfl) (fun _ => rfl)]
  constructor
  · intro h
    rw [same_code_iff]
    intro x y e
    refine ⟨congrArg q e,rfl,?_⟩
    funext a z
    apply propext
    exact (h x a z).symm.trans ((congrArg (fun w => pooled edge p w a z) e).to_iff.trans (h y a z))
  · intro b x a z
    constructor
    · rintro ⟨u,v,e,h,rfl⟩
      obtain ⟨w,pw,eq⟩ := b.forth e h
      exact ⟨w,pw,eq.symm⟩
    · rintro ⟨y,h,rfl⟩
      exact ⟨x,y,rfl,h,rfl⟩
end General

section Path
variable {X O C : Type}
abbrev Path (X : Type) := X × List (Nat × X)

def next (D : Path X → Prop) (x : Path X) (a : Nat) (y : Path X) :=
  D x ∧ x.2 = (a,y.1) :: y.2

def closed (D : Path X → Prop) := ∀ x a y, next D x a y → D y

def pathSystem (D : Path X → Prop) (q : X → O) :=
  process (fun x : Path X => (x.2.length,q x.1)) (next D)

/-- 从当前位置往后读保留的每一项。原始读法、起点和此前的病史都不再作为读数。 -/
def remaining (q : X → O) (x : Path X) : Path O :=
  (q x.1,x.2.map fun e => (e.1,q e.2))

/-- 余程相同给出逐步匹配。D 限定只从表内位置走出。 -/
theorem remaining_keeps {D : Path X → Prop} (hc : closed D) (q : X → O) :
    Bisim (pathSystem D q) (pathSystem D q)
      (fun x y => (D x,remaining q x) = (D y,remaining q y)) := by
  have move : Matches (pathSystem D q) (pathSystem D q)
      (fun x y => (D x,remaining q x) = (D y,remaining q y)) := by
    rintro ⟨x,l⟩ ⟨y,m⟩ e d ⟨u,r⟩ ⟨s,t⟩
    change l = (d,u) :: r at t
    subst l
    cases m with
    | nil => simp [remaining] at e
    | cons v m =>
      obtain ⟨f,v⟩ := v
      have live : D (y,(f,v)::m) := (Prod.mk.inj e).1 ▸ s
      have g := (Prod.mk.inj e).2
      simp only [remaining,List.map_cons,Prod.mk.injEq,List.cons.injEq] at g
      obtain ⟨_,⟨rfl,b⟩,c⟩ := g
      refine ⟨(v,m),⟨live,rfl⟩,Prod.ext ?_ (Prod.ext b c)⟩
      exact propext ⟨fun _ => hc _ _ _ ⟨live,rfl⟩,fun _ => hc _ _ _ ⟨s,rfl⟩⟩
  apply Bisim.ofMatches _ move
  · intro y x h a v b
    obtain ⟨u,t,e⟩ := move h.symm b
    exact ⟨u,t,e.symm⟩
  · intro x y h
    have p := (Prod.mk.inj h).2
    have m := congrArg (fun t => t.2.length) p
    simp only [remaining,List.length_map] at m
    exact ⟨Prod.ext m (congrArg Prod.fst p),rfl⟩

theorem path_iff {D : Path X → Prop} (hc : closed D) (q : X → O)
    {x y} (sx : D x) (sy : D y) :
    (branching (pathSystem D q)).r x y ↔ remaining q x = remaining q y := by
  constructor
  · intro h
    rcases x with ⟨x,l⟩
    induction l generalizing x y with
    | nil =>
      have obs := congrArg Prod.fst ((greatest _).same h)
      change (0,q x) = (y.2.length,q y.1) at obs
      have t := List.eq_nil_of_length_eq_zero (Prod.mk.inj obs).1.symm
      simp [remaining,t,(Prod.mk.inj obs).2]
    | cons e l ih =>
      obtain ⟨d,u⟩ := e
      have obs := congrArg (fun p => p.1.2) ((greatest _).same h)
      obtain ⟨⟨v,r⟩,t,k⟩ := (greatest _).forth h
        (show next D (x,(d,u)::l) d (u,l) from ⟨sx,rfl⟩)
      have b : remaining q (u,l) = remaining q (v,r) := by
        apply ih
        · exact hc _ _ _ t
        · exact hc _ d _ ⟨sx,rfl⟩
        · exact k
      simp only [remaining,Prod.mk.injEq] at b
      change q x = q y.1 at obs
      simp [remaining,t.2,obs,b.1,b.2]
  · intro h
    exact ⟨_,remaining_keeps hc q,Prod.ext (propext ⟨fun _ => sy,fun _ => sx⟩) h⟩
end Path

open MedicalHarness.Unified.Mechanism (Site organ advance)

section Data
/-- 支持表只涉及既有五脏。下文逐行核查编码再解码后仍为原名。 -/
def index (s : String) : Site :=
  if s = "心" then 1 else if s = "脾" then 2 else if s = "肺" then 3
  else if s = "肾" then 4 else 0

def group (s : Site) : Nat := if s = 3 then 1 else if s = 4 then 2 else 0

/-- 《灵枢》用 visits 中的间隔和目的地。高氏用所解《素问》的三段间隔及注文目的地。 -/
def paired := X18.matched.map fun p =>
  let f := reading false false true
  let origin := f p.1.origin
  let l : Path String := (origin,(visits p).map fun r => (r.gap,f r.site))
  let g : Path String := (origin,p.1.intervals.zip
    (((Parallel.commentary.lookup p.1.origin).getD []).map f))
  (l,g)

def tails {X : Type} (x : X) : List (Nat × X) → List (Path X)
  | [] => [(x,[])]
  | e :: t => (x,e::t) :: tails e.2 t

def rawPairs := paired.flatMap fun (x,y) => (tails x.1 x.2).zip (tails y.1 y.2)
def positions := rawPairs.map fun (x,y) => (remaining index x,remaining index y)
def archive := positions.flatMap fun (x,y) => [x,y]
def included (x : Path Site) := x ∈ archive

def nextPresent (x : Path Site) : Bool :=
  match x.2 with
  | [] => true
  | e :: l => archive.contains (e.2,l)

set_option maxHeartbeats 2500000 in
theorem faithful :
    paired.length = 7 ∧
    paired.all (fun (x,y) => x.2.length == 3 && x.2.map Prod.fst == y.2.map Prod.fst) ∧
    rawPairs.all (fun (x,y) => organ (index x.1) == x.1 && organ (index y.1) == y.1) ∧
    positions.length = 28 ∧ archive.length = 56 ∧ archive.all nextPresent ∧
    positions.all (fun (x,y) => remaining group x == remaining group y) := by decide

theorem archive_closed : closed included := by
  rintro x a ⟨v,t⟩ ⟨hx,h⟩
  have c := List.all_eq_true.mp faithful.2.2.2.2.2.1 x hx
  unfold nextPresent at c
  rw [h] at c
  exact List.contains_iff_mem.mp c

def exactCourse := pathSystem included group

theorem paired_compatible :
    ∀ x y, (x,y) ∈ positions → (branching exactCourse).r x y := by
  intro x y h
  have sx : included x := List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩
  have sy : included y := List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩
  apply (path_iff archive_closed group sx sy).mpr
  exact eq_of_beq (List.all_eq_true.mp faithful.2.2.2.2.2.2 (x,y) h)

def signatures := (archive.map (remaining group)).eraseDups

set_option maxHeartbeats 3500000 in
theorem census :
    signatures.length = 22 ∧ signatures.Nodup ∧
    (archive.map (remaining group)).all (fun s => signatures.contains s) ∧
    signatures.all (fun s => (archive.map (remaining group)).contains s) ∧
    [3,2,1,0].map (fun d => (signatures.filter fun s => s.2.length == d).length) =
      [7,7,6,2] := by decide

/-- 22 项可达且足用。只计算实际书面位置使用的码值，表外不计。 -/
theorem realizes :
    ∃ C : Type, ∃ k : Path Site → C, ∃ names : List C,
      names.length = 22 ∧ (∀ x, included x → k x ∈ names) ∧
      (∀ x y, (x,y) ∈ positions → k x = k y) ∧
      Bisim exactCourse exactCourse (fun x y => k x = k y) := by
  refine ⟨Prop × Path Nat, fun x => (included x, remaining group x),
    signatures.map (True,·),by rw [List.length_map,census.1],?_,?_,remaining_keeps archive_closed group⟩
  · intro x hx
    have p := List.all_eq_true.mp census.2.2.1 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact List.mem_map.mpr ⟨_,List.contains_iff_mem.mp p,Prod.ext (propext (iff_true_intro hx).symm) rfl⟩
  · intro x y h
    have sx : included x := List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩
    have sy : included y := List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩
    exact Prod.ext (propext ⟨fun _ => sy,fun _ => sx⟩)
      ((path_iff archive_closed group sx sy).mp (paired_compatible _ _ h))

/-- 任何同码双模拟都要给不同余程不同码，允许任意类型和重复列名。 -/
theorem minimum {C : Type} (k : Path Site → C) (names : List C)
    (onTable : ∀ x, included x → k x ∈ names)
    (stable : Bisim exactCourse exactCourse (fun x y => k x = k y)) : 22 ≤ names.length := by
  rw [←census.1]
  refine Irredundance.count census.2.1
    (fun s c => ∃ x, included x ∧ remaining group x = s ∧ k x = c) ?_ ?_
  · intro s hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp
      (List.contains_iff_mem.mp (List.all_eq_true.mp census.2.2.2.1 s hs))
    exact ⟨k x,onTable x hx,x,hx,rfl,rfl⟩
  · rintro _ _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,e⟩
    exact (path_iff archive_closed group hx hy).mp (code_criterion _ k stable _ _ e.symm)
end Data

section Pool

/-- 未带间隔的步骤。每个位置仍只能沿本来的余程走。 -/
def untimed (x : Path Site) (_ : Unit) (y : Path Site) := ∃ d, next included x d y

def stomach : Path Site := (4,[(3,4),(5,1)])
def bladder : Path Site := (4,[(1,1),(1,1)])

/-- 《病传》胃起与膀胱起都在第五日到肾，都是第一站。即使隐去日数，
    胃组下至膂膀胱仍归肾，膀胱组下至小肠却归心。 -/
theorem two_kidney_positions :
    included stomach ∧ included bladder ∧ stomach.1 = bladder.1 ∧
    ¬(branching (process (group ∘ Prod.fst) untimed)).r stomach bladder := by
  have a : included stomach := by unfold included; decide
  have b : included bladder := by unfold included; decide
  refine ⟨a,b,rfl,?_⟩
  intro h
  obtain ⟨⟨v,t⟩,⟨d,_,ed⟩,e⟩ := (greatest _).forth (a:=()) h
    (show untimed stomach () (4,[(5,1)]) from ⟨3,a,rfl⟩)
  have same := congrArg Prod.fst ((greatest _).same e)
  change [(1,1),(1,1)] = (d,v) :: t at ed
  change group 4 = group v at same
  rw [←(Prod.mk.inj (List.cons.inj ed).1).2] at same
  exact (by decide : group 4 ≠ group 1) same

/-- 即便不问间隔，也没有仅看当前脏类的代码能在原路径上保住上述分组。 -/
theorem no_current_code {C : Type} (k : Site → C) :
    ¬Bisim (process (group ∘ Prod.fst) untimed) (process (group ∘ Prod.fst) untimed)
      (fun x y => k x.1 = k y.1) := by
  intro b
  exact two_kidney_positions.2.2.2 ⟨_,b,congrArg k two_kidney_positions.2.2.1⟩

theorem pool_not_exact :
    ¬Bisim (process (group ∘ Prod.fst) untimed) (process group (pooled untimed Prod.fst))
      (fun x s => x.1 = s) := fun b =>
  no_current_code id ((pool_iff untimed Prod.fst group).mp b)

/-- 五位沿用生序肝、心、脾、肺、肾。保留五脏自身和已核归属。 -/
def ten : List (Site × Site) :=
  [(0,2),(1,1),(1,3),(2,0),(2,2),(2,4),(3,0),(4,1),(4,2),(4,4)]

def contribution (t : Path Site) : Option (Site × Site) :=
  t.2.head?.map fun e => (t.1,e.2)
def merged := archive.filterMap contribution

set_option maxHeartbeats 1500000 in
theorem inventory :
    ten.Nodup ∧ ten.length = 10 ∧ merged.length = 42 ∧
    merged.all (fun p => ten.contains p) ∧ ten.all (fun p => merged.contains p) := by decide

/-- 十对恰为从实际位置向当前脏类投影后，容许任意代表接续所得的边。 -/
theorem pooled_ten (s t : Site) :
    pooled untimed Prod.fst s () t ↔ (s,t) ∈ ten := by
  have cover : (s,t) ∈ merged ↔ (s,t) ∈ ten :=
    ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp inventory.2.2.2.1 _ h),
     fun h => List.contains_iff_mem.mp (List.all_eq_true.mp inventory.2.2.2.2 _ h)⟩
  rw [←cover,merged,List.mem_filterMap]
  constructor
  · rintro ⟨x,y,rfl,⟨d,h,e⟩,rfl⟩
    exact ⟨x,h,by simp [contribution,e]⟩
  · rintro ⟨⟨x,l⟩,h,e⟩
    cases l with
    | nil => simp [contribution] at e
    | cons item l =>
      obtain ⟨d,v⟩ := item
      simp only [contribution,List.head?_cons,Option.map_some,Option.some.injEq,
        Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨_,(v,l),rfl,⟨d,h,rfl⟩,rfl⟩
end Pool

section Relations
variable {C : Type} {R : Site → Site → Prop} {k : Site → C}

abbrev lower (x y : Site) := (x,y) ∈ ten
abbrev upper (x y : Site) := y = x ∨ y = advance 2 x ∨ y = advance 3 x

structure Between (R : Site → Site → Prop) : Prop where
  lo : ∀ x y, lower x y → R x y
  hi : ∀ x y, R x y → upper x y

def agrees (k : Site → C) :=
  ∀ x y, Parallel.identified x y → k (index x) = k (index y)

theorem agrees_iff (k : Site → C) :
    agrees k ↔ k 1 = k 2 ∧ k 1 = k 0 :=
  Parallel.same_iff (k ∘ index)

def walk (R : Site → Site → Prop) (k : Site → C) :=
  process k (fun x (_ : Unit) y => R x y)

def keeps (R : Site → Site → Prop) (k : Site → C) :=
  agrees k ∧ Bisim (walk R k) (walk R k) (fun x y => k x = k y)

theorem limits : Between lower ∧ Between upper ∧
    ((Mechanism.ring.flatMap fun x => Mechanism.ring.map (x,·)).filter
      (fun t => decide (upper t.1 t.2))).length = 15 := by
  have h : ∀ x y, lower x y → upper x y := by decide
  exact ⟨⟨fun _ _ => id,h⟩,⟨h,fun _ _ => id⟩,by decide⟩

private theorem collapse (a : k 1 = k 2) (b : k 1 = k 0)
    (c : k 3 = k 4) (h : k 3 = k 1) : ∀ i, k i = k 1 := by
  have p : ∀ i : Site, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  intro i
  rcases p i with rfl|rfl|rfl|rfl|rfl <;> simp [b.symm,a.symm,c.symm,h]

private theorem reaches (r : Between R) (needed : R 0 3 ∧ R 3 3)
    (a : k 1 = k 2) (b : k 1 = k 0) (c : k 3 = k 4) :
    ∀ x u, ∃ v, R x v ∧ k u = k v := by
  have choose : ∀ x : Site, ∃ y z : Site, lower x y ∧ (y=0 ∨ y=1 ∨ y=2) ∧
      (lower x z ∨ (x=0 ∧ z=3) ∨ (x=3 ∧ z=3)) ∧ (z=3 ∨ z=4) := by decide
  have part : ∀ i : Site, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  intro x u
  obtain ⟨y,z,ey,cy,ez,cz⟩ := choose x
  have rz : R x z := by
    rcases ez with t|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact r.lo _ _ t
    · exact needed.1
    · exact needed.2
  have ky : k y = k 1 := by rcases cy with rfl|rfl|rfl <;> simp [a.symm,b.symm]
  have kz : k z = k 3 := by rcases cz with rfl|rfl <;> simp [c.symm]
  rcases part u with rfl|rfl|rfl|rfl|rfl
  · exact ⟨y,r.lo _ _ ey,b.symm.trans ky.symm⟩
  · exact ⟨y,r.lo _ _ ey,ky.symm⟩
  · exact ⟨y,r.lo _ _ ey,a.symm.trans ky.symm⟩
  · exact ⟨z,rz,kz.symm⟩
  · exact ⟨z,rz,c.symm.trans kz.symm⟩

/-- 不强制补齐全部相邻边。任意中间关系上，若要区分心与肺，
    恰须肝至肺和肺至肺俱在，还须将肺与肾归在同组。 -/
theorem between_iff (r : Between R) (k : Site → C) :
    keeps R k ↔ agrees k ∧ k 3 = k 4 ∧ (k 3 = k 1 ∨ (R 0 3 ∧ R 3 3)) := by
  have n0 : ∀ u, upper 0 u → u=0 ∨ u=2 ∨ u=3 := by decide
  have n2 : ∀ u, upper 2 u → u=0 ∨ u=2 ∨ u=4 := by decide
  have n3 : ∀ u, upper 3 u → u=0 ∨ u=1 ∨ u=3 := by decide
  constructor
  · rintro ⟨same,t⟩
    obtain ⟨a,b⟩ := (agrees_iff k).mp same
    have pick {x y u} (h : k x = k y) (e : lower x u) : ∃ v, R y v ∧ k u = k v :=
      t.forth (a:=()) h (r.lo _ _ e)
    obtain ⟨u,eu,ku⟩ := pick a (show lower 1 3 by decide)
    obtain ⟨v,ev,kv⟩ := pick (a.symm.trans b) (show lower 2 4 by decide)
    have c : k 3 = k 4 := by
      have ou := n2 _ (r.hi _ _ eu)
      have ov := n0 _ (r.hi _ _ ev)
      grind
    refine ⟨same,c,?_⟩
    by_cases eq : k 3 = k 1
    · exact Or.inl eq
    obtain ⟨i,ei,ki⟩ := pick b (show lower 1 3 by decide)
    obtain ⟨j,ej,kj⟩ := pick c.symm (show lower 4 4 by decide)
    have oi := n0 _ (r.hi _ _ ei)
    have oj := n3 _ (r.hi _ _ ej)
    exact Or.inr ⟨by grind,by grind⟩
  · rintro ⟨same,c,h⟩
    obtain ⟨a,b⟩ := (agrees_iff k).mp same
    have any : ∀ x y, R x y → ∀ z, ∃ v, R z v ∧ k y = k v := by
      intro x y _ z
      rcases h with h|h
      · have constant := collapse a b c h
        have e : ∀ i, lower i (advance 2 i) := by decide
        exact ⟨_,r.lo z _ (e z),(constant y).trans (constant _).symm⟩
      · exact reaches r h a b c z y
    refine ⟨same,Bisim.ofMatches (fun _ _ e => ⟨e,rfl⟩) ?_ ?_⟩
    · exact fun x z _ _ y e => any x y e z
    · intro z x _ d y e
      obtain ⟨v,s,f⟩ := any z y e x
      exact ⟨v,s,f.symm⟩

/-- 在这两个边界之间，另加只由当前脏类求出的内部编码也不能保存更多问题。
    一般的双模拟不保证任意粗化后仍是双模拟，这一步用到了中间关系的分类。 -/
theorem internal_iff (r : Between R) (q : Site → C) :
    (∃ K : Type, ∃ k : Site → K, agrees k ∧
      Bisim (walk R q) (walk R q) (fun x y => k x = k y)) ↔ keeps R q := by
  constructor
  · rintro ⟨K,k,s,b⟩
    have withCode : keeps R k :=
      ⟨s,Bisim.ofMatches (fun _ _ e => ⟨e,rfl⟩) b.forth b.back⟩
    have read {x y} (e : k x = k y) : q x = q y := congrArg Prod.fst (b.same e)
    obtain ⟨_,c,d⟩ := (between_iff r k).mp withCode
    exact (between_iff r q).mpr ⟨fun x y h => read (s x y h),read c,d.imp_left read⟩
  · exact fun h => ⟨C,q,h⟩

/-- 直接用实际余程任接，能留下的病位问题恰为常值。 -/
theorem ten_iff (k : Site → C) :
    keeps (fun x y => pooled untimed Prod.fst x () y) k ↔ ∀ x, k x = k 1 := by
  have eq : (fun x y => pooled untimed Prod.fst x () y) = lower :=
    funext fun x => funext fun y => propext (pooled_ten x y)
  rw [eq,between_iff limits.1,agrees_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,h⟩
    exact collapse a b c (h.resolve_right fun t => (by decide : ¬ lower 0 3) t.1)
  · exact fun h => ⟨⟨(h 2).symm,(h 0).symm⟩,(h 3).trans (h 4).symm,Or.inl (h 3)⟩

/-- 十五对的上界下可把肺肾另列，不能保留原来的三个组。 -/
theorem fifteen_iff (k : Site → C) :
    keeps upper k ↔ k 1 = k 2 ∧ k 1 = k 0 ∧ k 3 = k 4 := by
  rw [between_iff limits.2.1,agrees_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2,.inr (by decide)⟩⟩

theorem two_groups_iff (r : Between R) :
    (∃ K : Type, ∃ k : Site → K, keeps R k ∧ ¬∀ x, k x = k 1) ↔ R 0 3 ∧ R 3 3 := by
  constructor
  · rintro ⟨_,k,h,d⟩
    obtain ⟨s,c,e⟩ := (between_iff r k).mp h
    obtain ⟨a,b⟩ := (agrees_iff k).mp s
    exact e.resolve_left fun g => d (collapse a b c g)
  · intro h
    let k := fun x : Site => x == 3 || x == 4
    refine ⟨Bool,k,(between_iff r k).mpr ⟨(agrees_iff k).mpr ?_,?_,.inr h⟩,?_⟩
    · unfold k; decide
    · unfold k; decide
    · unfold k; decide

/-- 三个标签分别指同类、所胜、所不胜。下文不把两种换脏方向混作一个标签。 -/
def destination (d : Fin 3) (x : Site) :=
  if d = 0 then x else if d = 1 then advance 2 x else advance 3 x

def tagged (R : Site → Site → Prop) (k : Site → C) :=
  process k (fun x d y => R x y ∧ y = destination d x)

theorem tagged_iff (r : Between R) (k : Site → C) :
    (agrees k ∧ Bisim (tagged R k) (tagged R k) (fun x y => k x = k y)) ↔
      (∀ x y, R x y ↔ upper x y) ∧ (∀ x, k x = k 1) := by
  have right : ∀ x d, upper x (destination d x) := by decide
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨a,b⟩ := (agrees_iff k).mp s
    have advanceEq {x y} (e : k x = k y) : k (advance 2 x) = k (advance 2 y) := by
      have f : ∀ i, lower i (destination 1 i) := by decide
      obtain ⟨_,⟨_,rfl⟩,v⟩ := h.forth (a:=1) (x':=destination 1 x) e ⟨r.lo _ _ (f x),rfl⟩
      exact v
    have h32 : k 3 = k 2 := advanceEq b
    have h04 : k 0 = k 4 := advanceEq h32
    have h31 := h32.trans a.symm
    have all := collapse a b ((h31.trans b).trans h04) h31
    refine ⟨fun x y => ⟨r.hi x y,?_⟩,all⟩
    intro p
    have labelled : ∀ i j, upper i j → ∃ d, j = destination d i := by decide
    have present : ∀ d, ∃ i, lower i (destination d i) := by decide
    obtain ⟨d,rfl⟩ := labelled x y p
    obtain ⟨i,t⟩ := present d
    obtain ⟨_,⟨g,rfl⟩,_⟩ := h.forth (a:=d) (x':=destination d i) ((all i).trans (all x).symm)
      ⟨r.lo _ _ t,rfl⟩
    exact g
  · rintro ⟨full,all⟩
    have eq (i j) := (all i).trans (all j).symm
    refine ⟨fun _ _ _ => eq _ _,Bisim.ofMatches (fun _ _ h => ⟨h,rfl⟩) ?_ ?_⟩
    · exact fun _ y _ d _ _ => ⟨_,⟨(full _ _).mpr (right y d),rfl⟩,eq _ _⟩
    · exact fun _ x _ d _ _ => ⟨_,⟨(full _ _).mpr (right x d),rfl⟩,eq _ _⟩

end Relations
section Joint
variable {X O A C : Type}

/-- 固定这 28 个必须相配的位置对。p 指定保留完整位置还是只读当前脏类。
    允许任意类型的编码，但同码必须保住系统给出的观察和全部后继选择。 -/
def possible (p : Path Site → X) (M : System X A O) :=
  ∃ K : Type, ∃ k : X → K, (∀ x y, (x,y) ∈ positions → k (p x) = k (p y)) ∧
    Bisim M M (fun x y => k x = k y)

theorem possible_iff (p : Path Site → X) (M : System X A O) :
    possible p M ↔ ∀ x y, (x,y) ∈ positions → (branching M).r (p x) (p y) := by
  let R : X → X → Prop := fun u v => ∃ x y, (x,y) ∈ positions ∧ p x = u ∧ p y = v
  have both := common_iff M R
  constructor
  · rintro ⟨K,k,s,t⟩ x y h
    exact both.mp ⟨K,k,by rintro _ _ ⟨z,w,e,rfl,rfl⟩; exact s z w e,t⟩
      _ _ ⟨x,y,h,rfl,rfl⟩
  · intro f
    obtain ⟨K,k,s,t⟩ := both.mpr (by rintro _ _ ⟨x,y,h,rfl,rfl⟩; exact f x y h)
    exact ⟨K,k,fun _ _ h => s _ _ ⟨_,_,h,rfl,rfl⟩,t⟩

/-- 包括起点的 28 对位置和 Parallel 的 21 次转变给出相同的同答约束。 -/
theorem current_iff (k : Site → C) :
    (∀ x y, (x,y) ∈ positions → k x.1 = k y.1) ↔ agrees k := by
  let t := positions.map fun e => (e.1.1,e.2.1)
  have tested : (1,2) ∈ t ∧ (1,0) ∈ t ∧
      t.all (fun e => e.1 == e.2 || e == (1,2) || e == (1,0)) := by unfold t; decide
  rw [agrees_iff]
  constructor
  · intro h
    have on {x y} (hit : (x,y) ∈ t) : k x = k y := by
      obtain ⟨⟨u,v⟩,g,e⟩ := List.mem_map.mp hit
      cases e
      exact h _ _ g
    exact ⟨on tested.1,on tested.2.1⟩
  · rintro ⟨a,b⟩ x y h
    have u := List.all_eq_true.mp tested.2.2 (x.1,y.1) (List.mem_map.mpr ⟨(x,y),h,rfl⟩)
    simp only [Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq] at u
    grind

theorem original_iff (q : Site → C) :
    possible id (pathSystem included q) ↔ agrees q := by
  rw [possible_iff]
  constructor
  · intro h
    apply (current_iff _).mp
    exact fun x y a => congrArg (fun v => v.1.2) ((greatest _).same (h x y a))
  · intro h
    obtain ⟨a,b⟩ := (agrees_iff q).mp h
    have partition : ∀ i j, group i = group j →
        i = j ∨ ((i=0 ∨ i=1 ∨ i=2) ∧ (j=0 ∨ j=1 ∨ j=2)) := by decide
    have pass {x y} (e : group x = group y) : q x = q y := by
      have := partition _ _ e
      grind
    have matchAll : Bisim (pathSystem included q) (pathSystem included q) (branching exactCourse).r := by
      refine Bisim.ofMatches ?_ (greatest exactCourse).forth (greatest exactCourse).back
      intro x y p
      have obs := congrArg Prod.fst ((greatest exactCourse).same p)
      change (x.2.length,group x.1) = (y.2.length,group y.1) at obs
      obtain ⟨len,same⟩ := Prod.mk.inj obs
      exact ⟨Prod.ext len (pass same),rfl⟩
    exact fun x y e => ⟨_,matchAll,paired_compatible x y e⟩

theorem joined_iff {R : Site → Site → Prop} (r : Between R) (q : Site → C) :
    possible Prod.fst (walk R q) ↔ agrees q ∧ q 3 = q 4 ∧ (q 3 = q 1 ∨ (R 0 3 ∧ R 3 3)) := by
  rw [←between_iff r,←internal_iff r]
  simp only [possible,current_iff]

theorem labelled_iff {R : Site → Site → Prop} (r : Between R) (q : Site → C) :
    possible Prod.fst (tagged R q) ↔
      (∀ x y, R x y ↔ upper x y) ∧ (∀ x, q x = q 1) := by
  constructor
  · rintro ⟨K,k,s,h⟩
    obtain ⟨f,v⟩ := (tagged_iff r k).mp ⟨(current_iff k).mp s,
      Bisim.ofMatches (fun _ _ e => ⟨e,rfl⟩) h.forth h.back⟩
    exact ⟨f,fun x => congrArg Prod.fst (h.same (v x))⟩
  · intro f
    obtain ⟨s,h⟩ := (tagged_iff r q).mpr f
    exact ⟨C,q,(current_iff q).mpr s,h⟩

/-- 完全相同的配对与同码双模拟要求。四种结论只随状态、许可边和标签改变。 -/
theorem comparison (q : Site → C) :
    (possible id (pathSystem included q) ↔ q 1 = q 2 ∧ q 1 = q 0) ∧
    (possible Prod.fst (walk (fun x y => pooled untimed Prod.fst x () y) q) ↔
      ∀ x, q x = q 1) ∧
    (possible Prod.fst (walk upper q) ↔ q 1 = q 2 ∧ q 1 = q 0 ∧ q 3 = q 4) ∧
    (possible Prod.fst (tagged upper q) ↔ ∀ x, q x = q 1) ∧
    ¬possible Prod.fst (tagged lower q) := by
  have eq : (fun x y => pooled untimed Prod.fst x () y) = lower :=
    funext fun x => funext fun y => propext (pooled_ten x y)
  have low := ten_iff q
  rw [eq] at low
  rw [eq,original_iff,agrees_iff,joined_iff limits.1,←between_iff limits.1,low,
      joined_iff limits.2.1,←between_iff limits.2.1,fifteen_iff,
      labelled_iff limits.2.1,labelled_iff limits.1]
  have miss : ¬∀ x y, lower x y ↔ upper x y :=
    fun h => (by decide : ¬ lower 0 3) ((h 0 3).mpr (by decide))
  simp [miss]

end Joint
end MedicalHarness.Unified.CourseMatching.Branches

namespace MedicalHarness.Unified.CourseMatching.Branches
open MedicalHarness.Unified.Trajectories
open MedicalHarness.Unified.Mechanism (Site)

/-- 直接把 22 种余程作为状态，不提供额外的表外状态。 -/
abbrev State := {s : Path Nat // s ∈ signatures}

def compressed : System State Nat (Nat × Nat) :=
  process (fun s : State => (s.val.2.length,s.val.1))
    (fun s d t => s.val.2 = (d,t.val.1) :: t.val.2)

def represents (x : Path Site) (s : State) := included x ∧ remaining group x = s.val

private theorem named {x} (h : included x) : remaining group x ∈ signatures :=
  List.contains_iff_mem.mp (List.all_eq_true.mp census.2.2.1 _
    (List.mem_map.mpr ⟨x,h,rfl⟩))

theorem compressed_exact : Bisim exactCourse compressed represents := by
  apply Bisim.ofMatches
  · rintro x ⟨s,_⟩ ⟨_,h⟩
    change remaining group x = s at h
    change (x.2.length,group x.1) = (s.2.length,s.1) ∧ _
    refine ⟨?_,rfl⟩
    rw [←h]
    simp [remaining]
  · intro x s h d y e
    have sy := archive_closed x d y e
    refine ⟨⟨remaining group y,named sy⟩,?_,sy,rfl⟩
    change s.val.2 = (d,group y.1) :: (remaining group y).2
    simp [←h.2,remaining,e.2]
  · rintro s ⟨x,l⟩ h d t e
    have link := h.2
    change s.val.2 = (d,t.val.1) :: t.val.2 at e
    rw [←link] at e
    cases l with
    | nil => simp [remaining] at e
    | cons item l =>
      obtain ⟨b,u⟩ := item
      simp only [remaining,List.map_cons,List.cons.injEq,Prod.mk.injEq] at e
      obtain ⟨⟨rfl,v⟩,w⟩ := e
      exact ⟨(u,l),⟨h.1,rfl⟩,archive_closed _ b _ ⟨h.1,rfl⟩,Prod.ext v w⟩

theorem compressed_cover :
    signatures.attach.length = 22 ∧ (∀ s : State, s ∈ signatures.attach) ∧
    (∀ s : State, ∃ x, represents x s) ∧
    (∀ x, included x → ∃ s, represents x s) ∧
    (∀ x y, (x,y) ∈ positions → ∃ s, represents x s ∧ represents y s) := by
  refine ⟨by simp [census.1],fun s => by simp,?_,fun x h => ⟨⟨_,named h⟩,h,rfl⟩,?_⟩
  · intro s
    obtain ⟨x,h,e⟩ := List.mem_map.mp
      (List.contains_iff_mem.mp (List.all_eq_true.mp census.2.2.2.1 _ s.property))
    exact ⟨x,h,e⟩
  · intro x y h
    have hx : included x := List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩
    have hy : included y := List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩
    exact ⟨⟨_,named hx⟩,⟨hx,rfl⟩,hy,((path_iff archive_closed group hx hy).mp
      (paired_compatible x y h)).symm⟩

/-- 无须假定状态是原位置的函数。允许同一份余程在不同来历中占用多个状态，
    只要给定列表覆盖了各位置的一个匹配状态，列表也至少有 22 项。 -/
theorem minimum_bisim {Z : Type} (N : System Z Nat (Nat × Nat))
    (R : Path Site → Z → Prop) (b : Bisim exactCourse N R)
    (names : List Z) (cover : ∀ x, included x → ∃ z ∈ names, R x z) :
    22 ≤ names.length := by
  rw [←census.1]
  refine Irredundance.count census.2.1
    (fun s z => ∃ x, included x ∧ remaining group x = s ∧ R x z) ?_ ?_
  · intro s hs
    obtain ⟨x,h,e⟩ := compressed_cover.2.2.1 ⟨s,hs⟩
    obtain ⟨z,hz,t⟩ := cover x h
    exact ⟨z,hz,x,h,e,t⟩
  · rintro _ _ _ _ z ⟨x,hx,rfl,u⟩ ⟨y,hy,rfl,v⟩
    exact (path_iff archive_closed group hx hy).mp ⟨_,b.comp b.flip,z,u,v⟩

end MedicalHarness.Unified.CourseMatching.Branches

/-! 单问一经常数与某次传病所到的脏类。每题先分别确定同答要求与运算，
    再检查允许的换读能否支持两个最细分类的乘积。 -/
namespace MedicalHarness.Unified.CourseMatching.Product
open MedicalHarness.Unified

section General
variable {X Y I J A B V : Type}

def pair (p : X → A) (q : Y → B) (z : X × Y) := (p z.1,q z.2)

def respects (R : X → X → Prop) (p : X → A) := ∀ x y, R x y → p x = p y
def fits (R : X → X → Prop) (f : I → X → X) (p : X → A) :=
  respects R p ∧ Core.stable f p

/-- 分类本身合法，且同类者在任意合法问题下都同答。 -/
def finest (R : X → X → Prop) (f : I → X → X) (p : X → A) :=
  fits R f p ∧ ∀ (C : Type) (k : X → C), fits R f k → ∀ x y, p x = p y → k x = k y

def independent (R : X → X → Prop) (S : Y → Y → Prop) (u v : X × Y) :=
  (R u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ S u.2 v.2)

def action (f : I → X → X) (g : J → Y → Y) : I ⊕ J → X × Y → X × Y
  | .inl i,(a,b) => (f i a,b)
  | .inr j,(a,b) => (a,g j b)

theorem section_iff (R : X → X → Prop) (S : Y → Y → Prop) (k : X × Y → V) :
    respects (independent R S) k ↔
      (∀ y, respects R (fun x => k (x,y))) ∧ (∀ x, respects S (fun y => k (x,y))) := by
  constructor
  · intro h
    exact ⟨fun _ _ _ e => h _ _ (.inl ⟨e,rfl⟩),fun _ _ _ e => h _ _ (.inr ⟨rfl,e⟩)⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ ⟨u,v⟩ h
    change (R x u ∧ y=v) ∨ (x=u ∧ S y v) at h
    rcases h with ⟨e,rfl⟩|⟨rfl,e⟩
    · exact a y x u e
    · exact b x y v e

/-- 合法问题可同时观察两个坐标，输出不必能拆成两题各自的答案。 -/
theorem product_finest {R : X → X → Prop} {S : Y → Y → Prop}
    {f : I → X → X} {g : J → Y → Y} {p : X → A} {q : Y → B}
    (a : finest R f p) (b : finest S g q) :
    finest (independent R S) (action f g) (pair p q) := by
  constructor
  · constructor
    · apply (section_iff _ _ _).mpr
      exact ⟨fun _ _ _ t => Prod.ext (a.1.1 _ _ t) rfl,fun _ _ _ t => Prod.ext rfl (b.1.1 _ _ t)⟩
    · rintro (i|j) ⟨x,y⟩ ⟨u,v⟩ e
      · change (p x,q y) = (p u,q v) at e
        exact Prod.ext (a.1.2 i x u (Prod.mk.inj e).1) (Prod.mk.inj e).2
      · change (p x,q y) = (p u,q v) at e
        exact Prod.ext (Prod.mk.inj e).1 (b.1.2 j y v (Prod.mk.inj e).2)
  · rintro C k ⟨ok,stable⟩ ⟨x,y⟩ ⟨u,v⟩ e
    obtain ⟨r,s⟩ := (section_iff _ _ _).mp ok
    have left : fits R f (fun t => k (t,y)) :=
      ⟨r y,fun i l m eq => stable (.inl i) (l,y) (m,y) eq⟩
    have right : fits S g (fun t => k (u,t)) :=
      ⟨s u,fun j l m eq => stable (.inr j) (u,l) (u,m) eq⟩
    exact (a.2 C _ left x u (congrArg Prod.fst e)).trans
      (b.2 C _ right y v (congrArg Prod.snd e))

/-- 直接把 Core 的稳定商用作最细读法。 -/
theorem canonical (R : X → X → Prop) (f : I → X → X) :
    finest R f (Quot.mk (Core.along R f)) := by
  obtain ⟨on,⟨move,act⟩,_⟩ := Core.stable_quotient (C := Unit) R f
  refine ⟨⟨on,?_⟩,?_⟩
  · intro i x y e
    rw [←act,←act,e]
  · intro C k h x y e
    obtain ⟨read,t⟩ := (Core.stable_quotient (C := C) R f).2.2 k h.1 h.2
    rw [←t,←t,e]

/-- 允许的换读关系改变时，保住乘积的充要条件。每次单独换读都能由新关系
    及其运算后像的等价闭包推出即可，不必要求它本身就是一条允许边。 -/
theorem restricted_iff {R : X → X → Prop} {S : Y → Y → Prop}
    {f : I → X → X} {g : J → Y → Y} {p : X → A} {q : Y → B}
    (a : finest R f p) (b : finest S g q)
    (T : X × Y → X × Y → Prop) (legal : respects T (pair p q)) :
    finest T (action f g) (pair p q) ↔
      respects (independent R S) (Quot.mk (Core.along T (action f g))) := by
  have rect := product_finest a b
  have z := canonical T (action f g)
  constructor
  · exact fun h x y e => h.2 _ _ z.1 x y (rect.1.1 x y e)
  · intro pass
    refine ⟨⟨legal,rect.1.2⟩,?_⟩
    intro C k h
    have shared : respects (independent R S) k := fun x y e => z.2 C k h x y (pass x y e)
    exact rect.2 C k ⟨shared,h.2⟩

/-- 各家独立取读时，联合问题可由每一对来源分别读出，等价于只从
    两边各自的共同商读出。两套来源非空，允许任意配问。 -/
theorem readers_iff {U : I → Type} {V : J → Type} [Nonempty I] [Nonempty J]
    (p : (i : I) → X → U i) (q : (j : J) → Y → V j) (k : X × Y → A) :
    (∀ i j, Core.Determines (fun _ => True) (pair (p i) (q j)) k) ↔
    ∃ h : Quot (Core.linked (fun _ => True) p) × Quot (Core.linked (fun _ => True) q) → A,
      ∀ x y, h (Quot.mk _ x,Quot.mk _ y) = k (x,y) := by
  let r := Core.linked (fun _ => True) p
  let s := Core.linked (fun _ => True) q
  constructor
  · intro read
    obtain ⟨i⟩ : Nonempty I := inferInstance
    obtain ⟨j⟩ : Nonempty J := inferInstance
    have left (y : Y) := (Core.common_iff (fun _ => True) p (fun x => k (x,y))).mp
      (fun i' x u _ _ e => read i' j (x,y) (u,y) trivial trivial (Prod.ext e rfl))
    have right (x : X) := (Core.common_iff (fun _ => True) q (fun y => k (x,y))).mp
      (fun j' y v _ _ e => read i j' (x,y) (x,v) trivial trivial (Prod.ext rfl e))
    have l : ∀ y x u, r x u → k (x,y) = k (u,y) := by
      intro y x u e
      obtain ⟨h,t⟩ := left y
      exact (t _ trivial).symm.trans ((congrArg h (Quot.sound e)).trans (t _ trivial))
    have m : ∀ x y v, s y v → k (x,y) = k (x,v) := by
      intro x y v e
      obtain ⟨h,t⟩ := right x
      exact (t _ trivial).symm.trans ((congrArg h (Quot.sound e)).trans (t _ trivial))
    let first (x : X) : Quot s → A := Quot.lift (fun y => k (x,y)) (m x)
    have respectsLeft : ∀ x u, r x u → first x = first u := by
      intro x u e
      funext z
      exact Quot.inductionOn z (fun y => l y x u e)
    exact ⟨fun z => (Quot.lift first respectsLeft z.1) z.2,fun _ _ => rfl⟩
  · rintro ⟨h,ok⟩ i j ⟨x,y⟩ ⟨u,v⟩ _ _ e
    rw [←ok,←ok]
    exact congrArg h (Prod.ext
      (Quot.sound (show r x u from ⟨trivial,trivial,i,congrArg Prod.fst e⟩))
      (Quot.sound (show s y v from ⟨trivial,trivial,j,congrArg Prod.snd e⟩)))
end General

open MedicalHarness.Studies
open MedicalHarness.Unified.Mechanism (Site organ advance)

abbrev Amount := Fin 3
abbrev Input := Amount × Site

/-- 血气只取三篇实见的三种取值，依次为多血少气、少血多气、俱多。 -/
def amount (s : String) : Amount :=
  if s = "多血多气" then 2 else if s = "少血多气" then 1 else 0

def name (a : Amount) :=
  if a = 2 then "多血多气" else if a = 1 then "少血多气" else "多血少气"

def abundant (a : Amount) := a == 2
def switch (a : Amount) : Amount := if a = 0 then 1 else if a = 1 then 0 else 2

def grades (alt : Bool) := (X19.compare alt).flatMap fun r =>
  [(amount r.2.1,amount r.2.2.1),(amount r.2.1,amount r.2.2.2)]

def places := Parallel.alignments.map (pair Branches.index Branches.index)

abbrev blood (a b : Amount) := (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)
abbrev site (x y : Site) := x=1 ∧ (y=0 ∨ y=2)
abbrev together := independent blood site
abbrev strict (u v : Input) := blood u.1 v.1 ∧ site u.2 v.2

/-- 血气用《素问》常数分别对两处《灵枢》。原表实际给出五种有序对。
    临时编号不把表外字样算作新的血气值。 -/
theorem blood_pairs (alt : Bool) :
    ((X19.compare alt).all fun r =>
      name (amount r.2.1) == r.2.1 && name (amount r.2.2.1) == r.2.2.1 &&
      name (amount r.2.2.2) == r.2.2.2) ∧
    ∀ a b, (a,b) ∈ grades alt ↔ blood a b ∨ a = b := by
  unfold grades
  rw [(X19.from_tables alt).2.2.2.2.2]
  cases alt <;> decide

set_option maxHeartbeats 1500000 in
theorem site_pairs : ∀ x y, (x,y) ∈ places ↔ site x y ∨ (x=y ∧ x≠1) := by decide

theorem amount_section {V : Type} (k : Amount → V) :
    respects blood k ↔ ∃ g : Bool → V, ∀ a, k a = g (abundant a) := by
  have text : respects blood k ↔ ∀ alt, Measurement.concordant (k ∘ amount) alt := by
    simp only [Measurement.amount_iff,forall_const]
    constructor
    · exact fun h => h 0 1 (Or.inl ⟨rfl,rfl⟩)
    · rintro h _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact h
      · exact h.symm
  rw [text,Measurement.finest_amount]
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g,fun a => ?_⟩
    have good : ∀ i, amount (name i) = i ∧ (name i == "多血多气") = abundant i := by decide
    have obs : Measurement.observed (name a) := by
      have : ∀ i, name i = "多血少气" ∨ name i = "少血多气" ∨ name i = "多血多气" := by decide
      exact this a
    simpa only [Function.comp_apply,(good a).1,(good a).2] using h _ obs
  · rintro ⟨g,h⟩
    refine ⟨g,?_⟩
    rintro _ (rfl|rfl|rfl)
    · exact h 0
    · exact h 1
    · exact h 2

def firstOp (enabled : Bool) (_ : Unit) (a : Amount) := if enabled then switch a else a
def secondOp (enabled : Bool) (_ : Unit) (x : Site) := if enabled then advance 2 x else x
def bySite (enabled : Bool) (x : Site) := if enabled then 0 else Branches.group x

theorem first_finest (e : Bool) : finest blood (firstOp e) abundant := by
  constructor
  · constructor
    · unfold respects; decide
    · intro _ x y h
      have p : ∀ i, abundant (firstOp e () i) = abundant i := by cases e <;> decide
      simpa only [p] using h
  · intro V k a x y eq
    obtain ⟨g,h⟩ := (amount_section k).mp a.1
    rw [h,h,eq]

theorem indexed {V : Type} (k : Site → V) : respects site k ↔ Branches.agrees k := by
  rw [Branches.agrees_iff]
  constructor
  · exact fun h => ⟨h 1 2 ⟨rfl,.inr rfl⟩,h 1 0 ⟨rfl,.inl rfl⟩⟩
  · rintro ⟨a,b⟩ _ _ ⟨rfl,rfl|rfl⟩
    · exact b
    · exact a

/-- 在所胜算子下稳定的脏类答案，通过前章由原始异读推出的 retained。 -/
theorem all_sites {V : Type} (k : Site → V) (h : fits site (secondOp true) k) :
    ∀ i, k i = k 1 := by
  let labels := ["心","肺","肝","脾","肾"]
  have inRange : ∀ i, organ i ∈ labels := by unfold labels; decide
  have origin : ∀ u ∈ Parallel.contrasts,
      organ (Branches.index u.1) = u.1 ∧ organ (Branches.index u.2) = u.2 := by decide
  have iz : ∀ i, Branches.index (organ i) = i := by decide
  have move : ∀ i, Parallel.step () (organ i) = organ (secondOp true () i) := by decide
  have travel (w : List Unit) (i : Site) :
      Core.forward Parallel.step w (organ i) = organ (Core.forward (secondOp true) w i) := by
    induction w with
    | nil => rfl
    | cons u tail ih => rw [Core.forward,ih,move]; rfl
  have pass : ∀ i j, k i = k j → ∀ w,
      k (Core.forward (secondOp true) w i) = k (Core.forward (secondOp true) w j) := by
    intro i j e w
    induction w with
    | nil => exact e
    | cons u w ih => exact h.2 u _ _ ih
  have shared := (indexed k).mp h.1
  have all : ∀ s ∈ labels, (k ∘ Branches.index) s = (k ∘ Branches.index) "心" := by
    apply (Parallel.retained _).mp
    rw [Core.stable_iff]
    intro x y edge w
    obtain ⟨u,v⟩ := origin (x,y) edge
    change organ (Branches.index x) = x at u
    change organ (Branches.index y) = y at v
    have carry (s : String) (m : organ (Branches.index s) = s) :
        (k ∘ Branches.index) (Core.forward Parallel.step w s) =
          k (Core.forward (secondOp true) w (Branches.index s)) := by
      have t := travel w (Branches.index s)
      rw [m] at t
      simp only [Function.comp_apply,t,iz]
    rw [carry x u,carry y v]
    exact pass _ _ (shared _ _ edge) w
  intro i
  simpa only [Function.comp_apply,iz] using all (organ i) (inRange i)

theorem second_finest (e : Bool) : finest site (secondOp e) (bySite e) := by
  constructor
  · constructor
    · unfold respects; cases e <;> decide
    · intro _ x y h
      cases e
      · exact h
      · rfl
  · intro V k h x y eq
    cases e
    · obtain ⟨a,b⟩ := (Branches.agrees_iff k).mp ((indexed k).mp h.1)
      have p : ∀ i j, bySite false i = bySite false j →
          i=j ∨ ((i=0 ∨ i=1 ∨ i=2) ∧ (j=0 ∨ j=1 ∨ j=2)) := by decide
      have := p x y eq
      grind
    · exact (all_sites k h x).trans (all_sites k h y).symm

theorem paired_finest (a b : Bool) :
    finest together (action (firstOp a) (secondOp b)) (pair abundant (bySite b)) :=
  product_finest (first_finest a) (second_finest b)


/-- 两列都换来源，也容许换后某一项读数未变。允许将任选一经与任选一站相配。 -/
def sourceChange (alt : Bool) (u v : Input) :=
  (u.1,v.1) ∈ grades alt ∧ (u.2,v.2) ∈ places

theorem from_text (alt : Bool) (u v : Input) :
    (sourceChange alt u v ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2) ↔ strict u v := by
  simp only [sourceChange,(blood_pairs alt).2,site_pairs]
  have check : ∀ i j : Amount, ∀ x y : Site,
      ((blood i j ∨ i=j) ∧ (site x y ∨ (x=y ∧ x≠1))) ∧ i≠j ∧ x≠y ↔
      blood i j ∧ site x y := by decide
  exact check _ _ _ _

theorem source_iff {V : Type} (alt : Bool) (k : Input → V) :
    respects (sourceChange alt) k ↔ respects together k := by
  have left (i j : Amount) := (blood_pairs alt).2 i j
  rw [section_iff]
  constructor
  · intro h
    have siteOnly (a : Amount) (x y : Site) (e : site x y) : k (a,x) = k (a,y) :=
      h _ _ ⟨(left a a).mpr (.inr rfl),(site_pairs x y).mpr (.inl e)⟩
    refine ⟨?_,siteOnly⟩
    intro x i j e
    have change (z : Site) (p : z ≠ 1) : k (i,z) = k (j,z) :=
      h _ _ ⟨(left i j).mpr (.inl e),(site_pairs z z).mpr (.inr ⟨rfl,p⟩)⟩
    by_cases a : x = 1
    · subst x
      exact (siteOnly i 1 0 (by decide)).trans
        ((change 0 (by decide)).trans (siteOnly j 1 0 (by decide)).symm)
    · exact change x a
  · rintro ⟨l,r⟩ ⟨i,x⟩ ⟨j,y⟩ ⟨a,b⟩
    have one : k (i,x) = k (j,x) :=
      ((left i j).mp a).elim (l x i j) (fun t => congrArg (fun n => k (n,x)) t)
    have two : k (j,x) = k (j,y) :=
      ((site_pairs x y).mp b).elim (r j x y) (fun t => congrArg (fun z => k (j,z)) t.1)
    exact one.trans two

/-- 两项读数都必须改变时，核心例子只连两组三点。
    若允许在组上求所胜，十个非俱多的点全连，俱多的五点仍分开。 -/
def strictCode (move : Bool) (p : Input) : Input :=
  if p.1 = 2 then p
  else if move then (0,1)
  else if p.2=0 ∨ p.2=2 then (switch p.1,1) else p

theorem strict_fits (a b : Bool) : fits strict (action (firstOp a) (secondOp b)) (strictCode b) := by
  have same : ∀ i j x y, strict (i,x) (j,y) → strictCode b (i,x) = strictCode b (j,y) :=
    by cases b <;> decide
  have comm : ∀ i x, ∀ d : Bool,
      let m := if d then Sum.inl () else Sum.inr ()
      strictCode b (action (firstOp a) (secondOp b) m (i,x)) =
      strictCode b (action (firstOp a) (secondOp b) m (strictCode b (i,x))) :=
    by cases a <;> cases b <;> decide
  have step (d : Unit ⊕ Unit) (u : Input) :
      strictCode b (action (firstOp a) (secondOp b) d u) =
      strictCode b (action (firstOp a) (secondOp b) d (strictCode b u)) := by
    cases d
    · exact comm u.1 u.2 true
    · exact comm u.1 u.2 false
  refine ⟨fun x y => same _ _ _ _,?_⟩
  intro d u v h
  rw [step d u,step d v,h]

private theorem ring_constant {V : Type} {k : Input → V} {a : Bool}
    (st : Core.stable (action (firstOp a) (secondOp true)) k)
    (i : Amount) (eq : k (i,0) = k (i,2)) : ∀ x, k (i,x) = k (i,0) := by
  have move {x y} (h : k (i,x) = k (i,y)) : k (i,advance 2 x) = k (i,advance 2 y) :=
    st (.inr ()) (i,x) (i,y) h
  have v : k (i,2) = k (i,4) := move eq
  have w : k (i,4) = k (i,1) := move v
  have z : k (i,1) = k (i,3) := move w
  have p : ∀ x : Site, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by decide
  intro x
  rcases p x with rfl|rfl|rfl|rfl|rfl <;> simp [←z,←w,←v,←eq]

theorem strict_finest (a b : Bool) :
    finest strict (action (firstOp a) (secondOp b)) (strictCode b) := by
  refine ⟨strict_fits a b,?_⟩
  intro V k h
  suffices reduce : ∀ x, k (strictCode b x) = k x by
    intro x y e
    exact (reduce x).symm.trans ((congrArg k e).trans (reduce y))
  cases b
  · have back : ∀ i j, strictCode false (i,j) = (i,j) ∨ strict (strictCode false (i,j)) (i,j) :=
      by decide
    exact fun x => (back x.1 x.2).elim (congrArg k) (h.1 _ _)
  · have p := h.1 (1,1) (0,0) (by decide)
    have q := h.1 (0,1) (1,0) (by decide)
    have z := ring_constant h.2 0 (p.symm.trans (h.1 (1,1) (0,2) (by decide)))
    have u := ring_constant h.2 1 (q.symm.trans (h.1 (0,1) (1,2) (by decide)))
    have cases3 : ∀ i : Amount, i=0 ∨ i=1 ∨ i=2 := by decide
    rintro ⟨i,x⟩
    rcases cases3 i with rfl|rfl|rfl
    · exact (z 1).trans (z x).symm
    · exact q.trans (u x).symm
    · rfl

/-- 只同步两项运算和只许同时改值是两种限制。前者在这里仍能分别执行。 -/
def synchronous (_ : Unit) (z : Input) := (switch z.1,advance 2 z.2)

theorem simultaneous_steps {V : Type} (k : Input → V) :
    Core.stable synchronous k ↔ Core.stable (action (firstOp true) (secondOp true)) k := by
  have powers : ∀ i x,
      Core.forward synchronous (List.replicate 5 ()) (i,x) = (switch i,x) ∧
      Core.forward synchronous (List.replicate 6 ()) (i,x) = (i,advance 2 x) := by decide
  constructor
  · intro h
    have all := (Core.preserves_steps synchronous k k h).mp (fun _ _ _ _ e => e)
    rintro (d|d) ⟨i,x⟩ ⟨j,y⟩ e
    · have p := congrFun (all _ _ trivial trivial e) (List.replicate 5 ())
      change k (Core.forward synchronous (List.replicate 5 ()) (i,x)) =
        k (Core.forward synchronous (List.replicate 5 ()) (j,y)) at p
      rw [(powers _ _).1,(powers _ _).1] at p
      exact p
    · have p := congrFun (all _ _ trivial trivial e) (List.replicate 6 ())
      change k (Core.forward synchronous (List.replicate 6 ()) (i,x)) =
        k (Core.forward synchronous (List.replicate 6 ()) (j,y)) at p
      rw [(powers _ _).2,(powers _ _).2] at p
      exact p
  · intro h _ x y e
    exact h (.inr ()) _ _ (h (.inl ()) x y e)

section Counts
variable {V K : Type} {T : Input → Input → Prop} {op : Unit ⊕ Unit → Input → Input}

def inputs : List Input := ([0,1,2] : List Amount).flatMap fun i => Mechanism.ring.map (i,·)

/-- 大小只数实际可分的答案，不计表外取值。 -/
def size (k : Input → V) (n : Nat) :=
  ∃ l : List V, l.Nodup ∧ l.length = n ∧ (∀ x, k x ∈ l) ∧ ∀ y ∈ l, ∃ x, k x = y

private theorem counted [DecidableEq V] (k : Input → V) (n : Nat)
    (test : ((inputs.map k).eraseDups).Nodup ∧ (inputs.map k).eraseDups.length = n ∧
      (∀ i j, k (i,j) ∈ (inputs.map k).eraseDups) ∧
      (∀ v ∈ (inputs.map k).eraseDups, v ∈ inputs.map k)) : size k n := by
  refine ⟨_,test.1,test.2.1,fun p => test.2.2.1 _ _,?_⟩
  intro v hv
  obtain ⟨x,_,e⟩ := List.mem_map.mp (test.2.2.2 _ hv)
  exact ⟨x,e⟩

/-- 任意合法判断能分辨的值都不超过见证的数目。 -/
theorem upper_bound {p : Input → V} {n : Nat} (best : finest T op p) (sz : size p n)
    (k : Input → K) (ok : fits T op k) (values : List K)
    (nd : values.Nodup) (actual : ∀ v ∈ values, ∃ x, k x = v) : values.length ≤ n := by
  obtain ⟨l,_,rfl,h,_⟩ := sz
  refine Irredundance.count nd (fun a b => ∃ x, k x = a ∧ p x = b) ?_ ?_
  · intro a ha
    obtain ⟨x,rfl⟩ := actual _ ha
    exact ⟨_,h x,x,rfl,rfl⟩
  · rintro _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,e⟩
    exact best.2 K k ok x y e.symm

/-- 若要从编码恢复一切合法判断，实际使用的码值也至少有这么多。 -/
theorem lower_bound {p : Input → V} {n : Nat} (best : finest T op p) (sz : size p n)
    (k : Input → K) (values : List K) (covers : ∀ x, k x ∈ values)
    (universal : ∀ (U : Type) (u : Input → U), fits T op u →
      ∀ x y, k x = k y → u x = u y) : n ≤ values.length := by
  obtain ⟨l,nd,rfl,_,h⟩ := sz
  refine Irredundance.count nd (fun a b => ∃ x, p x = a ∧ k x = b) ?_ ?_
  · intro a ha
    obtain ⟨x,rfl⟩ := h _ ha
    exact ⟨_,covers x,x,rfl,rfl⟩
  · rintro _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,e⟩
    exact universal V p best.1 x y e.symm

set_option maxHeartbeats 1400000 in
theorem sizes (b : Bool) :
    size (pair abundant (bySite b)) (if b then 2 else 6) ∧
    size (strictCode b) (if b then 6 else 11) := by
  constructor <;> apply counted <;> cases b <;> decide

/-- 三种换读标准的确切类别数。是否另许血气互换不影响这些结果。 -/
theorem comparison (alt a b : Bool) :
    let op := action (firstOp a) (secondOp b)
    let code := pair abundant (bySite b)
    finest together op code ∧ finest (sourceChange alt) op code ∧
    size code (if b then 2 else 6) ∧
    finest strict op (strictCode b) ∧ size (strictCode b) (if b then 6 else 11) := by
  have t := paired_finest a b
  refine ⟨t,⟨⟨(source_iff _ _).mpr t.1.1,t.1.2⟩,?_⟩,(sizes b).1,strict_finest a b,(sizes b).2⟩
  intro V k h
  exact t.2 V k ⟨(source_iff alt _).mp h.1,h.2⟩

/-- 严格同时改值时，俱多一行从来没有作为换值边的端点。
    即便加上两种运算，该行的心与脾仍可区分。 -/
theorem lost_single_change (b : Bool) :
    together (2,1) (2,2) ∧ strictCode b (2,1) ≠ strictCode b (2,2) ∧
    pair abundant (bySite b) (2,1) = pair abundant (bySite b) (2,2) := by
  unfold together independent
  cases b <;> decide

end Counts
end MedicalHarness.Unified.CourseMatching.Product
