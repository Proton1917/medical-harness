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
  constructor
  · rintro ⟨f,h⟩ x a y b e d
    rw [← h x a,← h y b,e,d]
  · intro h
    classical
    have out (b : B) (c : C) : ∃ s, ∀ v ∈ rows, key v = b → gap v.gap = c → s = v.site := by
      by_cases a : ∃ x ∈ rows, key x = b ∧ gap x.gap = c
      · obtain ⟨x,p,rfl,rfl⟩ := a
        exact ⟨x.site,fun v t e k => h x p v t e.symm k.symm⟩
      · exact ⟨"",fun v t e k => (a ⟨v,t,e,k⟩).elim⟩
    exact ⟨fun b c => (out b c).choose,fun v t => (out _ _).choose_spec v t rfl rfl⟩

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
  constructor
  · rintro ⟨f,h⟩
    exact (h _ exact_witness.1).symm.trans (h _ exact_witness.2.1)
  · intro same
    classical
    have fib (s : String) : ∃ q, ∀ x ∈ rows, x.words = s → q = π x.site := by
      by_cases b : ∃ x ∈ rows, x.words = s
      · obtain ⟨x,a,rfl⟩ := b
        refine ⟨π x.site,?_⟩
        intro y h e
        by_cases k : x.site = y.site
        · exact congrArg π k
        have t : (x.site,y.site) ∈ [("心","小肠"),("小肠","心")] := by
          rw [← only_pair]
          exact List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr
            ⟨y,List.mem_filter.mpr ⟨h,by simp [e,k]⟩,rfl⟩⟩
        simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at t
        rcases t with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> first | exact same | exact same.symm
      · exact ⟨"",fun x a e => (b ⟨x,a,e⟩).elim⟩
    exact ⟨fun s => (fib s).choose,fun x a => (fib x.words).choose_spec x a rfl⟩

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
        (∀ a ∈ l.map f, pred a) ↔ ∀ x ∈ l, pred (f x) := by
      constructor
      · intro q x t
        exact q _ (List.mem_map.mpr ⟨x,t,rfl⟩)
      · intro q a t
        obtain ⟨x,k,rfl⟩ := List.mem_map.mp t
        exact q _ k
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
