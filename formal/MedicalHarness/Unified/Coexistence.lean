import MedicalHarness.Studies.SH06A
import MedicalHarness.Studies.SH08A
import MedicalHarness.Studies.SH08E
import MedicalHarness.Studies.WB01E
import MedicalHarness.Studies.WB02E
import MedicalHarness.Studies.WB02K
import MedicalHarness.Unified.Core

/-! 同人、同病程、同次发作由同一键给出。归属、兼见和条文用的原称分别提问。 -/
namespace MedicalHarness.Unified.Coexistence
open MedicalHarness.Studies

/-- 标签和病程键均不要求有限。正证、明否与完整病程共用同一索引。 -/
abbrev Trace (K L : Type) := K → L → Nat → Prop

variable {K L : Type}

def Continuous (x : Trace K L) :=
  ∀ k l a t b, x k l a → x k l b → a ≤ t → t ≤ b → x k l t

def Single (x : Trace K L) :=
  ∀ k t a b, x k a t → x k b t → a = b

def Avoid (x n : Trace K L) := ∀ k l t, x k l t → ¬ n k l t

def hull (p : Trace K L) : Trace K L :=
  fun k l t => ∃ a b, p k l a ∧ p k l b ∧ a ≤ t ∧ t ≤ b

theorem includes (p : Trace K L) (k l t) (h : p k l t) : hull p k l t :=
  ⟨t,t,h,h,Nat.le_refl _,Nat.le_refl _⟩

theorem continuous_hull (p : Trace K L) : Continuous (hull p) := by
  rintro k l a t b ⟨i,_,hi,_,ia,_⟩ ⟨_,j,_,hj,_,bj⟩ at' tb
  exact ⟨i,j,hi,hj,Nat.le_trans ia at',Nat.le_trans tb bj⟩

theorem least_hull {p x : Trace K L} (hx : Continuous x)
    (hp : ∀ k l t, p k l t → x k l t) (k l t) (h : hull p k l t) : x k l t := by
  obtain ⟨a,b,ha,hb,i,j⟩ := h
  exact hx k l a t b (hp _ _ _ ha) (hp _ _ _ hb) i j

/-- 任取无间断、同刻至多一类两项要求的组合。只承诺存在补全，未记不作反面证据。 -/
def Fits (span one : Bool) (p n x : Trace K L) :=
  (∀ k l t, p k l t → x k l t) ∧ Avoid x n ∧
  (span → Continuous x) ∧ (one → Single x)

def required (span : Bool) (p : Trace K L) := if span then hull p else p

theorem maximum_domain (span one : Bool) (p n : Trace K L) :
    (∃ x, Fits span one p n x) ↔
    Avoid (required span p) n ∧ (one → Single (required span p)) := by
  constructor
  · rintro ⟨x,hp,hn,hc,ho⟩
    have bound : ∀ k l t, required span p k l t → x k l t := by
      cases span
      · exact hp
      · exact least_hull (hc rfl) hp
    exact ⟨fun k l t h => hn _ _ _ (bound k l t h),
      fun e k t a b u v => ho e k t a b (bound _ _ _ u) (bound _ _ _ v)⟩
  · rintro ⟨hn,ho⟩
    refine ⟨required span p,?_,hn,?_,ho⟩
    · cases span
      · exact fun _ _ _ h => h
      · exact includes p
    · intro h
      rw [h]
      exact continuous_hull p

theorem merged_attacks :
    let p : Trace Bool Bool := fun k l t => l = k ∧ t = 0
    Single p ∧ Continuous p ∧ ¬Single (fun _ : Unit => fun l t => ∃ k, p k l t) := by
  dsimp
  refine ⟨fun _ _ _ _ a b => a.1.trans b.1.symm,?_,?_⟩
  · rintro k l a t b ⟨h,rfl⟩ ⟨_,rfl⟩ _ u
    exact ⟨h,by omega⟩
  · intro h
    exact Bool.false_ne_true (h () 0 false true ⟨false,rfl,rfl⟩ ⟨true,rfl,rfl⟩)

def middle (i j k : Nat) := max (min i j) (min (max i j) k)

/-- 三对在不同时间相遇时，连续性仅用在夹住中间时点的那一类上。 -/
theorem three_meet {x : Trace K L} (h : Continuous x) (key : K) (a b c : L) (i j k : Nat)
    (ab : x key a i ∧ x key b i) (ac : x key a j ∧ x key c j)
    (bc : x key b k ∧ x key c k) :
    let t := middle i j k
    x key a t ∧ x key b t ∧ x key c t := by
  let t := middle i j k
  have between (l : L) (s u : Nat) (v : x key l s) (w : x key l u)
      (hs : min s u ≤ t) (hu : t ≤ max s u) : x key l t := by
    rcases Nat.le_total s u with lsu | lus
    · exact h key l s t u v w (by omega) (by omega)
    · exact h key l u t s w v (by omega) (by omega)
  exact ⟨between a i j ab.1 ac.1 (by unfold t middle; omega) (by unfold t middle; omega),
    between b i k ab.2 bc.1 (by unfold t middle; omega) (by unfold t middle; omega),
    between c j k ac.2 bc.2 (by unfold t middle; omega) (by unfold t middle; omega)⟩

/-- 甲乙、甲丙、乙丙各有一诊。只变中诊的乙，保持三个阳性配对。 -/
def intermittent (fill : Bool) (l : Fin 3) (t : Nat) : Prop :=
  if l = 0 then t ≤ 1 else if l = 1 then t = 0 ∨ t = 2 ∨ (fill ∧ t = 1)
  else 1 ≤ t ∧ t ≤ 2

theorem missing_middle (fill : Bool) :
    (intermittent fill 0 0 ∧ intermittent fill 1 0) ∧
    (intermittent fill 0 1 ∧ intermittent fill 2 1) ∧
    (intermittent fill 1 2 ∧ intermittent fill 2 2) ∧
    ((∃ t, ∀ l, intermittent fill l t) ↔ fill = true) := by
  refine ⟨⟨by simp [intermittent],by simp [intermittent]⟩,
    ⟨by simp [intermittent],by simp [intermittent]⟩,
    ⟨by simp [intermittent],by simp [intermittent]⟩,?_⟩
  constructor
  · rintro ⟨t,h⟩
    have a : t ≤ 1 := h 0
    have c : 1 ≤ t ∧ t ≤ 2 := h 2
    have e : t = 1 := by omega
    simpa [intermittent,e] using h 1
  · intro h
    refine ⟨1,?_⟩
    intro l
    simp [intermittent,h]

theorem only_middle (l : Fin 3) (t : Nat) :
    (intermittent true l t ↔ intermittent false l t) ↔ ¬ (l = 1 ∧ t = 1) := by
  unfold intermittent
  by_cases p : l = 0
  · simp [p]
  by_cases q : l = 1
  · simp [q]; omega
  simp [p,q]

/-! 两个已确定的连续区间。初见时点、转入时点、复核时点和两终点分别记录。
两次起点可以相同。轻重和多少只取共同规程下的序数与计数，不作病理量值。 -/
structure Course where
  first : Nat
  entry : Nat
  oldEnd : Nat
  newEnd : Nat
  visit : Nat
  left : Nat × Nat
  right : Nat × Nat
  ordered : first ≤ entry
  old : first ≤ oldEnd
  entered : entry ≤ visit
  ongoing : visit ≤ newEnd

def oldAt (h : Course) (t : Nat) := h.first ≤ t ∧ t ≤ h.oldEnd
def newAt (h : Course) (t : Nat) := h.entry ≤ t ∧ t ≤ h.newEnd

structure View where
  together : Bool
  overlap : Bool
  current : Bool
  equalEnd : Bool
  balanced : Bool
  deriving DecidableEq, Repr

def profile (h : Course) : View :=
  ⟨decide (h.first = h.entry),decide (h.entry ≤ h.oldEnd),decide (h.visit ≤ h.oldEnd),
   decide (h.oldEnd = h.newEnd),decide (h.entry ≤ h.oldEnd) && decide (h.left = h.right)⟩

def legal (v : View) : Bool :=
  (v.overlap || !(v.together || v.current || v.balanced)) && (v.current || !v.equalEnd)

theorem sound (h : Course) : legal (profile h) = true := by
  have a := h.old
  have b := h.entered
  have c := h.ongoing
  by_cases p : h.entry ≤ h.oldEnd
  · simp [legal,profile,p]; omega
  · have u : h.first ≠ h.entry := by omega
    have v : ¬h.visit ≤ h.oldEnd := by omega
    have w : h.oldEnd ≠ h.newEnd := by omega
    simp [legal,profile,p,u,v,w]

/-- 所有可行答案用同一构造落在四个时点。不可行输入不宣称返回同一组答案。 -/
def representative (v : View) : Course :=
  { first := if v.together && v.overlap then 1 else 0
    entry := 1
    visit := 2
    oldEnd := if v.overlap then (if v.equalEnd then 3 else if v.current then 2 else 1) else 0
    newEnd := 3
    left := (1,1)
    right := (if v.balanced then 1 else 2,1)
    ordered := by split <;> decide
    old := by cases v with
      | mk a b c d e => cases b <;> cases a <;> cases c <;> cases d <;> simp
    entered := by decide
    ongoing := by decide }

theorem realize (v : View) (ok : legal v = true) : profile (representative v) = v := by
  have h : ∀ a b c d e : Bool, let x : View := ⟨a,b,c,d,e⟩
    legal x = true → profile (representative x) = x := by decide
  cases v
  exact h _ _ _ _ _ ok

private theorem profile_projection :
    Global.ExactProjection (fun w => legal w = true) (fun _ => True) profile :=
  Core.projection _ _ _ (fun h _ => sound h) (fun w hw => ⟨_,trivial,realize w hw⟩)

theorem exact_image (v : View) : (∃ h, profile h = v) ↔ legal v = true := by
  simpa only [true_and] using (profile_projection v).symm

/-- 对一切只依赖这五问的性质，给出原病程到代表元的投影及反向扩充。 -/
theorem reduce_all (P : View → Prop) :
    (∀ h, P (profile h)) ↔ ∀ v, legal v = true → P v := by
  simpa only [true_implies] using (Core.forall_iff profile_projection P).symm

theorem single_switch (h : Course) :
    (¬ ∃ t, oldAt h t ∧ newAt h t) ↔ (profile h).overlap = false := by
  have a := h.ordered
  have b := h.entered
  have c := h.ongoing
  simp only [profile,decide_eq_false_iff_not]
  constructor
  · exact fun n p => n ⟨h.entry,⟨a,p⟩,Nat.le_refl _,Nat.le_trans b c⟩
  · rintro n ⟨t,⟨_,hi⟩,lo,_⟩
    exact n (Nat.le_trans lo hi)

/-- 两区间有交时，只有一方独存的后段存在，当且仅当终点不同。 -/
theorem final_phase (h : Course) (o : (profile h).overlap = true) :
    (∃ t, h.entry ≤ t ∧ ((oldAt h t ∧ ¬newAt h t) ∨ (newAt h t ∧ ¬oldAt h t))) ↔
    (profile h).equalEnd = false := by
  have a := h.ordered
  have b := h.entered
  have c := h.ongoing
  simp [profile] at o
  simp only [oldAt,newAt,profile,decide_eq_false_iff_not]
  constructor
  · rintro ⟨t,u,e⟩; omega
  · intro p
    exact ⟨max h.oldEnd h.newEnd,by omega,by omega⟩

/-- 同诊两证都在时，先后、归并、轻重三读法在本试验中完全自由。 -/
theorem all_three (a d e : Bool) : ∃ h, profile h = ⟨a,true,true,d,e⟩ :=
  (exact_image _).mpr (by simp [legal])

theorem no_common_name {A : Type} (f g j : Bool → A)
    (agree : ∀ h, (profile h).current = true →
      f (profile h).together = g (profile h).equalEnd ∧
      f (profile h).together = j (profile h).balanced) (a b c : Bool) :
    f a = f false ∧ g b = f false ∧ j c = f false := by
  have read := (reduce_all fun v => v.current = true →
    f v.together = g v.equalEnd ∧ f v.together = j v.balanced).mp agree
  have u := read ⟨a,true,true,b,c⟩ (by simp [legal]) rfl
  have w := read ⟨false,true,true,b,c⟩ (by simp [legal]) rfl
  exact ⟨u.1.trans w.1.symm,w.1.symm,w.2.symm⟩

def choices := [false,true]
def profiles : List View := (choices.flatMap fun a => choices.flatMap fun b =>
  choices.flatMap fun c => choices.flatMap fun d => choices.map fun e =>
  (⟨a,b,c,d,e⟩ : View)).filter legal

theorem listed (v : View) : v ∈ profiles ↔ legal v = true := by
  have aux : ∀ a b c d e : Bool, let w : View := ⟨a,b,c,d,e⟩
    w ∈ profiles ↔ legal w = true := by decide
  cases v
  exact aux _ _ _ _ _

theorem census :
    profiles.Nodup ∧ profiles.length = 13 ∧
    (profiles.filter (·.current)).length = 8 ∧
    (profiles.filter fun v => v.overlap && !v.current).length = 4 ∧
    (profiles.filter fun v => !v.overlap).length = 1 ∧
    (profiles.filter fun v => v.overlap && (v.together == v.equalEnd) &&
      (v.together == v.balanced)).length = 3 := by decide

/-- 观测菜单的五列只问区间和比较结果。逐一删去，均有只差该列的实在病程。 -/
def visible (m v : View) : View := ⟨m.together && v.together,m.overlap && v.overlap,
  m.current && v.current,m.equalEnd && v.equalEnd,m.balanced && v.balanced⟩

def Enough (m : View) := ∀ h g, visible m (profile h) = visible m (profile g) → profile h = profile g

theorem minimum (m : View) : Enough m ↔ m = ⟨true,true,true,true,true⟩ := by
  constructor
  · intro p
    have separate (x y : View) (hx : legal x = true) (hy : legal y = true) (ne : x ≠ y) :
        visible m x ≠ visible m y := by
      obtain ⟨h,rfl⟩ := (exact_image x).mpr hx
      obtain ⟨g,rfl⟩ := (exact_image y).mpr hy
      exact mt (p h g) ne
    have a := separate ⟨false,true,false,false,false⟩ ⟨true,true,false,false,false⟩
      rfl rfl (by decide)
    have b := separate ⟨false,false,false,false,false⟩ ⟨false,true,false,false,false⟩
      rfl rfl (by decide)
    have c := separate ⟨false,true,false,false,false⟩ ⟨false,true,true,false,false⟩
      rfl rfl (by decide)
    have d := separate ⟨false,true,true,false,false⟩ ⟨false,true,true,true,false⟩
      rfl rfl (by decide)
    have e := separate ⟨false,true,false,false,false⟩ ⟨false,true,false,false,true⟩
      rfl rfl (by decide)
    cases m
    simp [visible] at a b c d e
    simp_all
  · rintro rfl h g
    cases profile h
    cases profile g
    simp [visible]

/-! 第48、181、185、244条。比较同一段中能成立的局部转属依据。
第181条按旧专题取包含亡津、胃燥的全段依据。第48条沿用二阳并病原称。 -/
structure History extends SH08A.Course where
  two : Bool
  cunSlow : Bool
  guanFloating : Bool
  chiWeak : Bool
  noPurge : Bool
  noChills : Bool
  thirsty : Bool

def Aligned (x : History) : Prop :=
  x.first < x.later ∧ ¬ (x.purge = true ∧ x.noPurge = true)

structure Routes where
  underBoth : Bool
  fromSweat : Bool
  fromPurge : Bool
  fromUrine : Bool
  incomplete : Bool
  reversal : Bool
  unpurged : Bool
  deriving DecidableEq, Repr

def triggered (x : History) : Routes :=
  let prior := x.taiyang && x.fluidLoss && x.dry
  let start := x.taiyang && x.atOnset && x.sweat && x.incomplete
  ⟨x.two && start,prior && x.sweat,prior && x.purge,prior && x.diuresis,start,
    (SH08A.routes x.toCourse)[2]!,
    x.taiyang && x.cunSlow && x.guanFloating && x.chiWeak && x.noPurge && x.noChills && x.thirsty⟩

def allowed (v : Routes) : Bool :=
  (!v.underBoth || v.incomplete) && !(v.fromPurge && v.unpurged) &&
  (!(v.incomplete && (v.fromPurge || v.fromUrine)) || v.fromSweat)

theorem prior_equations (x : History) :
    let v := triggered x
    SH08A.routes x.toCourse =
      [v.fromSweat || v.fromPurge || v.fromUrine,v.incomplete,v.reversal] ∧
    SH06A.readings[31].groups = [["二阳并病"],["太阳初得"],["发汗不彻"]] ∧
    SH08E.readings[14].groups =
      [["太阳病"],["寸缓"],["关浮"],["尺弱"],["未下"],["不恶寒"],["渴"]] := by
  refine ⟨?_,rfl,rfl⟩
  simp [triggered,SH08A.routes]
  grind

theorem route_constraints (x : History) (hx : Aligned x) : allowed (triggered x) = true := by
  have e := hx.2
  simp [allowed,triggered]
  grind

/-- 给任意候选补一个共同的病历。第181条三路共享亡津和胃燥两项。 -/
def history (v : Routes) : History :=
  { SH08A.exampleCourse 2 with
    first := 0
    later := 1
    taiyang := true
    sweat := v.fromSweat || v.incomplete
    purge := v.fromPurge
    diuresis := v.fromUrine
    fluidLoss := true
    dry := v.fromSweat || v.fromPurge || v.fromUrine
    atOnset := v.incomplete
    incomplete := v.incomplete
    wetLater := v.reversal
    two := v.underBoth
    cunSlow := true
    guanFloating := true
    chiWeak := true
    noPurge := v.unpurged
    noChills := true
    thirsty := true }

theorem realize_routes (v : Routes) (ok : allowed v = true) :
    Aligned (history v) ∧ triggered (history v) = v := by
  rcases v with ⟨a,b,c,d,e,f,g⟩
  cases b <;> simp [allowed] at ok <;>
    simp [Aligned,history,SH08A.exampleCourse,triggered,SH08A.routes] <;> grind

theorem exact_routes (v : Routes) :
    (∃ x, Aligned x ∧ triggered x = v) ↔ allowed v = true :=
  (Core.projection (fun u => allowed u = true) Aligned triggered route_constraints
    (fun u h => ⟨_,realize_routes u h⟩) v).symm

def routeRows := (choices.flatMap fun a => choices.flatMap fun b => choices.flatMap fun c =>
  choices.flatMap fun d => choices.flatMap fun e => choices.flatMap fun f => choices.map fun g =>
  (⟨a,b,c,d,e,f,g⟩ : Routes)).filter allowed

theorem route_count : routeRows.length = 56 ∧
    (routeRows.filter (·.incomplete)).length = 32 ∧
    (routeRows.filter fun v => !v.incomplete).length = 24 := by decide

/-- 第181条只读有无一路，第48条仍强制第185条前段。 -/
theorem folded_routes (a b e f g : Bool) :
    (∃ x, Aligned x ∧ (triggered x).underBoth = a ∧ SH08A.routes x.toCourse = [b,e,f] ∧
      (triggered x).unpurged = g) ↔ (a = true → e = true) := by
  constructor
  · rintro ⟨x,_,rfl,m,_⟩
    rw [(prior_equations x).1] at m
    simp at m
    rw [← m.2.1]
    exact fun h => (Bool.and_eq_true_iff.mp h).2
  · intro h
    let v : Routes := ⟨a,b,false,false,e,f,g⟩
    have hv : allowed v = true := by simp [allowed,v]; grind
    obtain ⟨x,hx,p⟩ := (exact_routes _).mpr hv
    refine ⟨x,hx,by rw [p],?_,by rw [p]⟩
    rw [(prior_equations x).1,p]
    simp [v]

/-- 只审查三组二元关系，不能排除汗不彻、下后亡津胃燥却缺发汗一路的假组合。 -/
theorem no_pair_filter (ab ac bc : Bool → Bool → Prop)
    (keep : ∀ x, Aligned x →
      let v := triggered x
      ab v.incomplete v.fromPurge ∧ ac v.incomplete v.fromSweat ∧ bc v.fromPurge v.fromSweat) :
    ab true true ∧ ac true false ∧ bc true false ∧
    ¬∃ x, Aligned x ∧ (triggered x).incomplete = true ∧ (triggered x).fromPurge = true ∧
      (triggered x).fromSweat = false := by
  have takeOne := (Core.forall_iff (p := triggered) (U := Aligned) (T := fun v => allowed v = true)
    (fun v => (exact_routes v).symm) (fun v => ab v.incomplete v.fromPurge ∧
      ac v.incomplete v.fromSweat ∧ bc v.fromPurge v.fromSweat)).mpr keep
  refine ⟨(takeOne ⟨false,true,true,false,true,false,false⟩ rfl).1,
    (takeOne ⟨false,false,false,false,true,false,false⟩ rfl).2.1,
    (takeOne ⟨false,false,true,false,false,false,false⟩ rfl).2.2,?_⟩
  rintro ⟨x,h,u,v,w⟩
  have p := route_constraints x h
  simp [allowed,u,v,w] at p

/-! 复文核对。三列依次为颈项（否则头项）、明写刺法、原称并病（否则合病）。
底本段号依次为《金匮玉函经》303、653、885，《脉经》885，《千金翼方》4102、4169。 -/
def parallelTexts : List (Bool × Bool × Bool) :=
  [(false,true,true),(false,false,false),(true,true,true),
   (true,false,true),(true,false,false),(true,true,false)]

theorem preserved_texts : ∀ c s n : Bool,
    (c,s,n) ∈ parallelTexts ↔ c = true ∨ s = n := by decide

theorem full_text_pairs (c s n : Bool) :
    (∃ a, (c,s,a) ∈ parallelTexts) ∧ (∃ b, (c,b,n) ∈ parallelTexts) ∧
    (∃ d, (d,s,n) ∈ parallelTexts) := by
  exact ⟨⟨s,(preserved_texts ..).mpr (.inr rfl)⟩,⟨n,(preserved_texts ..).mpr (.inr rfl)⟩,
    ⟨true,(preserved_texts ..).mpr (.inl rfl)⟩⟩

/-- 要求保留同一输入的全部复文时，单值读法的最大定义域。 -/
theorem text_domain (D : Bool → Bool → Prop) :
    (∃ f : Bool → Bool → Bool, ∀ c s n, D c s → (c,s,n) ∈ parallelTexts → f c s = n) ↔
    (∀ c s, D c s → c = false) := by
  constructor
  · rintro ⟨f,h⟩ c s allowed'
    cases c
    · rfl
    · have eq (n : Bool) := h true s n allowed' ((preserved_texts ..).mpr (.inl rfl))
      exact False.elim (Bool.false_ne_true ((eq false).symm.trans (eq true)))
  · intro p
    refine ⟨fun _ s => s,fun c s n h u => ?_⟩
    rcases (preserved_texts ..).mp u with a|a
    · rw [p _ _ h] at a
      contradiction
    · exact a

/-- 接入同一发作。已独立确认太阳为先证，把转属诊定为阳明首诊。
可替换要求：把二阳并病看作至少一度同见。 -/
def Tied (priorOverlap : Bool) (x : History) (h : Course) :=
  Aligned x ∧ x.taiyang = true ∧ x.first = h.first ∧ x.later = h.entry ∧
  (priorOverlap = true → x.two = true → (profile h).overlap = true)

/-- 两种第181条读法共用病历与区间的拼法。附加读法须限制可见七路，
    且由七路构造的病历本身要满足该读法。两端时点仍须在同一次发作上对齐。 -/
private theorem joint_projection (p : Bool) (extra : History → Prop) (limit : Routes → Prop)
    (forward : ∀ x h, Tied p x h → extra x → limit (triggered x))
    (back : ∀ v, allowed v = true → limit v → extra (history v)) :
    Global.ExactProjection (fun z : Routes × View =>
      allowed z.1 = true ∧ legal z.2 = true ∧ z.2.together = false ∧
      (p = true → z.1.underBoth = true → z.2.overlap = true) ∧ limit z.1)
      (fun y : History × Course => Tied p y.1 y.2 ∧ extra y.1)
      (fun y => (triggered y.1,profile y.2)) := by
  apply Core.projection
  · rintro ⟨x,h⟩ ⟨tie,more⟩
    change Tied p x h at tie
    have restriction := forward x h tie more
    obtain ⟨hx,_,a,b,o⟩ := tie
    have t := hx.1
    refine ⟨route_constraints x hx,sound h,?_,fun y z => o y (Bool.and_eq_true_iff.mp z).1,
      restriction⟩
    simp [profile]
    omega
  · rintro ⟨v,w⟩ ⟨a,b,c,d,e⟩
    change w.together = false at c
    obtain ⟨hx,hv⟩ := realize_routes v a
    have hw := realize w b
    refine ⟨(history v,representative w),⟨⟨hx,rfl,?_,rfl,?_⟩,back v a e⟩,Prod.ext hv hw⟩
    · simp [history,representative,c]
    · change p = true → v.underBoth = true → (profile (representative w)).overlap = true
      rw [hw]
      exact d

theorem joint_image (priorOverlap : Bool) (v : Routes) (w : View) :
    (∃ x h, Tied priorOverlap x h ∧ triggered x = v ∧ profile h = w) ↔
    allowed v = true ∧ legal w = true ∧ w.together = false ∧
      (priorOverlap = true → v.underBoth = true → w.overlap = true) := by
  simpa only [Prod.exists,Prod.mk.injEq,and_true] using
    (joint_projection priorOverlap (fun _ => True) (fun _ => True)
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (v,w)).symm

theorem margins :
    (profiles.filter fun v => !v.together).length = 7 ∧
    (profiles.filter fun v => !v.together && v.overlap).length = 6 ∧
    (routeRows.filter (·.underBoth)).length = 16 ∧
    (routeRows.filter fun v => v.fromSweat || v.fromPurge || v.fromUrine ||
       v.incomplete || v.reversal || v.unpurged).length = 55 := by decide

/-- 先见两证，后诊太阳证罢。只把先后和存否作同一病程的试接，不互填其他证候。 -/
theorem earlier_and_later :
    ∃ x h, Tied true x h ∧ (triggered x).underBoth = true ∧
    oldAt h h.entry ∧ newAt h h.entry ∧ ¬oldAt h h.visit ∧ newAt h h.visit ∧
    h.entry < h.visit := by
  let v : Routes := ⟨true,false,false,false,true,false,false⟩
  let w : View := ⟨false,true,false,false,false⟩
  exact ⟨history v,representative w,⟨(realize_routes v rfl).1,rfl,rfl,rfl,fun _ _ => rfl⟩,
    rfl,⟨by decide,by decide⟩,⟨by decide,by decide⟩,fun h => (by decide : ¬2 ≤ 1) h.2,
    ⟨by decide,by decide⟩,by decide +revert⟩

theorem transfer_without_overlap :
    ∃ x h, Tied false x h ∧ (triggered x).underBoth = true ∧
    ¬∃ t, oldAt h t ∧ newAt h t := by
  let v : Routes := ⟨true,false,false,false,true,false,false⟩
  let w : View := ⟨false,false,false,false,false⟩
  obtain ⟨x,h,q,a,b⟩ := (joint_image false v w).mpr
    ⟨rfl,rfl,rfl,by simp⟩
  exact ⟨x,h,q,by rw [a],(single_switch _).mpr (by rw [b])⟩

theorem impossible_switch (x : History) (h : Course)
    (q : Tied true x h) (a : (triggered x).underBoth = true) :
    ∃ t, oldAt h t ∧ newAt h t := by
  have p := q.2.2.2.2 rfl (Bool.and_eq_true_iff.mp a).1
  exact Classical.byContradiction fun no =>
    Bool.false_ne_true (((single_switch h).mp no).symm.trans p)

/-! 伏暑与兼夹。只使用已有的伏暑命名、中焦三焦均受、滞下的完整局部表。 -/
theorem summer_and_mixed :
    WBCore.answers WB01E.paths[3] ["长夏受暑","过夏而发"] = ["伏暑"] ∧
    WBCore.answers WB01E.paths[3] ["过夏而发"] = [] ∧
    WBCore.answers WB01E.paths[3] ["长夏受暑"] = [] ∧
    WBCore.answers WB02K.paths[4] ["湿温内蕴","饮食停滞","气不得运","血不得行"] = ["滞下"] ∧
    WBCore.answers WB02K.paths[4] ["湿温内蕴","气不得运","血不得行"] = [] ∧
    WBCore.answers WB02K.paths[4] ["饮食停滞","气不得运","血不得行"] = [] ∧
    WBCore.answers WB02K.paths[21] ["滞下","本年新受"] = ["易治"] ∧
    WBCore.answers WB02K.paths[22] ["滞下","上年伏暑或酒客积热或老年阳虚积湿"] = ["难治"] := by decide

/-- 在叶氏张案已给的资料上分别补三项。只问本行依据，缺一项不产生反面结论。 -/
def zhang (tongue chest urine : Bool) :=
  WBCore.answers WB02E.paths[8]
    (["暑温或伏暑","三焦均受","潮热呕恶","烦渴自利"] ++
     (if tongue then ["舌灰白"] else []) ++ (if chest then ["胸痞闷"] else []) ++
     (if urine then ["汗出溺短"] else []))

theorem zhang_evidence : ∀ t c u : Bool,
    zhang t c u = if t && c && u then ["杏仁滑石汤"] else [] := by decide

/-- 易治、难治两条分别作为对原因的判断。只讨论第八十六条的两条年度依据。
同一人同次发病，受邪记录可以多于一条。旧暑一支另需已定为伏暑。 -/
def New (year : K → Nat) (date : L → Nat) (fresh : K → L → Prop) (k : K) (l : L) :=
  fresh k l ∧ date l = year k

def Old (year : K → Nat) (date : L → Nat) (latent : K → L → Prop) (k : K) (l : L) :=
  latent k l ∧ date l + 1 = year k

theorem distinct_encounters {year : K → Nat} {date : L → Nat} {fresh latent : K → L → Prop}
    (k : K) (u v : L) (a : New year date fresh k u) (b : Old year date latent k v) :
    u ≠ v := by
  have i := a.2
  have j := b.2
  intro h
  subst v
  omega

/-- 按一诊给一个二值终判，恰须同诊没有两种年度依据。假定两支均指最后结论。 -/
theorem single_prognosis (year : K → Nat) (date : L → Nat) (fresh latent : K → L → Prop) :
    (∃ easy : K → Prop, ∀ k u, (New year date fresh k u → easy k) ∧
      (Old year date latent k u → ¬easy k)) ↔
    ¬∃ k u v, New year date fresh k u ∧ Old year date latent k v := by
  have test := Core.signed (fun z : K × L => New year date fresh z.1 z.2)
    (fun z => Old year date latent z.1 z.2) Prod.fst
  simp only [Prod.forall,forall_and] at test ⊢
  rw [test]
  exact ⟨fun d ⟨k,u,v,n,o⟩ => d k u k v rfl n o,
    fun d k u _ v e n o => d ⟨k,u,v,n,e.symm ▸ o⟩⟩

theorem joint_encounters :
    let year := fun _ : Unit => 2
    let date := fun u : Bool => if u then 2 else 1
    let fresh := fun (_ : Unit) (u : Bool) => u = true
    let latent := fun (_ : Unit) (u : Bool) => u = false
    New year date fresh () true ∧ Old year date latent () false ∧
    (∃ easy : Unit → Bool → Prop, ∀ k u, (New year date fresh k u → easy k u) ∧
      (Old year date latent k u → ¬easy k u)) ∧
    ¬(∃ easy : Unit → Prop, ∀ k u, (New year date fresh k u → easy k) ∧
      (Old year date latent k u → ¬easy k)) := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨fun _ u => u = true,?_⟩,?_⟩
  · exact fun _ _ => ⟨And.left,fun h p => Bool.false_ne_true (h.1.symm.trans p)⟩
  · rw [single_prognosis]
    exact fun no => no ⟨(),true,false,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- 若同次受邪、同一潜伏时点只许一处，两个采用的不同定位不能同立。
两个位置及受邪键由调用方给出，不按原词假定同异。 -/
theorem latent_site (a b one : Bool) (i j : K) (t u : Nat) (l r : L) :
    (∃ x : Trace K L, (a → x i l t) ∧ (b → x j r u) ∧ (one → Single x)) ↔
    (a → b → one → i = j → t = u → l = r) := by
  constructor
  · rintro ⟨x,p,q,h⟩ ha hb ho rfl rfl
    exact h ho i t l r (p ha) (q hb)
  · intro eq
    let x : Trace K L := fun k y v =>
      (a ∧ k = i ∧ y = l ∧ v = t) ∨ (b ∧ k = j ∧ y = r ∧ v = u)
    refine ⟨x,fun p => .inl ⟨p,rfl,rfl,rfl⟩,fun p => .inr ⟨p,rfl,rfl,rfl⟩,?_⟩
    intro ho k v y z p q
    rcases p with ⟨ha,hi,hy,hv⟩|⟨hb,hj,hy,hv⟩ <;>
      rcases q with ⟨ca,ci,hz,cv⟩|⟨cb,cj,hz,cv⟩
    · exact hy.trans hz.symm
    · exact hy.trans ((eq ha cb ho (hi.symm.trans cj) (hv.symm.trans cv)).trans hz.symm)
    · exact hy.trans ((eq ca hb ho (ci.symm.trans hj) (cv.symm.trans hv)).symm.trans hz.symm)
    · exact hy.trans hz.symm

/-- 按联合程序，第181条的亡津、胃燥也是后件。检验这项增强对局部解集的影响。 -/
def Full181 (x : History) := x.taiyang = true →
  (x.sweat || x.purge || x.diuresis) = true → x.fluidLoss = true ∧ x.dry = true

theorem full_routes (p : Bool) (v : Routes) (w : View) :
    (∃ x h, Tied p x h ∧ Full181 x ∧ triggered x = v ∧ profile h = w) ↔
    allowed v = true ∧ legal w = true ∧ w.together = false ∧
      (p = true → v.underBoth = true → w.overlap = true) ∧
      (v.incomplete = true → v.fromSweat = true) := by
  suffices forward : ∀ x h, Tied p x h → Full181 x →
      (triggered x).incomplete = true → (triggered x).fromSweat = true by
    simpa only [Prod.exists,Prod.mk.injEq,and_assoc] using
      (joint_projection p Full181 (fun u => u.incomplete = true → u.fromSweat = true)
        forward (by intro u _ e; simp [Full181,history]; grind) (v,w)).symm
  intro x h hx f t
  have y := hx.2.1
  simp [triggered] at t
  have z := t.1.2
  have e := f y (by simp [z])
  simp [triggered,y,z,e]

theorem full_count :
    let rows := routeRows.filter fun v => !v.incomplete || v.fromSweat
    rows.length = 48 ∧ (rows.filter (·.underBoth)).length = 12 ∧
    (rows.filter fun v => v.fromSweat || v.fromPurge || v.fromUrine ||
       v.incomplete || v.reversal || v.unpurged).length = 47 := by decide

end MedicalHarness.Unified.Coexistence
