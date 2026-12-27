import MedicalHarness.Unified.Core
import MedicalHarness.Studies.LS71
import MedicalHarness.Studies.LSMore
import MedicalHarness.Studies.NJ53
import MedicalHarness.Studies.LS42
import MedicalHarness.Studies.SW21
import MedicalHarness.Studies.SW42
import MedicalHarness.Studies.SWMore74B
import MedicalHarness.Studies.JG01A

/-! 相胜方向的跨篇检验与可识别性。原典的有向关系和试设的二值动力学分别检验。 -/
namespace MedicalHarness.Unified.Mechanism
open MedicalHarness.Studies
open MedicalHarness.Studies.SWCore

section Identification

variable {P U Y Q : Type}

/-- 参数在整个观测安排中固定。Y 可取联合轨迹，允许同一安排有多个结果。 -/
def same (R : P → U → Y → Prop) (p q : P) :=
  ∀ u y, R p u y ↔ R q u y

def indistinguishable (R : P → U → Y → Prop) : Setoid P where
  r := same R
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h u y => (h u y).symm,
    fun h k u y => (h u y).trans (k u y)⟩

/-- 能从全部轨迹集恢复的量恰好是观察等价类上的函数。 -/
theorem identifiable_iff (R : P → U → Y → Prop) (f : P → Q) :
    (∀ p q, same R p q → f p = f q) ↔
    ∃ g : Quotient (indistinguishable R) → Q, ∀ p, g (Quotient.mk _ p) = f p := by
  constructor
  · intro h
    exact ⟨Quotient.lift f (fun {p q} => h p q),fun _ => rfl⟩
  · rintro ⟨g,h⟩ p q he
    rw [← h p, ← h q]
    exact congrArg g (Quotient.sound he)

end Identification

/-- 生序中的五个位置。五脏、五时和气候各有自己的投影，位置相同不授权互换。 -/
abbrev Site := Fin 5
def ring : List Site := [0,1,2,3,4]
def organ (i : Site) := ["肝","心","脾","肺","肾"][i.val]?.getD ""
def season (i : Site) := ["春","夏","长夏","秋","冬"][i.val]?.getD ""
def advance (d i : Site) := i + d
def threat (d i : Site) := i - d

theorem direction : ∀ d i j : Site, advance d i = j ↔ threat d j = i := by decide

theorem basis :
    (∀ i, i ∈ ring) ∧ (ring.map organ).Nodup ∧ (ring.map season).Nodup ∧
    (∀ i, NJ53.overcomes.lookup (organ i) = some (organ (advance 2 i))) ∧
    (∀ i, NJ53.nourishes.lookup (organ i) = some (organ (advance 1 i))) ∧
    ring.map (fun i => (season i, season (advance 2 i))) =
      [("春","长夏"),("夏","秋"),("长夏","冬"),("秋","春"),("冬","夏")] := by decide

/-- 任意函数若保留相胜表的全部边，在五个位置上都已唯一。不必先假设它是平移。 -/
theorem no_unseen_edges (f : Site → Site) :
    (∀ i, NJ53.overcomes.lookup (organ i) = some (organ (f i))) ↔ f = advance 2 := by
  constructor
  · intro h
    funext i
    have inj : ∀ x y : Site, organ x = organ y → x = y := by decide
    exact inj _ _ (Option.some.inj ((h i).symm.trans (basis.2.2.2.1 i)))
  · rintro rfl
    exact basis.2.2.2.1

/-- 从《风论》提取已有时日配属。不将受邪的动词或风病结论转给积病。 -/
def calendar (i : Site) :=
  (((SW42.rules.find? fun r => r.gives == ⟨.title,organ i ++ "风"⟩).bind
    fun r => r.needs.find? fun f => f.axis == .time).map Fact.label).getD ""

/-- 同一位移用于在先的来传、当传及受者当令。只和五积表核对这四列。 -/
def blockedRow (d i : Site) :=
  [organ (threat d i), organ i, organ (advance d i), calendar (advance d i)]

def blockedTest (d : Site) :=
  ring.map (blockedRow d) == NJ53.entries.map (fun r => r.take 3 ++ [r.getLast?.getD ""])

/-- 只检验不愈后所述的甚季。没有把不愈补给任何患者。 -/
def seasonTest (d : Site) :=
  ring.map (fun i => season (threat d i)) == ["秋","冬","春","夏","长夏"]

/-- 六种司天及淫胜明列为输入，热、火投到同位，仍保留两组不同的前件。 -/
def skies : List (String × String × Site) :=
  [("厥阴","风",0),("少阴","热",1),("太阴","湿",2),
   ("少阳","火",1),("阳明","燥",3),("太阳","寒",4)]

def weather (name qi : String) : List Fact :=
  [⟨.subject,name⟩,⟨.context,"司天"⟩,⟨.context,qi ++ "淫所胜"⟩]

def roots (name qi : String) :=
  ((run SWMore74B.diseaseRules (weather name qi)).filter fun f => f.axis == .relation).map Fact.label

def skyTest (d : Site) :=
  skies.all fun (name,qi,i) => roots name qi == ["病本" ++ organ (advance d i)]

/-- 三表各自检验，不合并为总分。固定同一个参数，另四个位移各自不能通过。 -/
theorem held_out :
    (∀ d, blockedTest d = true ↔ d = 2) ∧
    (∀ d, seasonTest d = true ↔ d = 2) ∧
    (∀ d, skyTest d = true ↔ d = 2) := by decide

theorem shared_parameter :
    ∃ d, (∀ i, NJ53.overcomes.lookup (organ i) = some (organ (advance d i))) ∧
      blockedTest d ∧ seasonTest d ∧ skyTest d :=
  ⟨2,basis.2.2.2.1,held_out.1 2 |>.mpr rfl,held_out.2.1 2 |>.mpr rfl,
    held_out.2.2 2 |>.mpr rfl⟩

theorem distinct_contexts :
    roots "少阴" "热" = roots "少阳" "火" ∧ roots "少阴" "热" = ["病本肺"] ∧
    roots "少阴" "火" = [] ∧ roots "少阳" "热" = [] ∧
    (⟨.effect,"皮肤痛"⟩ : Fact) ∈ run SWMore74B.diseaseRules (weather "少阴" "热") ∧
    (⟨.effect,"皮肤痛"⟩ : Fact) ∉ run SWMore74B.diseaseRules (weather "少阳" "火") := by decide

/-- 不以日内近称替换时令。按《灵枢》四段原称逐字与《素问》五项比对。 -/
def hourly (i : Site) :=
  (SW21.rules.filter fun r => r.gives == ⟨.expected,"甚"⟩ &&
    r.needs.contains ⟨.subject,organ i ++ "病"⟩).map fun r =>
      (r.needs.find? fun f => f.axis == .time).map Fact.label

def clock (i : Site) :=
  (LS42.phases.find? fun r => r.2.1 == season (threat 2 i)).map Prod.fst

theorem clock_limits :
    ring.map clock = [some "日入", some "夜半", some "朝", some "日中", none] ∧
    ring.map hourly = [[some "下晡"],[some "夜半"],[some "日出"],[some "日中"],[some "四季"]] ∧
    ring.filter (fun i => hourly i == [clock i]) = [1,3] ∧
    (∀ i : Site, advance 2 i ≠ i) := by decide

/-- 把“所胜时起”与“自得其位而起”强作唯一同一时相，任何一个脏都不行。 -/
theorem incompatible_rise (i : Site) (t : Site) (a : t = advance 2 i) (b : t = i) :
    False := clock_limits.2.2.2 i (a.symm.trans b)

/-- 五脏起病后第一站，保留胃、膂膀胱这两个模型外部位。 -/
def firstVisits := (LS42.routes.filter (fun r => r.start != "胃" && r.start != "膀胱")).map
  (fun r => (if r.start == "腎" then "肾" else r.start, r.visits.head?.map Prod.snd))

theorem overextension :
    firstVisits = [("心",some "肺"),("肺",some "肝"),("肝",some "脾"),
      ("脾",some "胃"),("肾",some "膂膀胱")] ∧
    ring.filter (fun i => firstVisits.contains (organ i,some (organ (advance 2 i)))) = [0,1,3] ∧
    (∀ i, organ i ≠ "胃" ∧ organ i ≠ "膂膀胱") := by decide

/-! 第二层是可被反驳的强试设。以两端相对强弱为信号，一步只表示有序更新。
不从“脾能伤肾”推出肾气已弱。没有另行给定这些前提时，前面的文献判定不受影响。 -/
abbrev Signal := Site → Bool

def flow (d : Site) (x : Signal) : Nat → Signal
  | 0 => x
  | n+1 => fun i => !(flow d x n (threat d i))

theorem step (d i : Site) (x : Signal) (n : Nat) :
    flow d x (n+1) (advance d i) = !(flow d x n i) := by
  simp only [flow,(direction d i _).mp rfl]

/-- 对初态和时长不加上界。任意满足递推式的完整轨迹都由此构造唯一给出。 -/
theorem trajectory_iff (d : Site) (x : Signal) (h : Nat → Signal) :
    (h 0 = x ∧ ∀ n i, h (n+1) (advance d i) = !(h n i)) ↔ h = flow d x := by
  constructor
  · rintro ⟨a,b⟩
    funext n
    induction n with
    | zero => exact a
    | succ n ih =>
      funext j
      have eq := b n (threat d j)
      rw [(direction d _ j).mpr rfl,ih] at eq
      exact eq
  · rintro rfl
    exact ⟨rfl,fun n i => step d i x n⟩

/-- 每一步只取一个初值。源位按五取余，翻转另按二取余，适用于任意步数。 -/
theorem flow_at (d : Site) (x : Signal) (n : Nat) (i : Site) :
    flow d x n i = (x (i - d * Fin.ofNat 5 n) ^^ (n % 2 == 1)) := by
  induction n generalizing i with
  | zero =>
    change x i = (x (i - d * 0) ^^ false)
    rw [Bool.xor_false]
    exact congrArg x ((by decide : ∀ i d : Site, i = i - d * 0) i d)
  | succ n ih =>
    have turn : Fin.ofNat 5 (n+1) = Fin.ofNat 5 n + 1 := (Fin.ofNat_add n (1 : Site)).symm
    have back : ∀ i d t : Site, i - d*(t+1) = threat d i - d*t := by decide
    have flip : ((n+1)%2 == 1) = !(n%2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    simp only [flow,ih,turn,back,flip,Bool.xor_not]

theorem after_five (d : Site) (x : Signal) (n : Nat) (i : Site) :
    flow d x (n+5) i = !(flow d x n i) := by
  have round : ∀ a j, threat a (threat a (threat a (threat a (threat a j)))) = j := by decide
  simp only [flow, Bool.not_not, round]

theorem after_ten (d : Site) (x : Signal) (n : Nat) :
    flow d x (n+10) = flow d x n := by
  funext i
  rw [show n + 10 = n + 5 + 5 from rfl, after_five, after_five, Bool.not_not]

theorem no_simultaneous (d : Site) (x : Signal) :
    ¬ (∀ i, x (advance d i) = !(x i)) := by
  intro h
  have c := (trajectory_iff d x (fun _ => x)).mp ⟨rfl,fun _ => h⟩
  have eq := after_five d x 0 0
  rw [← c] at eq
  cases hx : x 0 <;> simp [hx] at eq

/-- 《金匮》五段的局部投影。水不行、金气不行与其所在状态同取低值是附加假设。 -/
def projected (x : Signal) :=
  let h := flow 2 x
  JG01A.Sequence (h 0 4 = false) (h 0 4 = false) (h 1 1 = true)
    (h 2 3 = false) (h 2 3 = false) (h 3 0 = true)

theorem sequence_valid (x : Signal) : projected x := by
  have a : flow 2 x 1 1 = !(flow 2 x 0 4) := step 2 4 x 0
  have b : flow 2 x 2 3 = !(flow 2 x 1 1) := step 2 1 x 1
  have c : flow 2 x 3 0 = !(flow 2 x 2 3) := step 2 3 x 2
  exact ⟨id, fun h => by rw [a,h]; rfl, fun h => by rw [b,h]; rfl,
    id, fun h => by rw [c,h]; rfl⟩

theorem liver_after_kidney (x : Signal) (weak : x 4 = false) :
    flow 2 x 3 0 = true := JG01A.from_kidney (sequence_valid x) weak

theorem projection_strict :
    JG01A.Sequence False True True True True True ∧
    ¬ ∃ x : Signal, x 4 ≠ false ∧ flow 2 x 0 4 = false :=
  ⟨⟨False.elim,id,id,id,id⟩, fun ⟨_,h,k⟩ => h k⟩

/-- 除零以外的四个位移在五位循环上均可逆。以 p 为观察点，给第二条路线重排初态。 -/
def inverse (d : Site) : Site := d*d*d
def align (d e p j : Site) := p + (j - p) * d * inverse e

theorem centre : ∀ d e p, align d e p p = p := by decide

set_option maxHeartbeats 1000000 in
theorem intertwine : ∀ d e p j, e ≠ 0 →
    align d e p (threat e j) = threat d (align d e p j) := by decide

theorem matched (d e p : Site) (he : e ≠ 0) (x : Signal) (n : Nat) (j : Site) :
    flow e (x ∘ align d e p) n j = flow d x n (align d e p j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [flow,ih,intertwine d e p j he]

/-- 同一读数可由多个观察时点取得。只要每个读数都有仅在该处不同的一对，
    所选时点就必须覆盖所有读数。这项判断不要求时间域有限。 -/
theorem sampled_iff {X I J : Type} (read : X → J → Bool) (slot : I → J) (w : I → Prop)
    (inj : Function.Injective read)
    (essential : ∀ j, ∃ x y, x ≠ y ∧ ∀ k, k ≠ j → read x k = read y k) :
    (∀ x y, (∀ i, w i → read x (slot i) = read y (slot i)) → x = y) ↔
      ∀ j, ∃ i, w i ∧ slot i = j := by
  have criterion := Core.least (fun _ : X => True) (fun _ => ()) id
    (Y := fun _ : J => Bool) (fun j x => read x j) (fun _ => True) (Core.image w slot)
    (fun _ _ _ _ _ e => inj (funext fun j => e j trivial)) (by
      intro j _
      obtain ⟨x,y,n,e⟩ := essential j
      exact ⟨x,y,trivial,trivial,rfl,n,e⟩)
  constructor
  · intro h j
    exact criterion.mp (fun x y _ _ _ e => h x y fun i hi => e _ ⟨i,hi,rfl⟩) j trivial
  · intro h x y e
    apply criterion.mpr (fun j _ => h j) x y trivial trivial rfl
    rintro _ ⟨i,hi,rfl⟩
    exact e i hi

theorem signal_iff {I : Type} (slot : I → Site) (w : I → Prop) :
    (∀ x y : Signal, (∀ i, w i → x (slot i) = y (slot i)) → x = y) ↔
      ∀ j, ∃ i, w i ∧ slot i = j := by
  refine sampled_iff id slot w (fun _ _ h => h) fun j =>
    ⟨fun k => decide (k = j),fun _ => false,?_,fun k ne => decide_eq_false ne⟩
  exact fun eq => (by simp : decide (j = j) ≠ false) (congrFun eq j)

theorem one_site_unique (d p : Site) (hd : d ≠ 0) (x y : Signal)
    (agree : ∀ n, n < 5 → flow d x n p = flow d y n p) : x = y := by
  have cover : ∀ a i j : Site, a ≠ 0 → ∃ t : Site, i-a*t = j := by decide
  refine (signal_iff (fun t : Site => p - d*t) (fun _ => True)).mpr
    (fun i => by obtain ⟨t,e⟩ := cover d p i hd; exact ⟨t,trivial,e⟩) x y ?_
  intro t _
  have eq := agree t.val t.isLt
  rwa [flow_at,flow_at,Fin.ofNat_val_eq_self,Bool.xor_left_inj] at eq

theorem one_site_class (d e p : Site) (he : e ≠ 0) (x y : Signal) :
    (∀ n, flow d x n p = flow e y n p) ↔ y = x ∘ align d e p := by
  have m : ∀ n, flow d x n p = flow e (x ∘ align d e p) n p := fun n => by
    rw [matched d e p he,centre]
  constructor
  · intro h
    exact one_site_unique e p he y _ (fun n _ => (h n).symm.trans (m n))
  · rintro rfl
    exact m

def observations (d : Site) (w : Site → Prop) (z : Nat → Signal) :=
  ∃ x, ∀ i, w i → ∀ n, z n i = flow d x n i

theorem one_site_equivalent (d e p : Site) (he : e ≠ 0) (z : Nat → Signal)
    (h : observations d (· = p) z) : observations e (· = p) z := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x ∘ align d e p,?_⟩
  rintro _ rfl n
  exact (hx _ rfl n).trans ((one_site_class d e _ he x _).mpr rfl n)

set_option maxHeartbeats 1000000 in
theorem off_centre : ∀ d e p q, e ≠ 0 → d ≠ e → p ≠ q → align d e p q ≠ q := by decide

/-- 两处分开读，至少有一条完整记录只容许第一种方向。 -/
theorem two_sites_separate (d e p q : Site) (he : e ≠ 0) (hd : d ≠ e) (hp : p ≠ q) :
    ∃ z, observations d (fun i => i = p ∨ i = q) z ∧
      ¬ observations e (fun i => i = p ∨ i = q) z := by
  let x : Signal := fun i => decide (i = q)
  refine ⟨flow d x, ⟨x, fun _ _ _ => rfl⟩, ?_⟩
  rintro ⟨y,hy⟩
  have h := (one_site_class d e p he x y).mp (hy p (.inl rfl))
  have bad := hy q (.inr rfl) 0
  simp [flow, h, x,off_centre d e p q he hd hp] at bad

/-- 同一位置、同一初态下的定点扰动。只有被选位置的信号反转。 -/
def flipAt (x : Signal) (p : Site) : Signal := fun j => if j = p then !x j else x j

def position (d p : Site) : Nat → Site
  | 0 => p
  | n+1 => advance d (position d p n)

theorem disturbance (d p : Site) (x : Signal) (n : Nat) (i : Site) :
    flow d (flipAt x p) n i ≠ flow d x n i ↔ i = position d p n := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = p
    · subst i
      simp [flow,flipAt,position]
    · simp [flow,flipAt,position,h]
  | succ n ih =>
    have cancel : ∀ a b : Bool, (!a) ≠ (!b) ↔ a ≠ b := by decide
    simp only [flow,cancel,ih,position]
    exact (direction d _ _).symm.trans eq_comm

theorem first_split (d e p : Site) (h : d ≠ e) (x : Signal) :
    (flow d (flipAt x p) 0 = flow e (flipAt x p) 0) ∧
    (flow d (flipAt x p) 1 (advance d p) ≠ flow d x 1 (advance d p)) ∧
    (flow e (flipAt x p) 1 (advance d p) = flow e x 1 (advance d p)) := by
  refine ⟨rfl,(disturbance d p x 1 _).mpr rfl,?_⟩
  have cancel : ∀ a b i, advance a i = advance b i → a = b := by decide
  exact Classical.byContradiction fun ne => h (cancel _ _ p ((disturbance e p x 1 _).mp ne))

theorem uniform_uninformative (d e : Site) (c : Bool) (n : Nat) (i j : Site) :
    flow d (fun _ => c) n i = flow e (fun _ => c) n j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [flow,ih (threat d i) (threat e j)]

/-- 任意周期的全时观察。有限等待 k 在 t=k 首次转换，none 表示本段始终不通。
只比较相同目标相位保持的区间，未记时长另由可选参数集合表示。 -/
def delayed (lag : Option Nat) (t : Nat) : Prop :=
  ∀ k, lag = some k → t < k

def transition (towardYin : Bool) (lag : Option Nat) (t : Nat) :=
  (towardYin = true ∧ delayed lag t, towardYin = false ∧ delayed lag t)

theorem direction_tests (k : Nat) (t : Nat) :
    transition true none t = (True,False) ∧ transition false none t = (False,True) ∧
    transition true (some k) t = (t < k, False) ∧
    transition false (some k) t = (False, t < k) := by
  simp [transition,delayed]

/-- 在本段模型中，留阳且不得入阴才触发此项解释。另因可使同一所见成立。 -/
theorem wake_projection (guest stays other : Prop) (lag : Option Nat) (t : Nat)
    (h : guest → stays ∧ delayed lag t) :
    LS71.Wake guest stays (delayed lag t) (delayed lag t)
      ((transition true lag t).1 ∨ other) :=
  ⟨h,id,fun p => .inl ⟨rfl,p⟩⟩

theorem origin_not_identified :
    LS71.Wake True True True True True ∧ LS71.Wake False False False False True :=
  ⟨LS71.night.1,by simp [LS71.Wake]⟩

theorem indistinct_prefix (k : Nat) :
    (∀ t, t < k → transition true (some k) t = transition true none t) ∧
    transition true (some k) k ≠ transition true none k := by
  constructor
  · intro t lt
    simp [transition, delayed, lt]
  · simp [transition,delayed]

theorem delay_identifiable (a b : Option Nat) :
    (∀ t, (transition true a t).1 ↔ (transition true b t).1) ↔ a = b := by
  refine ⟨fun h => ?_, by rintro rfl; exact fun _ => Iff.rfl⟩
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n => have h' := h n; simp [transition,delayed] at h'
  | some m =>
    cases b with
    | none => have h' := h m; simp [transition,delayed] at h'
    | some n =>
      have hm := h m
      have hn := h n
      simp [transition,delayed] at hm hn
      exact congrArg some (Nat.le_antisymm hn hm)

/-- 即使能看全轨迹，只要另一病因不受限制，也无法用目不瞑孤证通阻。 -/
theorem unrestricted_other (a b : Option Nat) :
    ∃ c d : Nat → Prop, ∀ t, ((transition true a t).1 ∨ c t) ↔
      ((transition true b t).1 ∨ d t) :=
  ⟨fun t => (transition true b t).1,fun t => (transition true a t).1,fun _ => or_comm⟩

/-- 撤去任一条同步反向边，三低两高的轮换满足其余四条。
以下极小性只针对五个同步等式，保留五个位置和二值域。 -/
def cut (p : Site) : Signal := fun i => decide (3 ≤ (i-p).val)

theorem minimal_cycle :
    ∀ p i, cut p (advance 2 i) = !(cut p i) ↔ i ≠ p := by decide

theorem feasible_edges (w : Site → Prop) :
    (∃ x : Signal, ∀ i, w i → x (advance 2 i) = !(x i)) ↔ ∃ p, ¬w p := by
  constructor
  · rintro ⟨x,h⟩
    exact Classical.byContradiction fun n => no_simultaneous 2 x fun i =>
      h i (Classical.byContradiction fun a => n ⟨i,a⟩)
  · rintro ⟨p,h⟩
    exact ⟨cut p,fun i hi => (minimal_cycle p i).mpr fun eq => h (eq ▸ hi)⟩

theorem sensor_criterion (d e : Site) (hd : d ≠ 0) (he : e ≠ 0) (w : Site → Prop) :
    (∀ z, observations d w z ↔ observations e w z) ↔
      d = e ∨ ∀ i j, w i → w j → i = j := by
  constructor
  · intro h
    by_cases hh : d = e
    · exact .inl hh
    refine .inr (fun i j hi hj => Classical.byContradiction fun ne => ?_)
    obtain ⟨z,⟨x,hx⟩,no⟩ := two_sites_separate d e i j he hh ne
    obtain ⟨y,hy⟩ := (h (flow d x)).mp ⟨x,fun _ _ _ => rfl⟩
    apply no
    refine ⟨y,fun k hk n => (hx k hk n).trans (hy k ?_ n)⟩
    rcases hk with rfl | rfl <;> assumption
  · rintro (rfl | singleton) z
    · exact Iff.rfl
    have transfer (a b : Site) (hb : b ≠ 0) (h : observations a w z) :
        observations b w z := by
      obtain ⟨x,hx⟩ := h
      by_cases hit : ∃ p, w p
      · obtain ⟨p,hp⟩ := hit
        obtain ⟨y,hy⟩ := one_site_equivalent a b p hb z
          ⟨x,fun i h => hx i (h.symm ▸ hp)⟩
        exact ⟨y,fun i hi => hy i (singleton i p hi hp)⟩
      · exact ⟨x,fun i hi => False.elim (hit ⟨i,hi⟩)⟩
    exact ⟨transfer d e he,transfer e d hd⟩

/-- 两条局部判断的正向对照。空答案仅表示本表未推出。 -/
theorem eye_table :
    LSMore.answers LSMore.vision ["卫气","留阳不得入阴"] = [("所述","目不瞑")] ∧
    LSMore.answers LSMore.vision ["卫气","留阴不得入阳"] = [("所述","目闭")] ∧
    LSMore.answers LSMore.vision ["卫气"] = [] := by decide

/-- 阴阳目标相位相反时，输出仍取各自的原称。 -/
theorem eye_correspondence (towardYin : Bool) (t : Nat) :
    let input := if towardYin then "留阳不得入阴" else "留阴不得入阳"
    let out := LSMore.answers LSMore.vision ["卫气",input]
    (("所述","目不瞑") ∈ out ↔ (transition towardYin none t).1) ∧
    (("所述","目闭") ∈ out ↔ (transition towardYin none t).2) := by
  cases towardYin <;> simp [eye_table.1,eye_table.2.1,transition,delayed]

/-- 观察时段不拘连续。两个有限等待有不同结果，当且仅当至少取到一个夹在其间的时点。 -/
theorem distinguishes (a b : Nat) (h : a < b) (w : Nat → Prop) :
    (∃ t, w t ∧ ¬ ((transition true (some a) t).1 ↔ (transition true (some b) t).1)) ↔
      ∃ t, w t ∧ a ≤ t ∧ t < b := by
  apply exists_congr
  intro t
  simp only [transition,delayed,Option.some.injEq,forall_eq',true_and]
  constructor
  · rintro ⟨hw,ne⟩
    by_cases ha : t < a
    · exact False.elim (ne ⟨fun _ => Nat.lt_trans ha h,fun _ => ha⟩)
    · exact ⟨hw,Nat.le_of_not_lt ha,Classical.byContradiction fun hb =>
        ne ⟨fun ha' => False.elim (ha ha'),fun hb' => False.elim (hb hb')⟩⟩
  · rintro ⟨hw,ha,hb⟩
    exact ⟨hw,fun eq => Nat.not_lt_of_ge ha (eq.mpr hb)⟩

theorem calendar_check :
    ring.map calendar = ["春甲乙","夏丙丁","季夏戊己","秋庚辛","冬壬癸"] := by decide

/-- 只公开心传肺的一边，暂时遮去五积时日。没有跨表同一约束时，另一位移仍可任选。 -/
theorem calendar_gain :
    (∀ a b : Site, advance a 1 = 3 →
      (calendar (advance b 0) = "季夏戊己" ↔ b = a)) ∧
    (advance 2 1 = 3 ∧ calendar (advance 1 0) = "夏丙丁") ∧
    (advance 2 1 = 3 ∧ calendar (advance 2 0) = "季夏戊己") := by decide

end MedicalHarness.Unified.Mechanism
