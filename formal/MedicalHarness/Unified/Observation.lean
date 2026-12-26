import MedicalHarness.Global.Coverage
import MedicalHarness.Global.Interpretation.Classification
import MedicalHarness.Studies.JG10
import MedicalHarness.Studies.JG13
import MedicalHarness.Studies.JG16
import MedicalHarness.Studies.SH06B

/-! 同一记录的所有解释、联合答案与极小补证。记录误差在整份记录上约束。
复用旧的外延、肯否、事件和极小覆盖定义。补证只做投影，不改变原有试验。 -/
namespace MedicalHarness.Unified.Observation
open MedicalHarness.Global MedicalHarness.Global.Joint
open MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Studies

variable {X C A I : Type} {Y : I → Type}

/-- X 遍历允许的模型、患者状态和整份可出具的记录。多种记录共用一个状态时仍各占一行。
    code 是原有资料，read 是候选记录，answer 可以是全部判断组成的函数。 -/
structure Trial (X C A : Type) {I : Type} (Y : I → Type) where
  code : X → C
  read : X → (i : I) → Y i
  answer : X → A

namespace Trial
variable (t : Trial X C A Y)

def key (w : I → Prop) (x : X) : C × ((i : Subtype w) → Y i.val) :=
  (t.code x, fun i => t.read x i.val)

def Same (w : I → Prop) (x y : X) :=
  t.code x = t.code y ∧ ∀ i, w i → t.read x i = t.read y i

theorem key_eq (w : I → Prop) (x y : X) :
    t.key w x = t.key w y ↔ t.Same w x y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, fun i hi => congrFun (congrArg Prod.snd h) ⟨i,hi⟩⟩
  · rintro ⟨a,b⟩
    exact Prod.ext a (funext fun i => b _ i.property)

def Answers (w : I → Prop) (k : C × ((i : Subtype w) → Y i.val)) (a : A) :=
  ∃ x, t.key w x = k ∧ t.answer x = a

def Sufficient (w : I → Prop) :=
  ∀ x y, t.Same w x y → t.answer x = t.answer y

/-- 只在实际可出的记录上定义读出函数，不给空纤维编造答案。 -/
theorem decoder_iff (w : I → Prop) :
    t.Sufficient w ↔ ∃ f : {k // ∃ x, t.key w x = k} → A,
      ∀ x, f ⟨t.key w x, x, rfl⟩ = t.answer x := by
  constructor
  · intro ok
    refine ⟨fun k => t.answer (Classical.choose k.property), fun x => ?_⟩
    exact ok _ x ((t.key_eq w _ x).mp (Classical.choose_spec (show ∃ y, t.key w y = t.key w x from ⟨x,rfl⟩)))
  · rintro ⟨f,h⟩ x y same
    rw [←h x, ←h y]
    exact congrArg f (Subtype.ext ((t.key_eq w x y).mpr same))

theorem unique_iff (w : I → Prop) :
    t.Sufficient w ↔ ∀ k a b, t.Answers w k a → t.Answers w k b → a = b := by
  constructor
  · rintro h k _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact h x y ((t.key_eq w x y).mp (hx.trans hy.symm))
  · intro h x y same
    exact h _ _ _ ⟨x,rfl,rfl⟩ ⟨y,((t.key_eq w x y).mpr same).symm,rfl⟩

/-- 不同答案的每一对完整记录都须击中。即便两记录来自不同解释也一样。 -/
theorem hits_iff (w : I → Prop) :
    t.Sufficient w ↔ ∀ x y, t.code x = t.code y → t.answer x ≠ t.answer y →
      ∃ i, w i ∧ t.read x i ≠ t.read y i := by
  constructor
  · intro h x y c d
    exact Classical.byContradiction fun n => d (h x y ⟨c,fun i hi =>
      Classical.byContradiction fun ne => n ⟨i,hi,ne⟩⟩)
  · intro h x y same
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,hi,d⟩ := h x y same.1 ne
    exact d (same.2 i hi)

theorem upward (v w : I → Prop) (sub : Within v w) (h : t.Sufficient v) :
    t.Sufficient w :=
  fun x y e => h x y ⟨e.1,fun i hi => e.2 i (sub i hi)⟩

abbrev Minimal (w : I → Prop) := MinimalBad t.Sufficient w

/-- 每个入选项都有一对解释，仅它能在本组内分开该对。 -/
theorem private_pair_iff (w : I → Prop) :
    t.Minimal w ↔ t.Sufficient w ∧ ∀ i, w i → ∃ x y,
      t.Same (fun j => w j ∧ j ≠ i) x y ∧ t.read x i ≠ t.read y i ∧ t.answer x ≠ t.answer y := by
  constructor
  · rintro ⟨h,m⟩
    refine ⟨h, fun i hi => ?_⟩
    apply Classical.byContradiction
    intro n
    apply m i hi
    intro x y e
    apply Classical.byContradiction
    intro d
    apply n
    refine ⟨x,y,e,fun eq => d (h x y ⟨e.1,?_⟩),d⟩
    intro j hj
    by_cases same : j = i
    · exact same ▸ eq
    exact e.2 j ⟨hj,same⟩
  · rintro ⟨h,p⟩
    refine ⟨h, fun i hi ok => ?_⟩
    obtain ⟨x,y,same,_,d⟩ := p i hi
    exact d (ok x y same)

/-- 任意有限菜单有完全的极小组覆盖。用待查表递减，不要求模型或误差值有限。 -/
theorem finite_cover (menu : List I) (w : I → Prop)
    (bound : ∀ i, w i → i ∈ menu) :
    t.Sufficient w ↔ Covered t.Minimal w := by
  refine ⟨fun hw => ?_,fun ⟨v,m,s⟩ => t.upward v w s m.1⟩
  suffices ∀ rest : List I, ∀ u, Within u w → t.Sufficient u →
      (∀ i, u i → i ∉ rest → ¬t.Sufficient (fun j => u j ∧ j ≠ i)) →
      Covered t.Minimal w from
    this menu w (fun _ => id) hw (fun i hi n => (n (bound i hi)).elim)
  intro rest
  induction rest with
  | nil =>
    intro u sub ok fixed
    exact ⟨u,⟨ok,fun i hi => fixed i hi (by simp)⟩,sub⟩
  | cons i rest ih =>
    intro u sub ok fixed
    by_cases can : t.Sufficient (fun j => u j ∧ j ≠ i)
    · refine ih _ (fun j hj => sub j hj.1) can ?_
      intro j hj no smaller
      exact fixed j hj.1 (by simp [hj.2,no])
        (t.upward _ _ (fun _ hk => ⟨hk.1.1,hk.2⟩) smaller)
    · refine ih u sub ok ?_
      intro j hj no
      by_cases e : j = i
      · exact e ▸ can
      exact fixed j hj (by simp [e,no])

end Trial

/-- 用联合关系生成所有行。记录值可用 Option 表示缺记。 -/
def observe {M : Type} {S : M → Type}
    (permit : (m : M) → S m → ((i : I) → Y i) → Prop)
    (c : (m : M) → S m → C) (q : (m : M) → S m → A) :
    Trial ((m : M) × (s : S m) × {r // permit m s r}) C A Y where
  code x := c x.1 x.2.1
  read x := x.2.2.val
  answer x := q x.1 x.2.1

theorem shared_record_iff {M : Type} {S : M → Type}
    (permit : (m : M) → S m → ((i : I) → Y i) → Prop)
    (c : (m : M) → S m → C) (q : (m : M) → S m → A) (w : I → Prop) :
    (observe permit c q).Sufficient w ↔
    ∀ m n s u, c m s = c n u →
      (∃ r r', permit m s r ∧ permit n u r' ∧ ∀ i, w i → r i = r' i) →
      q m s = q n u := by
  constructor
  · rintro h m n s u e ⟨r,r',a,b,same⟩
    exact h ⟨m,s,r,a⟩ ⟨n,u,r',b⟩ ⟨e,same⟩
  · rintro h ⟨m,s,r,a⟩ ⟨n,u,r',b⟩ ⟨e,same⟩
    exact h m n s u e ⟨r,r',a,b,same⟩

/-- 若所有状态都可能一次全漏，任何选项都补不出原资料尚不能决定的答案。 -/
theorem missing_limit {M : Type} {S : M → Type}
    (permit : (m : M) → S m → (I → Option Bool) → Prop)
    (absent : ∀ m s, permit m s (fun _ => none))
    (c : (m : M) → S m → C) (q : (m : M) → S m → A) (w : I → Prop) :
    (observe permit c q).Sufficient w ↔ ∀ m n s u, c m s = c n u → q m s = q n u := by
  rw [shared_record_iff]
  exact ⟨fun h m n s u e => h m n s u e ⟨_,_,absent m s,absent n u,fun _ _ => rfl⟩,
    fun h m n s u e _ => h m n s u e⟩

/-- 两个误差相关的读数。两个通道分别都可能读到任意值，合读却能排除歧义。
    两种解释的差别是是否反转第二通道的读法。 -/
def paired (reverse : Bool) : Trial (Bool × Bool) Unit Bool (fun _ : Bool => Bool) where
  code _ := ()
  read x i := if i then (x.1 ^^ x.2 ^^ reverse) else x.2
  answer := Prod.fst

theorem paired_exact (b : Bool) (w : Bool → Prop) :
    (paired b).Sufficient w ↔ w false ∧ w true := by
  constructor
  · intro ok
    constructor
    · apply Classical.byContradiction
      intro n
      have bad := ok (false,false) (true,true) ⟨rfl,by
        intro i hi
        cases i
        · exact (n hi).elim
        · rfl⟩
      contradiction
    · apply Classical.byContradiction
      intro n
      have bad := ok (false,false) (true,false) ⟨rfl,by
        intro i hi
        cases i
        · rfl
        · exact (n hi).elim⟩
      contradiction
  · rintro ⟨l,r⟩ ⟨x,e⟩ ⟨y,f⟩ ⟨_,same⟩
    have a : e = f := same false l
    have d : (x ^^ e ^^ b) = (y ^^ f ^^ b) := same true r
    subst f
    cases x <;> cases y <;> cases e <;> cases b <;> first | rfl | contradiction

theorem unknown_calibration :
    ∃ x y, (paired false).read x = (paired true).read y ∧
      (paired false).answer x ≠ (paired true).answer y :=
  ⟨(false,false),(true,false),funext (by intro i; cases i <;> rfl),by decide⟩

/-- 无限菜单的反例。检查第 i 个时间窗只能看到在该窗内已发生的变化。 -/
def windows : Trial (Option Nat) Unit Bool (fun _ : Nat => Bool) where
  code _ := ()
  read x i := match x with
    | none => false
    | some n => decide (n ≤ i)
  answer := Option.isSome

theorem windows_iff (w : Nat → Prop) :
    windows.Sufficient w ↔ ∀ n, ∃ i, w i ∧ n ≤ i := by
  constructor
  · intro h n
    obtain ⟨i,hi,d⟩ := (windows.hits_iff w).mp h (some n) none rfl (by simp [windows])
    exact ⟨i,hi,by simpa [windows] using d⟩
  · intro h x y e
    cases x <;> cases y
    · rfl
    · rename_i n
      obtain ⟨i,hi,a⟩ := h n
      have d := e.2 i hi
      simp [windows,a] at d
    · rename_i n
      obtain ⟨i,hi,a⟩ := h n
      have d := e.2 i hi
      simp [windows,a] at d
    · rfl

theorem no_minimal_windows :
    windows.Sufficient (fun _ => True) ∧ ∀ w, ¬windows.Minimal w := by
  refine ⟨(windows_iff _).mpr (fun n => ⟨n,trivial,Nat.le_refl n⟩),?_⟩
  rintro w ⟨h,m⟩
  obtain ⟨i,hi,_⟩ := (windows_iff w).mp h 0
  apply m i hi
  refine (windows_iff _).mpr (fun n => ?_)
  obtain ⟨j,hj,ge⟩ := (windows_iff w).mp h (n+i+1)
  exact ⟨j,⟨hj,by omega⟩,by omega⟩

/- 在全部允许解释上取像。这里不要求标签集合对交并封闭。 -/
namespace Extent
variable {L M : Type} {S : M → Type}
def image (v : (m : M) → L → Region (S m)) (a : L) : Region ((m : M) × S m) :=
  fun x => v x.1 a x.2

theorem order (v : (m : M) → L → Region (S m)) (a b c : L) :
    Included (image v a) (image v a) ∧
    (Included (image v a) (image v b) → Included (image v b) (image v c) →
      Included (image v a) (image v c)) ∧
    ((Included (image v a) (image v b) ∧ Included (image v b) (image v a)) ↔
      image v a = image v b) ∧
    (Included (image v a) (image v b) ↔ ∀ m, Included (v m a) (v m b)) := by
  refine ⟨fun _ => id, included_trans, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · exact fun ⟨h,k⟩ => funext fun x => propext ⟨h x,k x⟩
  · intro e
    rw [e]
    exact ⟨fun _ => id, fun _ => id⟩
  · exact fun h m x => h ⟨m,x⟩
  · exact fun h x => h x.1 x.2

/-- 不互相包含而又有交者是部分重叠。互斥先验两边分别有例。 -/
theorem alternatives (u v : Region X) :
    (¬Possible u ∨ ¬Possible v) ∨
    (Possible u ∧ Possible v ∧
      (u = v ∨ Strict u v ∨ Strict v u ∨ ProperOverlap u v ∨ Disjoint u v)) := by
  by_cases a : Possible u
  · by_cases b : Possible v
    · refine .inr ⟨a,b,?_⟩
      by_cases p : Included u v
      · by_cases q : Included v u
        · exact .inl (funext fun x => propext ⟨p x,q x⟩)
        · exact .inr (.inl (strict_iff.mpr ⟨p,q⟩))
      · by_cases q : Included v u
        · exact .inr (.inr (.inl (strict_iff.mpr ⟨q,p⟩)))
        · by_cases r : Overlap u v
          · exact .inr (.inr (.inr (.inl (proper_overlap_iff.mpr ⟨r,p,q⟩))))
          · exact .inr (.inr (.inr (.inr (disjoint_iff.mpr r))))
    · exact .inl (.inr b)
  · exact .inl (.inl a)

/-- 两个概念只受各自肯否约束时的界限。有额外依赖时改取全部合法解释上的像。 -/
def compatible {X : Type} (u v : Evidence X) (p : Region X × Region X) :=
  u.Fits p.1 ∧ v.Fits p.2

theorem inclusion_bounds {X : Type} (u v : Evidence X)
    (hu : Disjoint u.negative u.positive) (hv : Disjoint v.negative v.positive) :
    Possible (compatible u v) ∧
    (Reachable (compatible u v) (fun p => Included p.1 p.2) ↔
      Disjoint v.negative u.positive) ∧
    (Forced (compatible u v) (fun p => Included p.1 p.2) ↔
      Included (fun x => ¬u.negative x) v.positive) := by
  have low (w : Evidence X) (a : Disjoint w.negative w.positive) : w.Fits w.positive :=
    ⟨fun _ => id,a⟩
  have high (w : Evidence X) (a : Disjoint w.negative w.positive) :
      w.Fits (fun x => ¬w.negative x) :=
    ⟨fun x h n => a x n h,fun _ n p => p n⟩
  have model : Possible (compatible u v) := ⟨(_, _),low u hu,low v hv⟩
  refine ⟨model,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun ⟨_,⟨a,b⟩,h⟩ x n p => b.2 x n (h x (a.1 x p))
  · exact fun d => ⟨(_,_),⟨low u hu,high v hv⟩,fun x p n => d x n p⟩
  · exact fun h => h.2 (_,_) ⟨high u hu,low v hv⟩
  · exact fun h => ⟨model,fun _ ⟨a,b⟩ x p => b.1 x (h x (fun n => a.2 x n p))⟩

end Extent

namespace Abdomen
/-- 腹诊、按之痛、自言满三项完整补值。受诊者与所诊腹部固定。
    false 是补全中的否定值。部分记录须保留全部相容补值。 -/
structure Row where
  full : Bool
  pain : Bool
  said : Bool

/-- 依次为《金匮》10.2 的虚支和实支是否具备前件。 -/
def branches (f p : Bool) := (f && !p, f && p)

def facts (f p : Bool) : List String :=
  (if f then ["腹满"] else ["腹不满"]) ++ (if p then ["按之痛"] else ["按之不痛"])

theorem matches_source (f p : Bool) :
    JG10.branches[2].source = JG10.q2018 ∧ JG10.branches[3].source = JG10.q2018 ∧
    JG10.branches[2].conclusion = "虚" ∧ JG10.branches[3].conclusion = "实，可下" ∧
    (JGCore.check JG10.branches[2] (facts f p),JGCore.check JG10.branches[3] (facts f p)) =
      branches f p := by
  cases f <;> cases p <;> decide

/-- 四种可取的记录。末项试设为同次两份“满”的肯否记录遗失了角色，
    尚知一份属病人、一份属诊者，只剩肯定数。 -/
inductive Field where
  | exam | press | speech | count
  deriving DecidableEq
open Field

def chart : Trial Row Unit (Bool × Bool) (fun _ : Field => Nat) where
  code _ := ()
  read x
    | exam => x.full.toNat
    | press => x.pain.toNat
    | speech => x.said.toNat
    | count => x.full.toNat + x.said.toNat
  answer x := branches x.full x.pain

theorem speech_distinct :
    ∃ x y, x.full = false ∧ x.said = true ∧
      chart.Same (fun i => i = count ∨ i = press) x y ∧ chart.answer x ≠ chart.answer y := by
  refine ⟨⟨false,true,true⟩,⟨true,true,false⟩,rfl,rfl,⟨rfl,?_⟩,by decide⟩
  rintro _ (rfl|rfl) <;> rfl

theorem chart_iff (w : Field → Prop) :
    chart.Sufficient w ↔ w press ∧ (w exam ∨ w speech ∧ w count) := by
  constructor
  · intro ok
    have split := (chart.hits_iff w).mp ok
    constructor
    · obtain ⟨i,hi,d⟩ := split ⟨true,false,false⟩ ⟨true,true,false⟩ rfl (by decide)
      cases i <;> first | exact hi | exact (d rfl).elim
    · by_cases e : w exam
      · exact .inl e
      right
      constructor
      · obtain ⟨i,hi,d⟩ := split ⟨false,true,true⟩ ⟨true,true,false⟩ rfl (by decide)
        cases i <;> first | exact hi | exact (e hi).elim | exact (d rfl).elim
      · obtain ⟨i,hi,d⟩ := split ⟨false,true,false⟩ ⟨true,true,false⟩ rfl (by decide)
        cases i <;> first | exact hi | exact (e hi).elim | exact (d rfl).elim
  · rintro ⟨p,d⟩ x y ⟨_,h⟩
    have inj : Function.Injective Bool.toNat := by intro u v; cases u <;> cases v <;> decide
    have b : x.pain = y.pain := inj (h press p)
    have a : x.full = y.full := by
      apply inj
      rcases d with e | ⟨s,c⟩
      · exact h exam e
      have h₁ : x.said.toNat = y.said.toNat := h speech s
      have h₂ : x.full.toNat + x.said.toNat = y.full.toNat + y.said.toNat := h count c
      omega
    exact (congrArg (fun f => branches f x.pain) a).trans (congrArg (branches y.full) b)

def direct (i : Field) := i = press ∨ i = exam
def indirect (i : Field) := i = press ∨ i = speech ∨ i = count

theorem all_minimal (w : Field → Prop) :
    chart.Minimal w ↔ w = direct ∨ w = indirect := by
  have suff : chart.Sufficient direct := (chart_iff _).mpr ⟨.inl rfl,.inl (.inr rfl)⟩
  have alt : chart.Sufficient indirect :=
    (chart_iff _).mpr ⟨.inl rfl,.inr ⟨.inr (.inl rfl),.inr (.inr rfl)⟩⟩
  rw [Trial.Minimal, minimal_iff chart.upward]
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨p,e|⟨s,c⟩⟩ := (chart_iff _).mp h
    · have sub : Within direct w := by rintro _ (rfl|rfl) <;> assumption
      exact .inl (funext fun i => propext ⟨m _ sub suff i,sub i⟩)
    · have sub : Within indirect w := by rintro _ (rfl|rfl|rfl) <;> assumption
      exact .inr (funext fun i => propext ⟨m _ sub alt i,sub i⟩)
  · rintro (rfl|rfl)
    · refine ⟨suff,?_⟩
      intro v sub hv
      obtain ⟨p,e|⟨s,_⟩⟩ := (chart_iff _).mp hv
      · rintro _ (rfl|rfl) <;> assumption
      · have bad := sub speech s
        simp [direct] at bad
    · refine ⟨alt,?_⟩
      intro v sub hv
      obtain ⟨p,e|⟨s,c⟩⟩ := (chart_iff _).mp hv
      · have bad := sub exam e
        simp [indirect] at bad
      · rintro _ (rfl|rfl|rfl) <;> assumption

theorem withdrawals (w : Field → Prop) (h : w = direct ∨ w = indirect) (i : Field) (hi : w i) :
    ∃ x y, chart.Same (fun j => w j ∧ j ≠ i) x y ∧
      chart.read x i ≠ chart.read y i ∧ chart.answer x ≠ chart.answer y :=
  ((chart.private_pair_iff w).mp ((all_minimal w).mpr h)).2 i hi

/-- 依《伤寒论》109 的伤寒、发热、啬啬恶寒、大渴欲饮四项顺序。
    完整输入仅指这四项俱给。后句的欲解等另论。 -/
abbrev Context := Fin 4 → Prop
abbrev Key := Interpretation.Classification.Target String String

/-- 强读下，预断所指的表现确实在这一诊次成立。预断与观察先保留为不同谓词。
    采用这个对应之前不能从“必”直接得到诊察资料。 -/
def Link (usePrediction : Prop) (s d : Key) (k : Context) :=
  usePrediction ∧ s = d ∧ ∀ i, k i

def Joint (k : Context) (u : Prop) (s d : Key) (x : Row) :=
  ∃ prediction : Prop, ((∀ i, k i) → prediction) ∧
    (u → s = d → prediction → x.full = true)

/-- 给出反向扩充，保留腹满的独立来源。 -/
theorem projection (k : Context) (u : Prop) (s d : Key) (x : Row) :
    Joint k u s d x ↔ (Link u s d k → x.full = true) := by
  constructor
  · rintro ⟨_,h,b⟩ ⟨a,e,g⟩
    exact b a e (h g)
  · exact fun h => ⟨∀ i, k i,id,fun a e g => h ⟨a,e,g⟩⟩

/-- 固定按诊结果，求两支的全部可能联合取值。 -/
def imageAt (k : Context) (u : Prop) (s d : Key) (p : Bool) (a : Bool × Bool) :=
  ∃ x, Joint k u s d x ∧ x.pain = p ∧ chart.answer x = a

theorem exact_answers (k : Context) (u : Prop) (s d : Key) (p : Bool) (a : Bool × Bool) :
    imageAt k u s d p a ↔ a = branches true p ∨
      (¬Link u s d k ∧ a = (false,false)) := by
  constructor
  · rintro ⟨⟨f,b,z⟩,fit,rfl,rfl⟩
    cases f with
    | true => exact .inl rfl
    | false =>
      exact .inr ⟨fun h => Bool.noConfusion ((projection _ _ _ _ _).mp fit h),rfl⟩
  · rintro (rfl|⟨h,rfl⟩)
    · exact ⟨⟨true,p,false⟩,(projection _ _ _ _ _).mpr (fun _ => rfl),rfl,rfl⟩
    · exact ⟨⟨false,p,false⟩,(projection _ _ _ _ _).mpr (fun e => (h e).elim),rfl,rfl⟩

theorem gain_iff (k : Context) (u : Prop) (s d : Key) (p : Bool) :
    (Possible (imageAt k u s d p) ∧ Strict (imageAt k u s d p) (imageAt k False s d p)) ↔
      Link u s d k := by
  constructor
  · rintro ⟨_,_,a,orig,n⟩
    apply Classical.byContradiction
    intro miss
    apply n
    rw [exact_answers] at orig ⊢
    exact orig.imp_right (fun e => ⟨miss,e.2⟩)
  · intro link
    refine ⟨⟨_,(exact_answers _ _ _ _ _ _).mpr (.inl rfl)⟩,?_,(false,false),?_,?_⟩
    · intro a h
      rw [exact_answers] at h ⊢
      exact h.imp_right (fun b => ⟨fun l => l.1,b.2⟩)
    · exact (exact_answers _ _ _ _ _ _).mpr (.inr ⟨fun l => l.1,rfl⟩)
    · intro h
      rcases (exact_answers _ _ _ _ _ _).mp h with h|h
      · cases p <;> contradiction
      · exact h.1 link

theorem negative_exam (k : Context) (u : Prop) (s d : Key) (p z : Bool) :
    Joint k u s d ⟨false,p,z⟩ ↔ ¬Link u s d k := by
  rw [projection]
  simp

theorem each_condition (s : Key) (p z : Bool) :
    (¬Joint (fun _ => True) True s s ⟨false,p,z⟩) ∧
    Joint (fun _ => True) False s s ⟨false,p,z⟩ ∧
    (∀ d, s ≠ d → Joint (fun _ => True) True s d ⟨false,p,z⟩) ∧
    (∀ j, Joint (fun i => i ≠ j) True s s ⟨false,p,z⟩) ∧
    Joint (fun _ => True) True s s ⟨true,p,z⟩ := by
  refine ⟨?_,?_,?_,?_,(projection _ _ _ _ _).mpr (fun _ => rfl)⟩
  · exact fun h => (negative_exam _ _ _ _ _ _).mp h ⟨trivial,rfl,fun _ => trivial⟩
  · exact (negative_exam _ _ _ _ _ _).mpr (fun l => l.1)
  · exact fun _ n => (negative_exam _ _ _ _ _ _).mpr (fun l => n l.2.1)
  · exact fun j => (negative_exam _ _ _ _ _ _).mpr (fun l => l.2.2 j rfl)

/-- 对齐能确定腹满后，只要取得按痛资料。对任意完整记录作此判定。 -/
def restricted (k : Context) (u : Prop) (s d : Key) :
    Trial {x // Joint k u s d x} Unit (Bool × Bool) (fun _ : Field => Nat) where
  code _ := ()
  read x := chart.read x.val
  answer x := chart.answer x.val

theorem reduced_iff (k : Context) (u : Prop) (s d : Key) (w : Field → Prop) :
    (restricted k u s d).Sufficient w ↔
      w press ∧ (Link u s d k ∨ w exam ∨ w speech ∧ w count) := by
  by_cases b : Link u s d k
  · constructor
    · intro ok
      have fits (p : Bool) : Joint k u s d ⟨true,p,false⟩ :=
        (projection _ _ _ _ _).mpr (fun _ => rfl)
      obtain ⟨i,hi,n⟩ := ((restricted k u s d).hits_iff w).mp ok
        ⟨_,fits false⟩ ⟨_,fits true⟩ rfl (by simp [restricted,chart,branches])
      refine ⟨?_,.inl b⟩
      cases i <;> first | exact hi | exact (n rfl).elim
    · rintro ⟨p,_⟩ ⟨x,hx⟩ ⟨y,hy⟩ ⟨_,same⟩
      apply (chart_iff direct).mpr ⟨.inl rfl,.inl (.inr rfl)⟩ x y
      refine ⟨rfl,?_⟩
      rintro _ (rfl|rfl)
      · exact same press p
      · exact congrArg Bool.toNat (((projection _ _ _ _ _).mp hx b).trans
          ((projection _ _ _ _ _).mp hy b).symm)
  · rw [or_iff_right b,←chart_iff]
    have fit (x) := (projection k u s d x).mpr (fun e => (b e).elim)
    exact ⟨fun h x y same => h ⟨x,fit x⟩ ⟨y,fit y⟩ same,
      fun h x y same => h x.val y.val same⟩

end Abdomen

/-- 《金匮》16.10 旧分支中的自言和腹不满分别撤除。保留旧表的合录，不由此授权别处同义。 -/
theorem reported_full :
    JG16.branches[19].source = JG16.q2550 ∧
    JG16.branches[19].conclusion = "瘀血" ∧
    JGCore.check JG16.branches[19] JG16.branches[19].needs ∧
    ¬JGCore.check JG16.branches[19] (JGCore.without JG16.branches[19].needs "自言满") ∧
    ¬JGCore.check JG16.branches[19] (JGCore.without JG16.branches[19].needs "腹不满") := by
  refine ⟨rfl,rfl,(JGCore.exact_check _ _).mpr (JGCore.witness _),?_,?_⟩
  · rw [JGCore.withdraw _ "自言满" (by decide)]
    decide
  · rw [JGCore.withdraw _ "腹不满" (by decide)]
    decide

namespace Water
/-- 两条共同的“渴欲飲水，水入則吐”保持其原有时序。“吐”不代替后项。 -/
def criteria (d v : Bool) := d && v
def both (h d v : Bool) := (h && criteria d v, criteria d v)

theorem source (d v : Bool) :
    JG13.branches[15].source = JG13.q2321 ∧
    JG13.branches[15].conclusion = "水逆，五苓散" ∧
    JGCore.check JG13.branches[15]
      ((if d then ["渴欲饮水"] else []) ++ (if v then ["水入则吐"] else [])) = criteria d v := by
  cases d <;> cases v <;> decide

def supply (a b c e f d v : Bool) : SHCore.Supply :=
  fun i j => j == 0 && (match i with
    | 0 => a | 1 => b | 2 => c | 3 => e | 4 => f | 5 => d | _ => v)

theorem strict_source (a b c e f d v : Bool) :
    SH06B.readings[24].line = 418 ∧ SH06B.readings[24].claim = "水逆，五苓散" ∧
    SHCore.fires SH06B.readings[24] (supply a b c e f d v) =
      (both (a && b && c && e && f) d v).1 := by
  refine ⟨rfl,rfl,?_⟩
  apply Bool.eq_iff_iff.mpr
  have groups : SH06B.readings[24].groups.length = 7 := rfl
  have single : ∀ i, i < 7 → SH06B.readings[24].groups[i]!.length = 1 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [SHCore.exactTest]
  simp only [SHCore.Sufficient,groups,both,criteria,Bool.and_eq_true]
  constructor
  · intro ok
    have yes (i) (hi : i < 7) : supply a b c e f d v i 0 := by
      obtain ⟨j,hj,h⟩ := ok i hi
      rw [single i hi] at hj
      have eq : j = 0 := by omega
      exact eq ▸ h
    exact ⟨⟨⟨⟨⟨yes 0 (by decide),yes 1 (by decide)⟩,yes 2 (by decide)⟩,
      yes 3 (by decide)⟩,yes 4 (by decide)⟩,yes 5 (by decide),yes 6 (by decide)⟩
  · rintro ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl,rfl⟩ i hi
    refine ⟨0,by rw [single i hi]; decide,?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- 适用性只允许三种配对。一方被证明可用不等于同名的另一方也可用。 -/
theorem pairs (a b : Bool) :
    (∃ h d v, both h d v = (a,b)) ↔ (a = true → b = true) := by
  constructor
  · rintro ⟨h,d,v,e⟩ p
    have eq := congrArg Prod.fst e
    have q := congrArg Prod.snd e
    simp [both,p] at eq q
    exact q.symm.trans eq.2
  · intro h
    refine ⟨a,b,true,?_⟩
    cases a <;> cases b <;> first | rfl | exact (Bool.noConfusion (h rfl))

/-- 第 74 条的五项背景取定后，新增的是同次两项观察。两书同读这两项，
    加第 13.5 条不能再缩小第 74 条自己的适用性答案。 -/
theorem data_only (h : Bool) (record : Bool → Bool → Prop) (a : Bool) :
    (∃ b d v, record d v ∧ both h d v = (a,b)) ↔
      ∃ d v, record d v ∧ (h && criteria d v) = a := by
  constructor
  · rintro ⟨b,d,v,seen,e⟩
    exact ⟨d,v,seen,congrArg Prod.fst e⟩
  · rintro ⟨d,v,seen,rfl⟩
    exact ⟨_,d,v,seen,rfl⟩

theorem gain_from_record :
    (∀ a, ∃ d v, (both true d v).1 = a) ∧
    (∀ a, (∃ d v, d = true ∧ v = true ∧ (both true d v).1 = a) ↔ a = true) ∧
    (∃ h h', (both h true true).2 = (both h' true true).2 ∧
      (both h true true).1 ≠ (both h' true true).1) := by
  refine ⟨fun a => ⟨a,true,by cases a <;> rfl⟩,?_,false,true,rfl,by decide⟩
  intro a
  simp [both,criteria,eq_comm]

end Water
end MedicalHarness.Unified.Observation
