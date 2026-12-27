import MedicalHarness.Unified.Core
import MedicalHarness.Unified.Transmission
import MedicalHarness.Unified.Dampness
import MedicalHarness.Unified.ExternalCases
import MedicalHarness.Unified.WarmSynthesis
import MedicalHarness.Unified.FourSchools

/-! 注家补出的限制，须在合用处置前有据。把可选的解释固定在病例量词之外。
    这里只检验指明的注释分支，不修改底本或原表。 -/
namespace MedicalHarness.Unified.Testimony
open Global Global.Interpretation.Regions Studies

-- 诊察肯否与终端许可各在一个已对齐的位置上比较。
private theorem one_position (p n : Prop) :
    (∃ q : Prop, (p → q) ∧ (n → ¬q)) ↔ ¬(p ∧ n) := by
  have key := Core.signed (fun _ : Unit => p) (fun _ => n) id
  refine Iff.trans ?_ (key.trans ?_)
  · exact ⟨fun ⟨q,u,v⟩ => ⟨fun _ => q,fun _ => u,fun _ => v⟩,
      fun ⟨f,u,v⟩ => ⟨f (),u (),v ()⟩⟩
  · simp

/-- 固定一种有据读法，若其可用域包含其余各读法的可用域，就能同时取到上界。
    即使病例域为空，仍需有一种符合书证的读法。 -/
private theorem widest {Θ X : Type} (eligible : Θ → Prop) (scope : Θ → Region X)
    (d : Region X) (ok : Prop) (best : Θ) (attain : ok → eligible best)
    (cap : ∀ t, eligible t → ok ∧ Included (scope t) (scope best)) :
    (∃ t, eligible t ∧ Included d (scope t)) ↔ ok ∧ Included d (scope best) :=
  ⟨fun ⟨t,a,h⟩ => ⟨(cap t a).1,included_trans h (cap t a).2⟩,
   fun ⟨a,h⟩ => ⟨best,attain a,h⟩⟩

namespace Wet

/-- 固定湿家身烦疼、同次同法、宜禁相斥。先核兼寒与明否，再合用宜忌。 -/
def before (positive negative cold : Prop) :=
  (positive → cold) ∧ (negative → ¬cold)

def setting (exception accept negative : Prop) :=
  {Transmission.wetSetting accept negative with adopt := exception}

def extend (exception accept negative cold : Prop) :=
  ∃ m, Moisture.TheoryAt (setting exception accept negative) m ∧ (m.cold ↔ cold)

theorem extend_iff (e a n c : Prop) :
    extend e a n c ↔ (n → ¬c) ∧ (a → e ∧ c) := by
  constructor
  · rintro ⟨m,h,r⟩
    refine ⟨fun k v => h.2.1 k (r.mpr v),fun u => ?_⟩
    have bad : (e → ¬m.cold) → False := fun b =>
      h.2.2.2.2 trivial (h.2.2.1 ⟨trivial,trivial⟩).1
        (h.2.2.2.1 ⟨h.1,u,trivial,trivial,trivial,b⟩)
    exact ⟨Classical.byContradiction fun k => bad fun y => (k y).elim,
      r.mp (Classical.byContradiction fun k => bad fun _ => k)⟩
  · rintro ⟨p,q⟩
    refine ⟨⟨True,True,True,False,False,c⟩,⟨trivial,p,fun _ => ⟨trivial,trivial⟩,?_,
      fun _ _ => id⟩,Iff.rfl⟩
    rintro ⟨_,u,_,_,_,v⟩
    exact v (q u).1 (q u).2

/-- 所有诊察补全都须可接处置，且诊察部分必须有模型。 -/
def robust (e a p n : Prop) :=
  (∃ c, before p n c) ∧ ∀ c, before p n c → extend e a n c

theorem robust_iff (e a p n : Prop) :
    robust e a p n ↔ ¬(p ∧ n) ∧ (a → e ∧ p) := by
  have min : ¬(p ∧ n) → before p n p := fun h => ⟨id,fun y x => h ⟨x,y⟩⟩
  constructor
  · rintro ⟨live,k⟩
    have d := (one_position p n).mp live
    exact ⟨d,((extend_iff _ _ _ _).mp (k p (min d))).2⟩
  · rintro ⟨d,k⟩
    exact ⟨⟨p,min d⟩,fun c h => (extend_iff _ _ _ _).mpr
      ⟨h.2,fun y => ⟨(k y).1,h.1 (k y).2⟩⟩⟩

/-- 有兼寒补全，不代表此前证据已能证明兼寒。 -/
theorem missing_cold :
    Possible (Moisture.TheoryAt (Transmission.wetSetting True False)) ∧
    before False False False ∧ before False False True ∧ ¬robust True True False False := by
  simp [Moisture.decision_iff,Moisture.clash,Transmission.wetSetting,before,robust_iff]

/-- 尤注取整支，《金鉴》只用“惟身烦痛而不发黄”。
    同次另有实际证据可独立支持兼寒。 -/
structure Note where
  cold : Prop
  nonCold : Prop
  sole : Prop
  noYellow : Prop

def basis (you mirror : Prop) (x : Note) :=
  x.cold ∨ you ∨ (mirror ∧ x.sole ∧ x.noYellow)

theorem fixed_scope {X : Type} (f : X → Note) (d : Region X) (y g : Prop) :
    (∀ i, d i → robust True True (basis y g (f i)) (f i).nonCold) ↔
    Included d (fun i => basis y g (f i) ∧ ¬(f i).nonCold) := by
  unfold Included
  simp only [robust_iff]
  grind

theorem identify (y g : Prop) :
    let one : Note := ⟨False,False,True,True⟩
    let two : Note := ⟨False,False,True,False⟩
    let against : Note := ⟨False,True,True,True⟩
    (robust True True (basis y g one) one.nonCold ↔ y ∨ g) ∧
    (robust True True (basis y g two) two.nonCold ↔ y) ∧
    ¬robust True True (basis y g against) against.nonCold := by
  simp [basis,robust_iff]

end Wet

namespace Wind
open Dampness.Transfer

/-- 增加《金鉴》风湿脉浮的一条释义，反证限于同位脉明确不浮。 -/
def enriched (r : Reading) (s : Record) (applies notFloat : Prop) (m : State) :=
  rules r s m ∧ (applies → m.wind → m.floatingPulse) ∧ (notFloat → ¬m.floatingPulse)

def least (r : Reading) (s : Record) (applies : Prop) : State :=
  let m := lower r s
  let p := m.floatingPulse ∨ (applies ∧ m.wind)
  {m with floatingPulse := p, formula :=
    m.wind ∧ p ∧ "身重" ∈ s.j ∧ m.sweat ∧ "恶风" ∈ s.j}

theorem bounds (r : Reading) (s : Record) (g n : Prop) :
    let l := least r s g
    (Possible (enriched r s g n) ↔ ¬(n ∧ l.floatingPulse)) ∧
    (¬(n ∧ l.floatingPulse) →
      ((∀ m, enriched r s g n m → m.formula) ↔ l.formula)) := by
  let l := least r s g
  have low (m) (h : enriched r s g n m) : l.floatingPulse → m.floatingPulse := by
    rintro (old|⟨a,b⟩)
    · exact h.1.2.2.2.1 (old.imp_right fun ⟨v,i,j⟩ => ⟨h.1.2.2.1 v,i,j⟩)
    · exact h.2.1 a (h.1.1 b)
  have valid (a : ¬(n ∧ l.floatingPulse)) : enriched r s g n l :=
    ⟨⟨id,id,id,Or.inl,fun u v w z t => ⟨u,v,w,z,t⟩⟩,fun u v => .inr ⟨u,v⟩,
      fun u v => a ⟨u,v⟩⟩
  exact ⟨⟨fun ⟨m,h⟩ ⟨u,v⟩ => h.2.2 u (low m h v),fun a => ⟨l,valid a⟩⟩,
    fun a => ⟨fun k => k l (valid a),fun ⟨u,v,w,z,t⟩ m h =>
      h.1.2.2.2.2 (h.1.1 u) (low m h v) w (h.1.2.1 z) t⟩⟩

theorem two_routes (r : Reading) (w : List String) (g : Prop) :
    let s := trial w
    Possible (enriched r s g False) ∧
    ((∀ m, enriched r s g False m → m.formula) ↔
      (∀ x ∈ WB02I.paths[2].needs, x ∈ w) ∧ r.same ∧ r.toWind ∧ r.toSweat ∧
        (g ∨ (r.yang ∧ r.variant = true ∧ r.toFloat))) := by
  have h₁ : ¬JGCore.Applies JG02B.branches[17] (Dampness.Routes.extend ["身重","恶风"]) :=
    fun h => by have := (JGCore.exact_check _ _).mpr h; revert this; decide
  have h₂ : ¬JGCore.Applies JG02B.branches[0] ["身重","恶风"] :=
    fun h => by have := (JGCore.exact_check _ _).mpr h; revert this; decide
  have h := bounds r (trial w) g False
  refine ⟨h.1.mpr (fun v => v.1),?_⟩
  rw [h.2 (fun v => v.1),← WBCore.matches_iff]
  simp [least,lower,trial,named,joint,h₁,h₂,pulse_read]
  grind

def plain : Reading := {adopted with yang := False, variant := false, toFloat := False}

theorem new_route :
    let s := trial WB02I.paths[2].needs
    Underdetermined (rules plain s) State.formula ∧
    Possible (enriched plain s True False) ∧
    (∀ m, enriched plain s True False m → m.formula) ∧
    ¬Possible (enriched plain s True True) := by
  intro s
  have a := two_routes plain WB02I.paths[2].needs True
  have b : ∀ m, enriched plain s True False m → m.formula :=
    a.2.mpr ⟨fun _ => id,trivial,trivial,trivial,.inl trivial⟩
  refine ⟨no_mixed_edition _ _ (fun _ => rfl),a.1,b,?_⟩
  rintro ⟨m,h⟩
  have v : (lower plain s).wind := .inr (.inr ⟨⟨trivial,by unfold s trial; decide⟩,trivial⟩)
  exact h.2.2 trivial (h.2.1 trivial (h.1.1 v))

end Wind

namespace Sweat
open ExternalCases Global.PulseRegions

/-- 第四个见证为《金匮》风湿支的文献设例。给出同次脉浮，
    另问该浮能否移入第五十一条、尤氏“不宜重发”能否移作本次禁令。 -/
def joined (r : Options) (transfer repeatBan : Prop) :=
  ∃ (Ω : Type) (m : Reading Ω) (t p : Region Ω),
    Preserves r m t p ∧
    ∃ x, m.floating x ∧ (transfer → m.a x) ∧ (repeatBan → m.ban x)

theorem four_iff (r : Options) (transfer repeatBan : Prop) :
    joined r transfer repeatBan ↔
      Survives r ∧ ¬(r.settleD ∧ transfer ∧ repeatBan) := by
  constructor
  · rintro ⟨_,m,_,_,h,x,_,a,b⟩
    exact ⟨necessary h,fun ⟨d,i,j⟩ => h.rules.2.2 x (b j) (h.finalD d x (h.d.symm ▸ a i))⟩
  · rintro ⟨g,k⟩
    let b : Region (Fin 4) := (· = 0)
    let c : Region (Fin 4) := (· = 1)
    let t : Region (Fin 4) := (· = 2)
    let u : Region (Fin 4) := (· = 3)
    let a : Region (Fin 4) := fun x =>
      t x ∨ (r.fromB ∧ b x) ∨ (r.fromC ∧ c x) ∨ (transfer ∧ u x)
    let m : Reading (Fin 4) :=
      ⟨a,b,c,fun _ => True,b,c,a,b,fun x => a x ∨ b x,
        fun x => t x ∨ (u x ∧ transfer ∧ r.settleD),
        fun x => b x ∨ c x ∨ (u x ∧ repeatBan)⟩
    refine ⟨_,m,t,b,⟨⟨fun _ => Or.inl,fun _ => Or.inr,?_⟩,rfl,rfl,
      fun p _ z => .inr (.inl ⟨p,z⟩),fun p _ z => .inr (.inr (.inl ⟨p,z⟩)),
      ?_,fun p => (g.1 p).elim,fun p => (g.2.1 p).elim,fun _ z => .inl z.2,
      ⟨0,rfl,.inl rfl,rfl⟩,⟨1,rfl,.inr (.inl rfl)⟩,
      ⟨2,.inl rfl,rfl,by decide⟩⟩,3,trivial,
      fun h => .inr (.inr (.inr ⟨h,rfl⟩)),fun h => .inr (.inr ⟨rfl,h⟩)⟩
    · simp only [m,b,c,t,u,Disjoint]
      grind
    · rintro d x (z | ⟨z,_⟩ | ⟨z,_⟩ | ⟨z,q⟩)
      · exact .inl z
      · exact ((g.2.2 d).1 z).elim
      · exact ((g.2.2 d).2 z).elim
      · exact .inr ⟨q,z,d⟩

/-- 固定两项转用时，三案中唯一保留第五十一条无条件许可的读法也被排除。 -/
theorem distinction :
    let r : Options := ⟨False,False,True,False,False⟩
    joined r True False ∧ joined r False True ∧ ¬joined r True True ∧
    joined ⟨True,True,False,False,False⟩ True True := by
  simp [four_iff,Survives]

end Sweat

namespace Rapid

/-- 单称脉数所在的诊察已经对齐。层级一再有久数不止且有热，
    层级二再接后续时一止、热不退。较后时点的证据不能挪到较早时点。 -/
def level (lasting heat interrupt stillHot : Bool) : Nat :=
  if lasting && heat then (if interrupt && stillHot then 2 else 1) else 0

/-- 在指定用途中，禁令至少需要几层证据。仅比较三种嵌套的读法。 -/
def agrees {X : Type} (rank : X → Nat) (allow requireBan : Region X) (k : Nat) :=
  k ≤ 2 ∧ ∀ x, (allow x → ¬k ≤ rank x) ∧ (requireBan x → k ≤ rank x)

/-- 所有试例共用读法。下界是肯定例中最高层的后一层，空时为零。
    用输入见证给出两端，既适用于有限表，也适用于无限试例域。 -/
theorem joint_bounds {X : Type} (rank : X → Nat) (allow requireBan : Region X)
    (lo hi : Nat)
    (u : ∀ x, allow x → rank x < lo) (v : ∀ x, requireBan x → hi ≤ rank x)
    (small : lo = 0 ∨ ∃ x, allow x ∧ rank x + 1 = lo)
    (large : hi = 2 ∨ ∃ x, requireBan x ∧ rank x = hi) (cap : hi ≤ 2)
    (k : Nat) : agrees rank allow requireBan k ↔ lo ≤ k ∧ k ≤ hi := by
  constructor
  · intro h
    constructor
    · rcases small with e | ⟨x,w,t⟩
      · omega
      have n := (h.2 x).1 w
      omega
    · rcases large with e | ⟨x,w,t⟩
      · exact e.symm ▸ h.1
      exact t ▸ (h.2 x).2 w
  · rintro ⟨a,b⟩
    exact ⟨Nat.le_trans b cap,fun x =>
      ⟨fun p => Nat.not_le_of_lt (Nat.lt_of_lt_of_le (u x p) a),
       fun p => Nat.le_trans b (v x p)⟩⟩

/-- 只在数脉已经被独立确认的诊次使用。前两种读法严格接回原判。 -/
def first (k : Nat) (hard rapid : Prop) (l h i f : Bool) :=
  ∃ q : Prop, (hard → q) ∧ (rapid ∧ k ≤ level l h i f → ¬q)

theorem first_iff (k : Nat) (hard rapid : Prop) (l h i f : Bool) :
    first k hard rapid l h i f ↔ ¬(hard ∧ rapid ∧ k ≤ level l h i f) :=
  one_position hard _

theorem original_two (hard rapid : Prop) (l h i f : Bool) :
    (first 0 hard rapid l h i f ↔ TongueScope.judgement True False hard rapid l h) ∧
    (first 1 hard rapid l h i f ↔ TongueScope.judgement True True hard rapid l h) := by
  simp [first_iff,TongueScope.commentary_iff,level]
  split <;> simp_all <;> grind

/-- 卷四胃热可下证只给单称，卷十五所举久数后时一止且热未退为上端。
    另要求一级肯定或一级禁句的证据可以分别识别两读。 -/
def panel (allowOne banOne : Prop) (k : Nat) :=
  agrees (fun i : Fin 3 => i.val)
    (fun i => i = 0 ∨ (allowOne ∧ i = 1))
    (fun i => i = 2 ∨ (banOne ∧ i = 1)) k

theorem panel_iff (a b : Prop) (k : Nat) :
    panel a b k ↔ 1 ≤ k ∧ k ≤ 2 ∧ (a → k = 2) ∧ (b → k = 1) := by
  classical
  unfold panel
  refine Iff.trans (joint_bounds _ _ _ (if a then 2 else 1) (if b then 1 else 2)
    ?_ ?_ ?_ ?_ ?_ k) ?_
  · rintro i (rfl | ⟨h,rfl⟩) <;> split <;> simp_all
  · rintro i (rfl | ⟨h,rfl⟩) <;> split <;> simp_all
  · right
    by_cases h : a
    · exact ⟨1,.inr ⟨h,rfl⟩,by simp [h]⟩
    · exact ⟨0,.inl rfl,by simp [h]⟩
  · by_cases h : b
    · exact .inr ⟨1,.inr ⟨h,rfl⟩,by simp [h]⟩
    · exact .inl (by simp [h])
  · split <;> decide
  · split <;> split <;> grind

theorem probes :
    panel False False 1 ∧ panel False False 2 ∧
    (∀ k, panel True False k ↔ k = 2) ∧
    (∀ k, panel False True k ↔ k = 1) ∧
    ¬∃ k, panel True True k := by
  simp only [panel_iff]
  grind

end Rapid

namespace Rapid
open WarmSynthesis

/-- 每项为独立试例的输入。第一条是第257条浮数支，另条是六诊温疫的时点三。
    两条仅共用禁下读法。上动气采成注部位义，移用范围仍独立给出。 -/
structure Pair where
  hard : Prop
  explicit : Prop
  early : Fin 3
  scope : Prop
  toRapid : Prop
  middle : Fin 3
  motionScope : Prop
  sameDecision : Prop
  sameMethod : Prop

def motionHere (x : Pair) :=
  x.motionScope ∧ x.sameDecision ∧ x.sameMethod

def preserves (k : Nat) (x : Pair) :=
  (∃ q : Prop, (x.hard → q) ∧ (x.explicit ∧ k ≤ x.early.val → ¬q)) ∧
  ∃ b, Joint (variant True x.scope (x.toRapid ∧ k ≤ x.middle.val)) deepCase b ∧
    b.label 5 .w ∧ b.course.floatingPulse 4 ∧ b.permit 5 false ∧ ¬b.permit 5 true ∧
    (abdominal deepCase (fun _ => False) (fun _ => False)
      (fun _ => False) False False 3 → ∃ i, b.permit 3 i) ∧
    (movementBan (deepCase.exam 3) True True x.motionScope x.sameDecision x.sameMethod →
      ∀ i, ¬b.permit 3 i)

def domain (k : Nat) (x : Pair) :=
  (x.hard → x.explicit → x.early.val < k) ∧
  (x.scope → x.toRapid → x.middle.val < k) ∧ ¬motionHere x

theorem compatible_iff (k : Nat) (x : Pair) : preserves k x ↔ domain k x := by
  unfold preserves
  have ch := cheng_boundary True x.scope (x.toRapid ∧ k ≤ x.middle.val) True True
    x.motionScope x.sameDecision x.sameMethod False False False False False
  dsimp only at ch
  rw [ch,one_position]
  simp [domain,motionHere,not_or]

/-- 证据固定，所有病例共用一个读法。允许的一阶禁例使最大域退至第一层。 -/
theorem greatest (a b : Prop) [Decidable b] (d : Region Pair) :
    (∃ k, panel a b k ∧ ∀ x, d x → preserves k x) ↔
    ¬(a ∧ b) ∧ Included d (domain (if b then 1 else 2)) := by
  simp only [compatible_iff]
  apply widest (panel a b) domain d (¬(a ∧ b)) (if b then 1 else 2)
  · intro ok
    rw [panel_iff]
    split <;> grind
  · intro k p
    obtain ⟨_,l,u,v⟩ := (panel_iff _ _ _).mp p
    have cap : k ≤ (if b then 1 else 2) := by split <;> grind
    exact ⟨by grind,fun x h => ⟨fun i j => Nat.lt_of_lt_of_le (h.1 i j) cap,
      fun i j => Nat.lt_of_lt_of_le (h.2.1 i j) cap,h.2.2⟩⟩

def test (k : Fin 3) (motion : Prop) : Pair :=
  ⟨True,True,k,True,True,k,motion,True,True⟩

theorem separation :
    preserves 1 (test 0 False) ∧ preserves 2 (test 1 False) ∧
    ¬preserves 1 (test 1 False) ∧ ¬preserves 2 (test 2 False) ∧
    (∀ k, ¬preserves k (test 0 True)) := by
  simp [compatible_iff,domain,test,motionHere]

end Rapid

section Shared
open ExternalCases Dampness.Transfer

/-- 两处《金鉴》解释共用 g，两处尤注共用 y，是更强的整组采说试验。
    需要吴氏风湿例推出方证，并把脉浮接入第五十一条；尤氏警戒只管重汗。
    各次湿家诊察另做处置前补全，不把诸例当作同一个人。 -/
def joint {X : Type} (f : X → Wet.Note) (d : Region X) (r : Options) (y g : Prop) :=
  (∀ i, d i → Wet.robust True True (Wet.basis y g (f i)) (f i).nonCold) ∧
  (∀ m, Wind.enriched Wind.plain (trial WB02I.paths[2].needs) g False m → m.formula) ∧
  Sweat.joined r True y

theorem joint_iff {X : Type} (f : X → Wet.Note) (d : Region X) (r : Options) (y g : Prop) :
    joint f d r y g ↔
    g ∧ Survives r ∧ ¬(r.settleD ∧ y) ∧
    Included d (fun i => Wet.basis y g (f i) ∧ ¬(f i).nonCold) := by
  have w := (Wind.two_routes Wind.plain WB02I.paths[2].needs g).2
  rw [joint,Wet.fixed_scope,w,Sweat.four_iff]
  simp [Wind.plain,adopted]
  grind

/-- 即使允许两位注家的采信与否待求，也须在全部试例上固定。 -/
theorem joint_greatest {X : Type} (f : X → Wet.Note) (d : Region X) (r : Options) :
    (∃ y g, joint f d r y g) ↔
    Survives r ∧ Included d (fun i => Wet.basis (¬r.settleD) True (f i) ∧ ¬(f i).nonCold) := by
  let accept := fun t : Prop × Prop => t.2 ∧ Survives r ∧ ¬(r.settleD ∧ t.1)
  let scope := fun t : Prop × Prop => fun i => Wet.basis t.1 t.2 (f i) ∧ ¬(f i).nonCold
  have cap (t) (a : accept t) :
      Survives r ∧ Included (scope t) (scope (¬r.settleD,True)) := by
    refine ⟨a.2.1,?_⟩
    simp only [Included,scope,Wet.basis]
    unfold accept at a
    grind
  simpa only [joint_iff,accept,scope,Prod.exists,and_assoc] using
    widest accept scope d (Survives r) (¬r.settleD,True)
      (fun s => ⟨trivial,s,fun v => v.2 v.1⟩) cap

def twoNotes (i : Bool) : Wet.Note := ⟨False,False,True,i = true⟩

theorem identify_both (r : Options) (y g : Prop) :
    joint twoNotes (fun _ => True) r y g ↔
      y ∧ g ∧ ¬r.settleD ∧ ¬r.settleE ∧ ¬r.inferPattern := by
  rw [joint_iff]
  simp only [Included,twoNotes,Wet.basis,Survives,Bool.forall_bool]
  grind

end Shared

namespace Wine
open FourSchools Studies.JGCore

/-- 以原表脉沉弦先下为本题唯一正面路径。腹满已审，误下证据与转用李氏戒语
    另给。限定误下是与《金鉴》对读的假说，非李氏本人明列的例外。 -/
structure Note where
  facts : Context
  full : Prop
  hot : Prop
  wantsVomit : Prop
  earlyFloatWeak : Prop

def errorBranch (x : Note) := x.hot ∧ x.wantsVomit ∧ x.earlyFloatWeak

def input (x : Note) (align : Prop) : Input :=
  {jointInput with
    classic := x.facts
    liJaundice := "酒疸" ∈ x.facts ∨ (align ∧ "酒黄疸" ∈ x.facts)}

def fits (x : Note) (align checkFull warning narrow : Prop) :=
  Possible (Theory (distinct False False (checkFull → x.full) False False
    (warning ∧ (narrow → errorBranch x))) (input x align))

theorem fixed (x : Note) (a h w n : Prop) :
    fits x a h w n ↔
      ¬(Applies firstPurge x.facts ∧ (h → x.full) ∧
        ("酒疸" ∈ x.facts ∨ a) ∧ w ∧ (n → errorBranch x)) := by
  unfold fits
  rw [cited_warning,(old_guards _).1]
  simp only [input]
  grind

/-- 把后日“脉浮弱”送回此刻会令同一病例多出一个禁忌依据。 -/
def exampleNote (early : Prop) : Note :=
  ⟨["酒黄疸","脉沉弦","下之","久久"],True,True,True,early⟩

theorem distinguish :
    fits (exampleNote False) True True True True ∧
    ¬fits (exampleNote False) True True True False ∧
    ¬fits (exampleNote True) True True True True ∧
    fits (exampleNote False) False True True False ∧
    ¬Applies lateDark (exampleNote False).facts ∧
    Applies lateDark ("酒疸" :: (exampleNote False).facts) := by
  simp [fixed,errorBranch,exampleNote,(old_guards _).1,(old_guards _).2]

/-- 不要求“沉弦”和“沉实”互换。即使在同一病名内部，限制误下也不等于全禁。 -/
theorem overlap (x : Note) (sep : "脉沉弦" ∈ x.facts → ¬x.earlyFloatWeak) :
    fits x True True True True := by
  rw [fixed,(old_guards _).1]
  exact fun ⟨p,_,_,_,e⟩ => sep p.2 (e trivial).2.2

end Wine
end MedicalHarness.Unified.Testimony
