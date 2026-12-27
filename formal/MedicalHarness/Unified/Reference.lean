import MedicalHarness.Unified.CaseSeries
import MedicalHarness.Global.Interpretation.Columns
import MedicalHarness.Unified.TransferScope

/-! 同一患者上的不同受事。先确定哪些词位可以共用，再问哪些判断允许共同补全。
    用原表的带符号整数作为已绑定的判断。数值仅供定位。 -/
namespace MedicalHarness.Unified.Reference
open MedicalHarness.Global MedicalHarness.Global.Joint

variable {X I K : Type}

/-- 一次输入在某处可给肯定、明否或不记录。同一键在同一输入只能取一种读数。 -/
def Faithful (use : X → I → Prop) (obs : X → I → Option Bool) (key : I → K) :=
  ∃ read : X → K → Option Bool, ∀ x i, use x i → read x (key i) = obs x i

/-- 共同可问时的读数冲突恰好阻止合并。每处各有模型并不足够。 -/
theorem faithful_iff (use : X → I → Prop) (obs : X → I → Option Bool) (key : I → K) :
    Faithful use obs key ↔
    ∀ x i j, use x i → use x j → key i = key j → obs x i = obs x j := by
  -- 允许比较的是同一输入下共同可问的位置。把输入也保留在投影里。
  have factor := Core.recover_iff (fun z : X × I => use z.1 z.2)
    (fun z => (z.1,key z.2)) (fun z => obs z.1 z.2)
  refine Iff.trans ?_ (factor.trans ?_)
  · exact ⟨fun ⟨r,h⟩ => ⟨Function.uncurry r,fun z => h z.1 z.2⟩,
      fun ⟨r,h⟩ => ⟨Function.curry r,fun x i => h (x,i)⟩⟩
  · refine ⟨fun h x i j a b e => h (x,i) (x,j) a b (Prod.ext rfl e), ?_⟩
    rintro h ⟨x,i⟩ ⟨y,j⟩ a b e
    obtain ⟨rfl,k⟩ := Prod.mk.inj e
    exact h x i j a b k

/-- 有逐对区分见证时，保真的任意编码至少区分全部这些受事。用受事本身可达到。 -/
theorem minimum_slots (use : X → I → Prop) (obs : X → I → Option Bool)
    (sep : ∀ i j, i ≠ j → ∃ x, use x i ∧ use x j ∧ obs x i ≠ obs x j) :
    Faithful use obs (id : I → I) ∧
      ∀ key : I → K, Faithful use obs key ↔ Function.Injective key := by
  refine ⟨⟨obs,fun _ _ _ => rfl⟩,?_⟩
  intro key
  rw [faithful_iff]
  constructor
  · intro h i j same
    apply Classical.byContradiction
    intro d
    obtain ⟨x,a,b,c⟩ := sep i j d
    exact c (h x i j a b same)
  · intro h x i j _ _ same
    exact congrArg (obs x) (h same)

/-- 若固定每个旧词分别编码，所指不同的两个位置仅给一处肯定即可区分。 -/
theorem singleton_test (obs : X → I → Option Bool)
    (single : ∀ i, ∃ x, obs x i = some true ∧ ∀ j, i ≠ j → obs x j = none) (key : I → K) :
    Faithful (fun _ _ => True) obs key ↔ Function.Injective key := by
  refine (minimum_slots _ obs ?_).2 key
  intro i j d
  obtain ⟨x,yes,no⟩ := single i
  exact ⟨x,trivial,trivial,by rw [yes,no j d]; simp⟩

/-! 规则末端的八个问题。把某题的正面或明否补入，须不影响任何前件、析取、时序或共用量。
    这里用附加约束的保持表达后面三类要求。 -/

def QueryAnswers (rules : Law Int → Prop) (given : Int → Prop)
    (extra : (Int → Prop) → Prop) (q : Int → Prop) (v : Int → Bool) :=
  ∃ m, fits rules given m ∧ Replay.consistent m ∧ extra m ∧
    ∀ a, q a → (v a = true → m a) ∧ (v a = false → m (-a))

def fill (m q : Int → Prop) (v : Int → Bool) (z : Int) :=
  m z ∨ (q z ∧ v z = true) ∨ (q (-z) ∧ v (-z) = false)

theorem fill_consistent {m q : Int → Prop} {v : Int → Bool}
    (ok : Replay.consistent m) (oriented : ∀ a, q a → ¬q (-a))
    (free : ∀ a, q a → ¬m (-a)) (keep : ∀ a, q a → m a → v a = true) :
    Replay.consistent (fill m q v) := by
  intro a y n
  unfold fill at y n
  rw [Int.neg_neg] at n
  rcases y with y | ⟨p,i⟩ | ⟨p,i⟩ <;> rcases n with n | ⟨r,j⟩ | ⟨r,j⟩
  · exact ok a y n
  · exact free _ r (by simpa using y)
  · exact Bool.noConfusion ((keep a r y).symm.trans j)
  · exact free _ p n
  · exact oriented _ p r
  · exact Bool.noConfusion (i.symm.trans j)
  · exact Bool.noConfusion ((keep _ p n).symm.trans i)
  · exact Bool.noConfusion (j.symm.trans i)
  · exact oriented _ r p

/-- 一个无任选末端的见证给出整行支持。所有强制肯定同时保留，其余答案可以独立补齐。 -/
theorem answers_exact {rules : Law Int → Prop} {given m q : Int → Prop}
    {extra : (Int → Prop) → Prop}
    (model : fits rules given m) (ok : Replay.consistent m) (aux : extra m)
    (oriented : ∀ a, q a → ¬q (-a)) (free : ∀ a, q a → ¬m (-a))
    (endpoints : ∀ r, rules r → ∀ a ∈ r.needs, ¬q a ∧ ¬q (-a))
    (indep : ∀ n, (∀ a, ¬q a → ¬q (-a) → (n a ↔ m a)) → extra m → extra n)
    (must : ∀ a, q a → m a → Derived rules given a) (v : Int → Bool) :
    QueryAnswers rules given extra q v ↔ (∀ a, q a → m a → v a = true) := by
  constructor
  · rintro ⟨n,f,c,_,answer⟩ a h y
    cases e : v a with
    | true => rfl
    | false => exact (c a (least f (must a h y)) ((answer a h).2 e)).elim
  · intro keep
    have outside : ∀ a, ¬q a → ¬q (-a) → (fill m q v a ↔ m a) := by
      intro a p r
      simp [fill,p,r]
    refine ⟨fill m q v,⟨fun a h => .inl (model.1 a h),?_⟩,
      fill_consistent ok oriented free keep,indep _ outside aux,?_⟩
    · intro r hr active
      obtain ⟨b,e,w⟩ := model.2 r hr (fun a h =>
        (outside a (endpoints r hr a h).1 (endpoints r hr a h).2).mp (active _ h))
      exact ⟨b,e,.inl w⟩
    · intro a ha
      exact ⟨fun e => .inr (.inl ⟨ha,e⟩),fun e =>
        .inr (.inr (by rw [Int.neg_neg]; exact ⟨ha,e⟩))⟩

/-- 一行的联合答案是所有包含必答集的向量。两行可能相交，比较整行仍能恢复必答集。 -/
def Support (need : I → Bool) (v : I → Bool) :=
  ∀ i, need i = true → v i = true

theorem support_order (a b : I → Bool) :
    (∀ v, Support a v → Support b v) ↔ Support b a :=
  ⟨fun h => h a (fun _ x => x),fun h _ g i e => g i (h i e)⟩

theorem support_eq (a b : I → Bool) :
    (∀ v, Support a v ↔ Support b v) ↔ a = b := by
  constructor
  · intro h
    funext i
    have s := ((support_order a b).mp (fun v => (h v).mp)) i
    have t := ((support_order b a).mp (fun v => (h v).mpr)) i
    exact Bool.eq_iff_iff.mpr ⟨t,s⟩
  · rintro rfl v
    exact Iff.rfl

/-- 任意把输入压缩为一个状态再读整行答案的办法，都须保留必答集的区分。 -/
theorem minimum_answer_code (need : X → I → Bool) (key : X → K) :
    (∃ read : K → (I → Bool) → Prop, ∀ x v, read (key x) v ↔ Support (need x) v) ↔
    (∀ x y, key x = key y → need x = need y) := by
  -- 目标取整个可行向量集。support_eq 再把比较化为必答位相同。
  simpa only [Core.Determines, true_implies, funext_iff, eq_iff_iff, support_eq]
    using Core.recover_iff (fun _ => True) key (fun x => Support (need x))

/-! 固定上工、见肝病、脾旺、四季适用及心题域。
    按《金匮》与吴氏相应句的前件，仅看先实脾、勿补脾与受邪则死的三项强制读数。 -/

def effects (s h : Option Bool) :=
  (s == some true, s == some false, h == some true)

/-- 共用一项时，前两种受事的正项必同步。分开可以一处肯定而另一处明否。 -/
theorem false_synchrony :
    (∀ x, (effects x x).1 = (effects x x).2.2) ∧
    (¬∃ x, effects x x = effects (some false) (some true)) ∧
    (¬∃ x, effects x x = effects (some true) none) := by
  refine ⟨fun _ => rfl,?_,?_⟩ <;> rintro ⟨_|(_|_),h⟩ <;> contradiction

/-- 心本脏实际受邪与“心不受邪”对齐时恰多出一个合取拒绝条件。
    a 表示心题域，h 是给出的受邪证据，r 是同次实际受邪。 -/
theorem actual_iff (a h : Prop) :
    (∃ r : Prop, (a → ¬r) ∧ (h → r)) ↔ ¬(a ∧ h) :=
  ⟨fun ⟨_,n,p⟩ b => n b.1 (p b.2),fun b => ⟨h,fun s t => b ⟨s,t⟩,id⟩⟩

/-- 同一心题域下心与脾的受事分开，脾受邪仍有模型。
    若硬把心的受邪前件等同脾的受邪前件，便不再有这个模型。 -/
theorem spleen_not_heart :
    (∃ s h : Prop, s ∧ ¬h ∧ (∃ r : Prop, (True → ¬r) ∧ (h → r))) ∧
    ¬(∃ r : Prop, (True → ¬r) ∧ (True → r)) :=
  ⟨⟨True,False,trivial,id,(actual_iff _ _).mpr (fun x => x.2)⟩,
    fun b => (actual_iff _ _).mp b ⟨trivial,trivial⟩⟩

/-- 对接五十六难的两条有向关系必须分别说明“王”与不受的对象。
    未给脾受肝邪这一关系时，即使另一脏不受，也不能迫出例外。 -/
theorem exception_transfer (season actor strong resistant : Prop) :
    (∀ w n stop : Prop, (strong → w) → (resistant → n) →
      (actor → w → n → season → stop) → stop) ↔ actor ∧ strong ∧ resistant ∧ season := by
  constructor
  · intro h
    have b := h strong resistant (actor ∧ strong ∧ resistant ∧ season)
      id id (fun a w n s => ⟨a,w,n,s⟩)
    exact b
  · rintro ⟨a,w,n,s⟩ w' n' stop p q use
    exact use a (p w) (q n) s

/-- 在基础全部前提下可独立启用多条对应。只留一条便已强制，唯独撤去此条便有正反
    两个模型，则所有中间选择的答案只取决于这一条。明列最强选项下的存在见证。 -/
theorem switch_exact (fitsCase : X → Prop) (bridge : I → X → Prop)
    (key : I) (q : X → Prop)
    (full : ∃ x, fitsCase x ∧ ∀ i, bridge i x)
    (single : ∀ x, fitsCase x → bridge key x → q x)
    (drop : ∃ x, fitsCase x ∧ (∀ i, i ≠ key → bridge i x) ∧ ¬q x)
    (use : I → Prop) :
    let admissible := fun x => fitsCase x ∧ ∀ i, use i → bridge i x
    (∃ x, admissible x ∧ q x) ∧
    ((∃ x, admissible x ∧ ¬q x) ↔ ¬use key) := by
  obtain ⟨x,b,w⟩ := full
  have pos : Reachable (TransferScope.On fitsCase bridge use) q :=
    ⟨x,⟨b,fun i _ => w i⟩,single x b (w key)⟩
  have iff := TransferScope.one_support fitsCase bridge q key
    ⟨x,b,fun i _ => w i⟩ (fun y h => single y h.1 (h.2 key rfl))
    (by simpa [TransferScope.On,and_assoc] using drop) use
  rw [Global.forced_iff, and_iff_right pos] at iff
  exact ⟨pos,by simpa only [Classical.not_not] using not_congr iff⟩

/-- 规则不生产某项输入时，可以从见证中删掉这项未给的补值。
    若连带删去其独有后件，只须逐条证明它们已无可用前件。 -/
theorem forget_unused {rules : Law I → Prop} {given m : I → Prop}
    (ok : fits rules given m) (removeKey : I → Prop)
    (notGiven : ∀ i, given i → ¬removeKey i)
    (notProduced : ∀ r, rules r → ∀ i, r.gives = some i → removeKey i →
      ∃ a ∈ r.needs, removeKey a) :
    fits rules given (fun i => m i ∧ ¬removeKey i) := by
  refine ⟨fun i h => ⟨ok.1 i h,notGiven i h⟩,?_⟩
  intro r hr fire
  obtain ⟨i,e,p⟩ := ok.2 r hr (fun a k => (fire a k).1)
  refine ⟨i,e,p,?_⟩
  intro drop
  obtain ⟨a,k,d⟩ := notProduced _ hr i e drop
  exact (fire a k).2 d

end MedicalHarness.Unified.Reference

/-! 《灵枢·五色》“腎乘心，心先病，腎為應”。受诊者、题域与句内指涉另行核给。
    沿用三值记录。none 是没有取值，some false 才是明否。 -/
namespace MedicalHarness.Unified.Reference.FiveColours

open MedicalHarness.Global
open CaseSeries (Sign Report)

section
variable {X I : Type}

/-- X 已保留所有其他判断和共同条件。目标只受本身前件约束，不供其他规则读取。 -/
def fits (T : X → Prop) (g : X → I → Bool) (m : X × (I → Sign)) :=
  T m.1 ∧ ∀ i, g m.1 i → m.2 i = some true

/-- 另有逐项限制时，改前件后投影仍相同恰须每个背景下的可补性不变。
    限制可以要求某项明否、未取或已有肯定。 -/
theorem restricted_iff (T : X → Prop) (f g : X → I → Bool) (allowed : I → X → Sign → Prop) :
    let valid := fun k m => fits T k m ∧ ∀ i, allowed i m.1 (m.2 i)
    let possible := fun (k : X → I → Bool) x =>
      ∀ i, (∃ a, allowed i x a) ∧ (k x i → allowed i x (some true))
    Core.image (valid f) Prod.fst = Core.image (valid g) Prod.fst ↔
      ∀ x, T x → (possible f x ↔ possible g x) := by
  intro valid possible
  have one (k : X → I → Bool) :
      Core.image (valid k) Prod.fst = fun x => T x ∧ possible k x := by
    let piece := fun i x a => allowed i x a ∧ (k x i → a = some true)
    have split : valid k = fun m => T m.1 ∧ ∀ i, piece i m.1 (m.2 i) := by
      funext m
      simp only [valid, fits, piece, forall_and]
      exact propext ⟨fun ⟨⟨h,g⟩,a⟩ => ⟨h,a,g⟩,fun ⟨h,a,g⟩ => ⟨⟨h,g⟩,a⟩⟩
    rw [split, Core.fibres T piece]
    funext x
    apply propext
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    constructor
    · rintro ⟨a,h,e⟩
      exact ⟨⟨a,h⟩,fun yes => (e yes) ▸ h⟩
    · rintro ⟨⟨a,h⟩,yes⟩
      by_cases p : k x i
      · exact ⟨_,yes p,fun _ => rfl⟩
      · exact ⟨a,h,fun q => (p q).elim⟩
  rw [one, one, funext_iff]
  simp only [eq_iff_iff]
  exact forall_congr' fun _ => and_congr_right_iff

/-- 本题没有额外限制。全取肯定始终是可行扩充，故每种仅看其余判断的提问均保留。 -/
theorem forget (T : X → Prop) (g : X → I → Bool) :
    ExactProjection T (fits T g) Prod.fst :=
  Core.projection T _ _ (fun _ h => h.1)
    (fun x h => ⟨(x,fun _ => some true),⟨h,fun _ _ => rfl⟩,rfl⟩)

theorem same_tests (T : X → Prop) (f g : X → I → Bool) (e : X → Prop) :
    Reachable (fits T f) (e ∘ Prod.fst) ↔ Reachable (fits T g) (e ∘ Prod.fst) :=
  ((Core.all_tests ..).mp (forget T f) e).symm.trans ((Core.all_tests ..).mp (forget T g) e)

def read (keep : I → Prop) (m : X × (I → Sign)) :=
  (m.1, fun i : Subtype keep => m.2 i.val)

/-- 保留任意子集的联合取值，恰在这些位置的触发条件在每个可行背景上等值时不可区分。 -/
theorem retained_iff (T : X → Prop) (f g : X → I → Bool) (keep : I → Prop) :
    Core.image (fits T f) (read keep) = Core.image (fits T g) (read keep) ↔
      ∀ x, T x → ∀ i, keep i → f x i = g x i := by
  classical
  constructor
  · intro equal x ok i seen
    let a : I → Sign := fun j => if j = i then none else some true
    have test (k : X → I → Bool) :
        Core.image (fits T k) (read keep) (read keep (x,a)) ↔ k x i = false := by
      constructor
      · rintro ⟨⟨v,m⟩,⟨_,h⟩,e⟩
        obtain ⟨rfl,eq⟩ := Prod.mk.inj e
        have noneAt : m i = none := by simpa [a] using congrFun eq ⟨i,seen⟩
        refine Bool.eq_false_iff.mpr fun yes => ?_
        have conflict : m i = some true := h i yes
        rw [noneAt] at conflict
        contradiction
      · intro absent
        refine ⟨(x,a),⟨ok,fun j yes => ?_⟩,rfl⟩
        by_cases h : j = i
        · subst j
          exact False.elim (Bool.noConfusion (absent.symm.trans yes))
        · exact if_neg h
    have agrees := (test f).symm.trans ((iff_of_eq (congrFun equal _)).trans (test g))
    cases hf : f x i <;> cases hg : g x i <;> simp_all
  · intro h
    funext v
    apply propext
    have lift (p q : X → I → Bool) (same : ∀ x, T x → ∀ i, keep i → p x i = q x i) :
        Core.image (fits T p) (read keep) v → Core.image (fits T q) (read keep) v := by
      rintro ⟨⟨x,a⟩,⟨ok,y⟩,rfl⟩
      refine ⟨(x,fun i => if keep i then a i else some true), ⟨ok,?_⟩,?_⟩
      · intro i yes
        by_cases hi : keep i
        · exact (if_pos hi).trans (y i ((same x ok i hi).trans yes))
        · exact if_neg hi
      · exact Prod.ext rfl (funext fun i => if_pos i.property)
    exact ⟨lift f g h,lift g f (fun x t i u => (h x t i u).symm)⟩

/-- 有差别时，保留一项即有分离见证。若所有差别都在未读项，原判据给出相同投影。 -/
theorem one_target (T : X → Prop) (f g : X → I → Bool) (i : I) :
    Core.image (fits T f) (read (· = i)) ≠ Core.image (fits T g) (read (· = i)) ↔
    ∃ x, T x ∧ f x i ≠ g x i := by
  classical
  rw [Ne,retained_iff]
  simp
end

/-! 四项依次为受诊者与句内指涉都已确认、心题域、肾题域、肾乘心。
    第一项只决定能否补出本句的两个主语。true 问心先病，false 问肾为应。 -/
abbrev Input := Bool × Bool × Bool × Bool

def subject (x : Input) (i : Bool) := if i then x.2.1 else x.2.2.1
def trigger (r : Bool → Bool) (x : Input) (i : Bool) :=
  x.2.2.2 && (subject x i || r x.1)

def readings (r : Bool → Bool) := r = (fun _ => false) ∨ r = id ∨ r = (fun _ => true)

def probe (T : Input → Prop) (keep : Bool → Prop) (v : Bool) :=
  ∃ x i, T x ∧ keep i ∧ x.2.2.2 = true ∧ subject x i = false ∧ x.1 = v

theorem pair_iff (T : Input → Prop) (keep : Bool → Prop) (r s : Bool → Bool) :
    Core.image (fits T (trigger r)) (read keep) = Core.image (fits T (trigger s)) (read keep) ↔
    ∀ v, probe T keep v → r v = s v := by
  rw [retained_iff]
  constructor
  · rintro h _ ⟨x,i,ok,use,hit,miss,rfl⟩
    simpa only [trigger,hit,miss,Bool.false_or,Bool.true_and] using h x ok i use
  · intro h x ok i use
    by_cases hit : x.2.2.2 = true
    · by_cases yes : subject x i = true
      · simp [trigger,yes]
      · rw [trigger, trigger, h x.1 ⟨x,i,ok,use,hit,Bool.eq_false_iff.mpr yes,rfl⟩]
    · simp [trigger,Bool.eq_false_iff.mpr hit]

/-- 一种指涉状态只分开两组。要从可行答案集分清三读，恰须两种状态各有一个试验。 -/
theorem minimum (T : Input → Prop) (keep : Bool → Prop) :
    (∀ r s, readings r → readings s →
      Core.image (fits T (trigger r)) (read keep) =
      Core.image (fits T (trigger s)) (read keep) → r = s) ↔
      ∀ v, probe T keep v := by
  have k := Core.least readings (fun _ => ()) id (Y := fun _ : Bool => Bool)
    (fun i f => f i) (fun _ => True) (probe T keep)
    (fun _ _ _ _ _ a => funext fun i => a i trivial) (by
      rintro (_|_) _
      · refine ⟨id,fun _ => true,.inr (.inl rfl),.inr (.inr rfl),rfl,?_,?_⟩
        · exact fun e => Bool.noConfusion (congrFun e false)
        · rintro (_|_) h
          · exact (h rfl).elim
          · rfl
      · refine ⟨id,fun _ => false,.inr (.inl rfl),.inl rfl,rfl,?_,?_⟩
        · exact fun e => Bool.noConfusion (congrFun e true)
        · rintro (_|_) h
          · rfl
          · exact (h rfl).elim)
  simpa only [pair_iff, true_implies, id_eq] using k

/-- 不给两题域、给肾乘心，在两种指涉状态下只问同一后件即足。
    任何单一背景即使两项全读也不能同时分开三读。 -/
theorem two_contexts (i : Bool) :
    (∀ r s, readings r → readings s →
      Core.image (fits (fun x => x.2 = (false,false,true)) (trigger r)) (read (· = i)) =
      Core.image (fits (fun x => x.2 = (false,false,true)) (trigger s)) (read (· = i)) → r = s) ∧
    ∀ x : Input, ¬ (∀ r s, readings r → readings s →
      Core.image (fits (· = x) (trigger r)) (read (fun _ => True)) =
      Core.image (fits (· = x) (trigger s)) (read (fun _ => True)) → r = s) := by
  constructor
  · apply (minimum _ _).mpr
    exact fun v => ⟨(v,false,false,true),i,rfl,rfl,rfl,by simp [subject],rfl⟩
  · intro x h
    have all := (minimum _ _).mp h
    obtain ⟨a,_,rfl,_,_,_,no⟩ := all false
    obtain ⟨b,_,rfl,_,_,_,yes⟩ := all true
    exact Bool.noConfusion (no.symm.trans yes)

/-! 下面的 false 表示未给，不是明否。只要给定取值本身有其余条件的模型，
    正向补入这四项中的任何若干项都不会使已经必得的判断失效。 -/
theorem missing (T : Input → Prop) (x : Input) (ok : T x)
    (r : Bool → Bool) (hr : readings r) (a : Bool → Sign) :
    (∃ v : Input, (x.1 → v.1) ∧ (x.2.1 → v.2.1) ∧ (x.2.2.1 → v.2.2.1) ∧
      (x.2.2.2 → v.2.2.2) ∧ fits T (trigger r) (v,a)) ↔
    fits T (trigger r) (x,a) := by
  constructor
  · rintro ⟨v,h,c,k,t,_,give⟩
    refine ⟨ok,fun i hit => give i ?_⟩
    have mono : r x.1 → r v.1 := by
      rcases hr with rfl | rfl | rfl
      · exact id
      · exact h
      · exact id
    have side : subject x i → subject v i := by cases i <;> simp [subject] <;> assumption
    change trigger r x i = true at hit
    change trigger r v i = true
    simp only [trigger,Bool.and_eq_true,Bool.or_eq_true] at hit ⊢
    exact ⟨t hit.1,hit.2.imp side mono⟩
  · exact fun row => ⟨x,id,id,id,id,row⟩

/-! 核对 16 种给证和两个三值后件。确认色诊指涉时，第一项就是是否给受诊者。 -/
def cases144 : List (Input × Report) :=
  let b := [false,true]
  let a : List Sign := [none,some false,some true]
  b.flatMap fun p => b.flatMap fun c => b.flatMap fun k => b.flatMap fun t =>
    a.flatMap fun h => a.map fun r => ((p,c,k,t),h,r)

def accepts (r : Bool → Bool) (z : Input × Report) :=
  (!trigger r z.1 true || z.2.1 == some true) &&
    (!trigger r z.1 false || z.2.2 == some true)

theorem accepts_iff (r : Bool → Bool) (z : Input × Report) :
    accepts r z ↔ fits (fun _ => True) (trigger r) (z.1, fun i => if i then z.2.1 else z.2.2) := by
  cases h : trigger r z.1 false <;> cases k : trigger r z.1 true <;>
    simp [accepts,fits,Bool.forall_bool,h,k,and_comm]

theorem complete (z : Input × Report) : z ∈ cases144 := by
  rcases z with ⟨⟨p,c,k,t⟩,h,r⟩
  have bit (x : Bool) : x ∈ [false,true] := by cases x <;> decide
  have sign (x : Sign) : x ∈ [none,some false,some true] := by
    rcases x with _ | (_|_) <;> decide
  exact List.mem_flatMap.mpr ⟨p,bit _,List.mem_flatMap.mpr ⟨c,bit _,
    List.mem_flatMap.mpr ⟨k,bit _,List.mem_flatMap.mpr ⟨t,bit _,
    List.mem_flatMap.mpr ⟨h,sign _,List.mem_map.mpr ⟨r,sign _,rfl⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem counts :
    cases144.Nodup ∧ cases144.length = 144 ∧
    (cases144.filter (accepts (fun _ => false))).length = 104 ∧
    (cases144.filter (accepts id)).length = 92 ∧
    (cases144.filter (accepts (fun _ => true))).length = 80 := by decide

end MedicalHarness.Unified.Reference.FiveColours
