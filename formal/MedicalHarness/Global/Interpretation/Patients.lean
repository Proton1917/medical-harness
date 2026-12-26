import MedicalHarness.Global.Interpretation.Quantifiers

/-! 病者背景是对本次观察的显性试设。原输入、分支前件、一般病者身份均须在
    同一个模型中成立。带人参数的对象不因其类型自动取得病者身份。 -/
namespace MedicalHarness.Global.Interpretation.Patients
open MedicalHarness.Global.Joint

variable {A I J H N : Type}

def add (observed : A → Prop) (topic : A) (a : A) := observed a ∨ a = topic

theorem add_iff (rules : Law A → Prop) (observed : A → Prop) (topic : A) (m : A → Prop) :
    fits rules (add observed topic) m ↔ fits rules observed m ∧ m topic := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨⟨fun a k => g a (.inl k),h⟩,g topic (.inr rfl)⟩
  · rintro ⟨⟨g,h⟩,p⟩
    exact ⟨fun a k => k.elim (g a) (fun e => e.symm ▸ p),h⟩

/-- 求解端若保留了原模型的精确投影，限定本次身份及所需前件后仍保留同一投影。
    既有输入、已采纳的规则和其他背景均留在原理论内。 -/
theorem projection (T : Theory (A → Prop)) (U : Theory H) (decode : H → A → Prop)
    (exactly : ExactProjection T U decode) (topic : A) (branch : List A) :
    ExactProjection (fun m => T m ∧ m topic ∧ contains m branch)
      (fun h => U h ∧ decode h topic ∧ contains (decode h) branch) decode := by
  intro m
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨x,t,rfl⟩ := (exactly m).mp h
    exact ⟨x,⟨t,k⟩,rfl⟩
  · rintro ⟨x,⟨t,k⟩,rfl⟩
    exact ⟨(exactly _).mpr ⟨x,t,rfl⟩,k⟩

def input (observed : A → Prop) (topic : A) (branch : List A) (a : A) :=
  add observed topic a ∨ a ∈ branch

theorem reachable_iff (rules : Law A → Prop) (observed : A → Prop)
    (topic : A) (branch : List A) :
    Reachable (fits rules observed) (fun m => m topic ∧ contains m branch) ↔
      Safe rules (input observed topic branch) := by
  unfold input
  rw [← Joint.reachable_iff rules (add observed topic) branch]
  simp only [Reachable,add_iff,and_assoc]

/-- 原求解表示可带辅助变量。只把新增身份与分支拉回到同一赋值上检验。 -/
theorem encoded_iff (rules : Law A → Prop) (observed : A → Prop) (T : Theory H)
    (decode : H → A → Prop) (exactly : ExactProjection (fits rules observed) T decode)
    (topic : A) (branch : List A) :
    Reachable T (fun h => decode h topic ∧ contains (decode h) branch) ↔
      Safe rules (input observed topic branch) := by
  rw [← reachable_iff,projection_reachable exactly]
  rfl

/-- 所有启用来源和原先要求共存的实例仍须兑现。先把各见证固定在同一模型中，
    再与本次病者背景和观察合并。分支不能凭另一模型中的见证成立。 -/
theorem registry_iff {B R P : Type} (d : Binding.Registry B R P)
    (bind : Allocation P R B A) (p : P) (sent : Law A → Prop)
    (receipt : ∀ r, sent r ↔ issued d bind p r) (w : I → Witness A)
    (observed : A → Prop) (topic : A) (branch : List A) :
    (∃ m, (theory d bind).Models p m ∧ (∀ a, observed a → m a) ∧
      (∀ i, (w i).Realized m) ∧ m topic ∧ contains m branch) ↔
    ∃ x, Allowed w x ∧ Safe sent (input (initial w x observed) topic branch) := by
  have aux : ∀ x, input (initial w x observed) topic branch =
      initial w x (input observed topic branch) := by
    intro x
    funext a
    simp only [input,initial,add,or_assoc,or_left_comm,or_comm]
  simp only [aux]
  rw [← registry_combined d bind p sent receipt w (input observed topic branch)]
  refine exists_congr fun m => ?_
  constructor
  · rintro ⟨h,g,k,t,b⟩
    refine ⟨h,?_,k⟩
    rintro a ((e|rfl)|e)
    · exact g a e
    · exact t
    · exact b a e
  · rintro ⟨h,g,k⟩
    exact ⟨h,fun a e => g a (.inl (.inl e)),k,g _ (.inl (.inr rfl)),fun a e => g a (.inr e)⟩

/-- 明确已有同一病者身份的分支无需重复增加一次身份。 -/
theorem already_known (rules : Law A → Prop) (observed : A → Prop)
    (topic : A) (branch : List A)
    (known : Derived rules (fun a => observed a ∨ a ∈ branch) topic) :
    Safe rules (input observed topic branch) ↔
      Safe rules (fun a => observed a ∨ a ∈ branch) := by
  rw [← reachable_iff,← Joint.reachable_iff]
  constructor
  · exact fun ⟨m,h,_,k⟩ => ⟨m,h,k⟩
  · rintro ⟨m,⟨g,h⟩,k⟩
    refine ⟨m,⟨g,h⟩,?_,k⟩
    exact least (given := fun a => observed a ∨ a ∈ branch)
      ⟨fun a ha => ha.elim (g a) (k a),h⟩ known

def rejected (rules : Law A → Prop) (given : A → Prop) :=
  ∃ r, rules r ∧ r.gives = none ∧ contains (Derived rules given) r.needs

theorem rejection_iff (rules : Law A → Prop) (given : A → Prop) :
    ¬Safe rules given ↔ rejected rules given := by
  constructor
  · intro bad
    exact Classical.byContradiction fun h => bad fun r p n k => h ⟨r,p,n,k⟩
  · exact fun ⟨r,p,n,k⟩ h => h r p n k

/-- 失败要么由原来的拒绝条件见证，要么由同一有符号项的两面同时可导见证。
    缺少某项不能充当它的否定。 -/
theorem failure_iff (rules : Law Int → Prop) (observed : Int → Prop)
    (topic : Int) (branch : List Int) :
    let D := Derived (augment rules) (input observed topic branch)
    ¬Reachable (fits (augment rules) observed) (fun m => m topic ∧ contains m branch) ↔
      (∃ r, rules r ∧ r.gives = none ∧ contains D r.needs) ∨ ¬Replay.consistent D := by
  dsimp only
  rw [reachable_iff,rejection_iff]
  constructor
  · rintro ⟨r,h,n,k⟩
    rcases h with p|⟨a,rfl⟩
    · exact .inl ⟨r,p,n,k⟩
    · exact .inr fun ok => ok a (k a (by simp)) (k (-a) (by simp))
  · rintro (⟨r,h,n,k⟩|bad)
    · exact ⟨r,.inl h,n,k⟩
    · exact Classical.byContradiction fun no => bad fun a p n =>
        no ⟨_,.inr ⟨a,rfl⟩,rfl,by simp [contains,p,n]⟩

/-- 原模型和增补模型可使用不同的局部补全。每个公共量只允许一个取值。
    已知须共指的病例属性也应一并列入 shared。 -/
def agrees (shared value m : A → Prop) :=
  ∀ a, shared a → (m a ↔ value a)

def together (shared : A → Prop) (v : I → A → Prop) (w : J → A → Prop) :=
  ∃ value, (∀ i, agrees shared value (v i)) ∧ ∀ j, agrees shared value (w j)

def aligned (shared : A → Prop) (v : I → A → Prop) (w : J → A → Prop) :=
  ∀ i j a, shared a → (v i a ↔ w j a)

/-- 不预设原表和增补表都非空。分别核查表内及表间的一致性。 -/
theorem together_iff (shared : A → Prop) (v : I → A → Prop) (w : J → A → Prop) :
    together shared v w ↔ aligned shared v v ∧ aligned shared w w ∧ aligned shared v w := by
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨fun i j a p => (h i a p).trans (h j a p).symm,
           fun i j a p => (k i a p).trans (k j a p).symm,
           fun i j a p => (h i a p).trans (k j a p).symm⟩
  · rintro ⟨left,right,cross⟩
    refine ⟨fun a => (∃ i, v i a) ∨ ∃ j, w j a,?_,?_⟩
    · intro i a p
      exact ⟨fun h => .inl ⟨i,h⟩,fun h => h.elim
        (fun ⟨j,k⟩ => (left i j a p).mpr k) (fun ⟨j,k⟩ => (cross i j a p).mpr k)⟩
    · intro j a p
      exact ⟨fun h => .inr ⟨j,h⟩,fun h => h.elim
        (fun ⟨i,k⟩ => (cross i j a p).mp k) (fun ⟨i,k⟩ => (right i j a p).mp k)⟩

def canFix (rules : Law A → Prop) (shared value given : A → Prop) :=
  Safe (fixedLaws rules shared value) (fixedInput given shared value)

/-- 即使原表模型已选定，也只能固定其公共值。不得在各增补分支中分别重选。 -/
theorem extend_iff (rules : Law A → Prop) (shared value : A → Prop)
    (observed : J → A → Prop) (topic : A) (branch : J → List A) :
    (∃ w : J → A → Prop, ∀ j, fits rules (observed j) (w j) ∧ w j topic ∧
      contains (w j) (branch j) ∧ agrees shared value (w j)) ↔
      ∀ j, canFix rules shared value (input (observed j) topic (branch j)) := by
  constructor
  · rintro ⟨w,h⟩ j
    obtain ⟨m,p,b,k⟩ := h j
    have a := (add_iff _ _ _ _).mpr ⟨m,p⟩
    exact (joint_iff _ _).mp ⟨w j,(fixed_iff _ _ _ _ _).mpr
      ⟨⟨fun x hx => hx.elim (a.1 x) (b x),m.2⟩,k⟩⟩
  · intro h
    refine ⟨fun j => Derived (fixedLaws rules shared value)
      (fixedInput (input (observed j) topic (branch j)) shared value),?_⟩
    intro j
    obtain ⟨⟨g,r⟩,s⟩ := (fixed_iff _ _ _ _ _).mp (canonical (h j))
    exact ⟨⟨fun a k => g a (.inl (.inl k)),r⟩,g _ (.inl (.inr rfl)),
           fun a k => g a (.inr k),s⟩

/-- 允许重选原表的完整联合模型。存在同一个 value 才能合并。 -/
theorem merge_iff (rules : Law A → Prop) (shared : A → Prop)
    (old : I → A → Prop) (observed : J → A → Prop) (topic : A) (branch : J → List A) :
    (∃ v w, (∀ i, fits rules (old i) (v i)) ∧
      (∀ j, fits rules (observed j) (w j) ∧ w j topic ∧ contains (w j) (branch j)) ∧
      together shared v w) ↔
    ∃ value, (∀ i, canFix rules shared value (old i)) ∧
      ∀ j, canFix rules shared value (input (observed j) topic (branch j)) := by
  constructor
  · rintro ⟨v,w,h,k,value,left,right⟩
    refine ⟨value,fun i => (joint_iff _ _).mp
      ⟨v i,(fixed_iff _ _ _ _ _).mpr ⟨h i,left i⟩⟩,?_⟩
    exact (extend_iff _ _ _ _ _ _).mp
      ⟨w,fun j => ⟨(k j).1,(k j).2.1,(k j).2.2,right j⟩⟩
  · rintro ⟨value,left,right⟩
    obtain ⟨w,hw⟩ := (extend_iff _ _ _ _ _ _).mpr right
    have orig (i : I) := (fixed_iff _ _ _ _ _).mp (canonical (left i))
    exact ⟨_,w,fun i => (orig i).1,fun j => ⟨(hw j).1,(hw j).2.1,(hw j).2.2.1⟩,
      value,fun i => (orig i).2,fun j => (hw j).2.2.2⟩

/-- 只为区分两种量词次序而设的反例。false 表示一项公共判断，true 表示本次病者。
    原列要求该公共判断，另给一条禁止两者同真的约束。两列单验都有解。 -/
theorem separate_not_joint :
    let rules := fun r : Law Bool => r = ⟨[false,true],none⟩
    let shared := fun a => a = false
    let more := input (fun _ => False) true []
    Safe rules shared ∧ Safe rules more ∧
      ¬∃ value, canFix rules shared value shared ∧ canFix rules shared value more := by
  intro rules shared more
  have solo (a : Bool) : Safe rules (fun b => b = a) := by
    refine (joint_iff _ _).mp ⟨fun b => b = a,fun _ h => h,?_⟩
    rintro _ rfl h
    have ne : false ≠ true := by decide
    exact (ne ((h false (by simp)).trans (h true (by simp)).symm)).elim
  have eq : more = (fun b => b = true) := by
    funext b
    simp [more,input,add]
  refine ⟨solo false,eq.symm ▸ solo true,?_⟩
  rintro ⟨value,left,right⟩
  obtain ⟨l,u⟩ := (fixed_iff _ _ _ _ _).mp (canonical left)
  obtain ⟨r,v⟩ := (fixed_iff _ _ _ _ _).mp (canonical right)
  have old := (u false rfl).mp (l.1 false rfl)
  have first := (v false rfl).mpr old
  have second := r.1 true (.inl (.inr rfl))
  obtain ⟨_,e,_⟩ := r.2 ⟨[false,true],none⟩ rfl (by simp [contains,first,second])
  contradiction

/-- 称谓和出处只负责寻址。两处已对齐到同一观察且该观察在规则的允许域内，
    则另一处提供的病者身份及完整前件也须服从通则。合用不要求两个名称相同。 -/
theorem same_observation (refer : N → Event) (first second : N)
    (same : refer first = refer second) (domain : Event → Prop) (on : domain (refer first))
    (m : Event → A → Prop) (topic head : A) (body : List A)
    (rule : Quantifiers.each domain m ⟨topic :: body,some head⟩)
    (patient : m (refer second) topic) (seen : contains (m (refer second)) body) :
    m (refer first) head := by
  rw [← same] at patient seen
  obtain ⟨a,e,h⟩ := rule _ on (by simp [contains] at seen ⊢; exact ⟨patient,seen⟩)
  exact (Option.some.inj e).symm ▸ h

/-- 同一个人可以只在这次观察是病者，另一人也可没有病者身份。
    只用“人”作前件会在后两处产生额外结论。 -/
theorem person_not_patient (x y z : Event)
    (same : x.episode.course.person = y.episode.course.person)
    (different : x.episode ≠ y.episode)
    (other : x.episode.course.person ≠ z.episode.course.person) :
    ∃ human patient result : Event → Prop,
      (∀ e, patient e → human e) ∧ (∀ e, patient e → result e) ∧
      human x ∧ patient x ∧ human y ∧ ¬patient y ∧ human z ∧ ¬patient z ∧
      ¬(∀ e, human e → result e) := by
  let human := fun e : Event =>
    e.episode.course.person = x.episode.course.person ∨ e.episode.course.person = z.episode.course.person
  let patient := fun e : Event => e.episode = x.episode
  exact ⟨human,patient,patient,fun e h => .inl (congrArg (fun p : Episode => p.course.person) h),
         fun _ h => h,.inl rfl,rfl,.inl same.symm,Ne.symm different,.inr rfl,
         fun h => other (congrArg (fun p : Episode => p.course.person) h.symm),
         fun h => different (h y (.inl same.symm)).symm⟩

end MedicalHarness.Global.Interpretation.Patients
