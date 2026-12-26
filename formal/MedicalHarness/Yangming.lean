import Std

/-! 《伤寒论》〈辨陽明病脈證並治第八〉第 179、180 条。 -/
namespace MedicalHarness.Yangming

universe u

/-- 同一时点的三个独立判断。两句暂用同一个 G。 -/
structure Terms (α : Type u) where
  Y : α → Prop
  Z : α → Prop
  G : α → Prop

variable {α : Type u} (m : Terms α)

def Classified := ∀ x, m.Z x → m.Y x
def Necessary179 := ∀ x, m.Z x → m.G x
def Sufficient179 := ∀ x, m.G x → m.Z x
def Necessary180 := ∀ x, m.Y x → m.G x
def Sufficient180 := ∀ x, m.G x → m.Y x

def Q := ∀ x, m.Y x ↔ m.Z x
def D := ∃ x, m.Y x ∧ ¬m.Z x

def GroupA := Classified m ∧ Necessary179 m ∧ Sufficient179 m ∧
  Necessary180 m ∧ Sufficient180 m

/-- 两点 a = true，b = false。在重合模型中三谓词都只在 a 成立。 -/
def coincident : Terms Bool := ⟨(· = true), (· = true), (· = true)⟩

theorem groupA_model : GroupA coincident ∧ coincident.Z true ∧ Q coincident :=
  ⟨⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩,
    rfl, fun _ => Iff.rfl⟩

/-- 即使不使用非空性也能逐点推出范围相同。 -/
theorem scope_of_directions (sub : Classified m) (yg : Necessary180 m)
    (gz : Sufficient179 m) : Q m :=
  fun x => ⟨fun y => gz x (yg x y), sub x⟩

theorem groupA_scope (h : GroupA m) : Q m :=
  scope_of_directions m h.1 h.2.2.2.1 h.2.2.1

/-- 为了排除 D，只用到正向链，不需要分类包含。 -/
theorem no_difference (yg : Necessary180 m) (gz : Sufficient179 m) : ¬D m := by
  rintro ⟨x, y, nz⟩
  exact nz (gz x (yg x y))

theorem groupA_conflict (h : GroupA m) (d : D m) : False :=
  no_difference m h.2.2.2.1 h.2.2.1 d

-- 乙删去 G → Z，丙删去 G → Y，丁删去 Y → G。
def GroupB := Classified m ∧ Necessary179 m ∧ Necessary180 m ∧ Sufficient180 m
def GroupC := Classified m ∧ Necessary179 m ∧ Sufficient179 m ∧ Necessary180 m
def GroupD := Classified m ∧ Necessary179 m ∧ Sufficient179 m ∧ Sufficient180 m

theorem other_groups_coincident :
    GroupB coincident ∧ GroupC coincident ∧ GroupD coincident ∧
    coincident.Z true ∧ Q coincident := by
  obtain ⟨⟨sub, zg, gz, yg, gy⟩, z, q⟩ := groupA_model
  exact ⟨⟨sub, zg, yg, gy⟩, ⟨sub, zg, gz, yg⟩, ⟨sub, zg, gz, gy⟩, z, q⟩

theorem groupC_scope (h : GroupC m) : Q m :=
  scope_of_directions m h.1 h.2.2.2 h.2.2.1

/-- 甲、乙、丁可由另两条蕴含恢复分类包含。 -/
theorem classified_of_directions (zg : Necessary179 m) (gy : Sufficient180 m) :
    Classified m := fun x z => gy x (zg x z)

/-- 丙若再去掉分类包含，可能有 Z 而没有 Y。 -/
theorem groupC_without_classification :
    ∃ t : Terms Bool, Necessary179 t ∧ Sufficient179 t ∧ Necessary180 t ∧
      ¬Classified t ∧ ¬Q t := by
  refine ⟨⟨(· = true), fun _ => True, fun _ => True⟩, fun _ => id, fun _ => id,
    fun _ _ => trivial, ?_, ?_⟩
  · exact fun sub => Bool.false_ne_true (sub false trivial)
  · exact fun q => Bool.false_ne_true ((q false).mpr trivial)

/-- 固定 Y、Z 及 a 的取值，只改变 b 处的 G。 -/
def modelB : Terms Bool := ⟨fun _ => True, (· = true), fun _ => True⟩
def modelD : Terms Bool := ⟨fun _ => True, (· = true), (· = true)⟩

def Witness (x : α) := m.Y x ∧ ¬m.Z x

theorem difference_refutes_scope (d : D m) : ¬Q m := by
  obtain ⟨x, y, nz⟩ := d
  exact fun q => nz ((q x).mp y)

theorem groupB_model :
    GroupB modelB ∧ modelB.Z true ∧ Witness modelB false ∧ D modelB ∧ ¬Q modelB := by
  have b : Witness modelB false := ⟨trivial, Bool.false_ne_true⟩
  have d : D modelB := ⟨false, b⟩
  exact ⟨⟨fun _ _ => trivial, fun _ _ => trivial, fun _ => id, fun _ => id⟩,
    rfl, b, d, difference_refutes_scope modelB d⟩

theorem groupD_model :
    GroupD modelD ∧ modelD.Z true ∧ Witness modelD false ∧ D modelD ∧ ¬Q modelD := by
  have b : Witness modelD false := ⟨trivial, Bool.false_ne_true⟩
  have d : D modelD := ⟨false, b⟩
  exact ⟨⟨fun _ _ => trivial, fun _ => id, fun _ => id, fun _ _ => trivial⟩,
    rfl, b, d, difference_refutes_scope modelD d⟩

theorem groupB_witness_g (h : GroupB m) {x : α} (b : Witness m x) : m.G x :=
  h.2.2.1 x b.1

theorem groupD_witness_not_g (h : GroupD m) {x : α} (b : Witness m x) : ¬m.G x :=
  fun g => b.2 (h.2.2.1 x g)

/-- 若第 179 条另用一个胃家实谓词，两句都读成定义也可以有区别实例。 -/
theorem separate_senses :
    ∃ g179 : Bool → Prop, Classified modelB ∧ (∀ x, modelB.Z x ↔ g179 x) ∧
      (∀ x, modelB.Y x ↔ modelB.G x) ∧ ¬g179 false ∧ modelB.G false ∧ D modelB :=
  ⟨(· = true), groupB_model.1.1, fun _ => Iff.rfl, fun _ => Iff.rfl,
    Bool.false_ne_true, trivial, groupB_model.2.2.2.1⟩

/-! 第 179 条的另外两个名称。包含、三类各有实例、互斥和穷尽分别声明。 -/
structure Names (α : Type u) where
  taiyang : α → Prop
  shaoyang : α → Prop

variable (n : Names α)

def Included := Classified m ∧ (∀ x, n.taiyang x → m.Y x) ∧
  (∀ x, n.shaoyang x → m.Y x)
def InhabitedKinds := (∃ x, n.taiyang x) ∧ (∃ x, m.Z x) ∧ (∃ x, n.shaoyang x)
def Exclusive := (∀ x, n.taiyang x → ¬m.Z x) ∧ (∀ x, n.shaoyang x → ¬m.Z x) ∧
  (∀ x, n.taiyang x → ¬n.shaoyang x)
def Exhaustive := ∀ x, m.Y x → n.taiyang x ∨ m.Z x ∨ n.shaoyang x

/-- 三类可在同一点重叠，即使穷尽也不能推出 D。 -/
def overlapping : Names Bool := ⟨(· = true), (· = true)⟩

theorem overlap_model :
    GroupA coincident ∧ Included coincident overlapping ∧
    InhabitedKinds coincident overlapping ∧ Exhaustive coincident overlapping ∧
    ¬Exclusive coincident overlapping ∧ ¬D coincident :=
  ⟨groupA_model.1, ⟨fun _ => id, fun _ => id, fun _ => id⟩,
    ⟨⟨true, rfl⟩, ⟨true, rfl⟩, ⟨true, rfl⟩⟩, fun _ y => .inl y,
    fun ex => ex.1 true rfl rfl, groupA_conflict coincident groupA_model.1⟩

def emptyNames : Names Bool := ⟨fun _ => False, fun _ => False⟩

/-- 缺少另外两类的实例时，互斥和穷尽也能与范围相同共存。 -/
theorem empty_others_model :
    ∃ k : Names Bool, Included coincident k ∧ Exclusive coincident k ∧
      Exhaustive coincident k ∧ ¬InhabitedKinds coincident k ∧ ¬D coincident := by
  refine ⟨emptyNames, ⟨fun _ => id, fun _ => False.elim,
    fun _ => False.elim⟩, ⟨fun _ => False.elim, fun _ => False.elim, fun _ => False.elim⟩,
    fun _ y => .inr (.inl y), ?_, groupA_conflict coincident groupA_model.1⟩
  rintro ⟨⟨_, impossible⟩, _⟩
  exact impossible

/-- 任一分名只要有实例、归入 Y 且与 Z 相斥即可。 -/
theorem one_distinct_kind (kind : α → Prop) (has : ∃ x, kind x)
    (sub : ∀ x, kind x → m.Y x) (apart : ∀ x, kind x → ¬m.Z x) : D m := by
  obtain ⟨x, hx⟩ := has
  exact ⟨x, sub x hx, apart x hx⟩

theorem distinct_kinds (sub : Included m n) (has : InhabitedKinds m n)
    (ex : Exclusive m n) : D m :=
  one_distinct_kind m n.taiyang has.1 sub.2.1 ex.1

theorem groupA_distinct_conflict (h : GroupA m) (sub : Included m n)
    (has : InhabitedKinds m n) (ex : Exclusive m n) : False :=
  groupA_conflict m h (distinct_kinds m n sub has ex)

/-- 三个不同的点分别承载三个分名，乙组容许这样的划分。 -/
def partitioned : Terms (Option Bool) := ⟨fun _ => True, (· = none), fun _ => True⟩
def others : Names (Option Bool) := ⟨(· = some true), (· = some false)⟩

theorem partition_model :
    GroupB partitioned ∧ Included partitioned others ∧ InhabitedKinds partitioned others ∧
    Exclusive partitioned others ∧ Exhaustive partitioned others ∧ D partitioned := by
  refine ⟨⟨fun _ _ => trivial, fun _ _ => trivial, fun _ => id, fun _ => id⟩,
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩,
    ⟨⟨some true, rfl⟩, ⟨none, rfl⟩, ⟨some false, rfl⟩⟩, ?_, ?_,
    ⟨some true, trivial, by intro h; cases h⟩⟩
  · refine ⟨?_, ?_, ?_⟩ <;> rintro _ rfl h <;> cases h
  · intro x _
    cases x with
    | none => exact .inr (.inl rfl)
    | some b =>
      cases b
      · exact .inr (.inr rfl)
      · exact .inl rfl

/-- 不要求归入 Y 时，两个分名的实例可以都在 Y 外。 -/
def narrow : Terms (Option Bool) := ⟨(· = none), (· = none), (· = none)⟩

theorem outside_model :
    GroupA narrow ∧ InhabitedKinds narrow others ∧ Exclusive narrow others ∧
    Exhaustive narrow others ∧ ¬Included narrow others ∧ ¬D narrow := by
  have h : GroupA narrow := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩
  refine ⟨h, partition_model.2.2.1, partition_model.2.2.2.1, fun _ y => .inr (.inl y),
    fun sub => ?_, groupA_conflict narrow h⟩
  have bad : some true = none := sub.2.1 (some true) rfl
  cases bad

def fourStates : Terms (Bool × Bool) := ⟨fun _ => True, (· = (true, true)), fun _ => True⟩
def partialNames : Names (Bool × Bool) := ⟨(· = (false, true)), (· = (true, false))⟩

/-- 多加一个不属三类的阳明状态，区别实例仍在。 -/
theorem nonexhaustive_model :
    ∃ (t : Terms (Bool × Bool)) (k : Names (Bool × Bool)), GroupB t ∧ Included t k ∧
      InhabitedKinds t k ∧ Exclusive t k ∧ ¬Exhaustive t k ∧ D t := by
  let t := fourStates
  let k := partialNames
  have sub : Included t k := ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  have has : InhabitedKinds t k :=
    ⟨⟨(false, true), rfl⟩, ⟨(true, true), rfl⟩, ⟨(true, false), rfl⟩⟩
  have ex : Exclusive t k := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro _ rfl h <;> cases h
  refine ⟨t, k, ⟨sub.1, fun _ _ => trivial, fun _ => id, fun _ => id⟩,
    sub, has, ex, ?_, distinct_kinds t k sub has ex⟩
  intro cover
  rcases cover (false, false) trivial with h | h | h <;> cases h

end MedicalHarness.Yangming
