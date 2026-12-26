import MedicalHarness.Global.Joint

/-! 有向理论的全局反证。输入域在证明前规定。每项依据可由一组输入和一组开关表示。
支持集的向上闭包须对每一条生效规则封闭。发现一个反例只能证明一个方向。 -/
namespace MedicalHarness.Global.Joint

variable {A B : Type}

def Within (s t : A → Prop) := ∀ x, s x → t x

/-- 一条证书描述一个极小条件组。删去的条件没有被强行置反。 -/
def MinimalBad (bad : (B → Prop) → Prop) (g : B → Prop) :=
  bad g ∧ ∀ b, g b → ¬bad (fun a => g a ∧ a ≠ b)

def Covered (cores : (B → Prop) → Prop) (choice : B → Prop) :=
  ∃ c, cores c ∧ Within c choice

theorem minimal_iff {bad : (B → Prop) → Prop}
    (mono : ∀ g h, Within g h → bad g → bad h) (g : B → Prop) :
    MinimalBad bad g ↔ bad g ∧ ∀ h, Within h g → bad h → Within g h := by
  constructor
  · rintro ⟨b,m⟩
    refine ⟨b,?_⟩
    intro h sub hb x hx
    apply Classical.byContradiction
    intro n
    exact m x hx (mono h _ (fun y hy => ⟨sub y hy,fun e => n (e ▸ hy)⟩) hb)
  · rintro ⟨b,m⟩
    exact ⟨b,fun x hx h => (m _ (fun _ h' => h'.1) h x hx).2 rfl⟩

theorem cover_exact {bad : (B → Prop) → Prop}
    (mono : ∀ g h, Within g h → bad g → bad h)
    (domain : (B → Prop) → Prop) (cores : (B → Prop) → Prop)
    (minimal : ∀ g, cores g → MinimalBad bad g)
    (complete : ∀ choice, domain choice → bad choice → Covered cores choice)
    (x : B → Prop) (allowed : domain x) :
    (bad x ↔ Covered cores x) ∧
    (MinimalBad bad x ↔ cores x) := by
  constructor
  · exact ⟨complete x allowed,fun ⟨g,m,k⟩ => mono g x k (minimal g m).1⟩
  · refine ⟨?_,minimal x⟩
    intro h
    obtain ⟨g,m,k⟩ := complete x allowed h.1
    have rev := ((minimal_iff mono x).mp h).2 g k (minimal g m).1
    have eq : g = x := funext fun a => propext ⟨k a,rev a⟩
    exact eq ▸ m

/-- 上界可只计算指向拒绝条件的反向依赖闭包。每条能产生所需原子的规则均须回溯。 -/
def Relevant (laws : Law A → Prop) (cone : A → Prop) :=
  (∀ r, laws r → r.gives = none → contains cone r.needs) ∧
  ∀ r a, laws r → r.gives = some a → cone a → contains cone r.needs

theorem support_bound {laws : Law A → Prop} {given cone upper : A → Prop}
    (closed : Relevant laws cone)
    (seed : ∀ a, cone a → given a → upper a)
    (step : ∀ r a, laws r → r.gives = some a → cone a → contains upper r.needs → upper a)
    {x : A} (derived : Derived laws given x) (inside : cone x) : upper x := by
  induction derived with
  | input x h => exact seed x inside h
  | step r a hr ha _ ih =>
    exact step r a hr ha inside (fun y hy => ih y hy (closed.2 r a hr ha inside y hy))

/-- 没有包含任何登记冲突组，且支持表对每一个相关产生式封闭，即可反推有模型。
循环的上界不必最小，只要拒绝叶已全部覆盖。 -/
theorem no_uncovered {rules : Law A → Prop} {given cone upper : A → Prop}
    (closed : Relevant rules cone)
    (seed : ∀ a, cone a → given a → upper a)
    (step : ∀ r a, rules r → r.gives = some a → cone a → contains upper r.needs → upper a)
    (clear : ∀ r, rules r → r.gives = none → ¬contains upper r.needs) :
    Possible (fits rules given) := by
  apply (joint_iff rules given).mpr
  intro r hr hn h
  exact clear r hr hn (fun a ha =>
    support_bound closed seed step (h a ha) (closed.1 r hr hn a ha))

/-- 稀疏存储。一次扫描每个条件列的交集就同时检查所有实例。
    对任何项，其余输入上的值由同一份解释给出，禁止用缺列代替已知的否。 -/
def column (table : A → List Nat) (i : Nat) (a : A) := i ∈ table a

def backSubstitution (domain : List Nat) (table : A → List Nat) (laws : List (Law A)) :=
  ∀ r ∈ laws, ∀ i ∈ domain, (∀ a ∈ r.needs, i ∈ table a) → ∃ b, r.gives = some b ∧ i ∈ table b

theorem all_rows_iff (domain : List Nat) (table : A → List Nat) (laws : List (Law A)) :
    backSubstitution domain table laws ↔
    ∀ i ∈ domain, ∀ r ∈ laws, obey (column table i) r :=
  ⟨fun h i hi r hr => h r hr i hi,fun h r hr i hi => h i hi r hr⟩

theorem table_models {domain : List Nat} {table given : A → List Nat} {laws : List (Law A)}
    (back : backSubstitution domain table laws)
    (initial : ∀ a, ∀ i ∈ domain, i ∈ given a → i ∈ table a) :
    ∃ interpretation : Nat → A → Prop, ∀ i ∈ domain,
      fits (· ∈ laws) (column given i) (interpretation i) :=
  ⟨column table,fun i hi =>
    ⟨fun a => initial a i hi,(all_rows_iff domain table laws).mp back i hi⟩⟩

/-- 只要一例在全理论中不能补全，任意固定解释也不能使全部允许输入可扩展。 -/
theorem nonuniform {S Θ H : Type} {d : S → Prop} {f : Θ → S → H → Prop}
    (s : S) (allowed : d s) (bad : ∀ t h, ¬f t s h) :
    ¬Uniform d f := by
  rintro ⟨t,all⟩
  obtain ⟨h,seen⟩ := all s allowed
  exact bad t h seen

end MedicalHarness.Global.Joint
