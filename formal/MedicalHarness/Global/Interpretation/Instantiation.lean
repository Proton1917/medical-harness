import MedicalHarness.Global.Interpretation

/-! 对应 global_instantiation.py。绑定键由病例参数给定，同次处置内不能拼接
    其他病程或首服的证据。只有确知不影响局部后继的共享量才可合并再回代。 -/
namespace MedicalHarness.Global.Interpretation
open MedicalHarness.Global.Joint

variable {A K I : Type}

/-- 选择有作用域的前件时，全部证据必须在同一绑定内给出。 -/
theorem bound_guard_iff (env : K) (needed : List A) (facts : K × A → Prop) :
    contains facts (needed.map (Prod.mk env)) ↔
    ∀ a ∈ needed, facts (env,a) := by
  simp [contains]

/-- 处置绑定在同一患者、病程、发作、时间、决定之下再指定一次服药和该方。
    身份与时间分别编号，不由编号推出先后。 -/
structure Administration where
  decision : Decision
  doseEvent : Nat
  prescription : Concept .prescription
  preparation : Concept .preparation

theorem decision_separation (x y : K) (distinct : x ≠ y) (needed : List A)
    (a : A) (need : a ∈ needed) (facts : K × A → Prop) (missing : ¬facts (x,a)) :
    ¬contains (fun p => facts p ∨ p = (y,a)) (needed.map (Prod.mk x)) := by
  intro h
  have added := ((bound_guard_iff x needed _).mp h a need).resolve_left missing
  exact distinct (congrArg Prod.fst added)

/-- “有一列具备前件”和“把各列的前件并起来才齐”分开。 -/
theorem same_decision_ban (x y : K) (advice ban : A) (different : advice ≠ ban) :
    (∃ z, contains (fun p : K × A => p = (x,advice) ∨ p = (y,ban))
      ([advice,ban].map (Prod.mk z))) ↔ x = y := by
  simp [contains,different,Ne.symm different]

/-- 在任意列的合法局部解释上加入统一的真项。正反两项仍是独立的显式证据。 -/
def extend (localModel common : A → Prop) (a : A) := localModel a ∨ common a

/-- 一旦规则前件涉及共享量，其全部前件均须属于共享范围，并且该规则须
    已在共享赋值上通过。条件不满足时应重新联立求解，不能直接拼列。 -/
def Boundary (laws : Law A → Prop) (shared common : A → Prop) :=
  ∀ r, laws r → (∃ a ∈ r.needs, shared a) →
    contains shared r.needs ∧ obey common r

theorem shared_extension (laws : Law A → Prop) (shared common given m : A → Prop)
    (base : fits laws given m) (closed : Boundary laws shared common)
    (included : ∀ a, shared a → m a → common a)
    (fixed : ∀ a, common a → shared a) :
    fits laws given (extend m common) ∧
      ∀ a, shared a → (extend m common a ↔ common a) := by
  refine ⟨⟨fun a h => .inl (base.1 a h),?_⟩,
    fun a s => ⟨fun h => h.elim (included a s) id,Or.inr⟩⟩
  intro r hr ready
  by_cases h : ∃ a ∈ r.needs, shared a
  · obtain ⟨all,ok⟩ := closed r hr h
    obtain ⟨x,e,p⟩ := ok fun a ha => (ready a ha).elim (included a (all a ha)) id
    exact ⟨x,e,.inr p⟩
  · obtain ⟨x,e,p⟩ := base.2 r hr fun a ha =>
      (ready a ha).resolve_right (fun k => h ⟨a,ha,fixed a k⟩)
    exact ⟨x,e,.inl p⟩

theorem shared_signed (shared common m : Int → Prop)
    (base : Replay.consistent m) (ok : Replay.consistent common)
    (included : ∀ a, shared a → m a → common a)
    (fixed : ∀ a, common a → shared (-a)) :
    Replay.consistent (extend m common) := by
  rintro a (x|x) (y|y)
  · exact base a x y
  · exact ok a (included a (by simpa using fixed _ y) x) y
  · exact ok a x (included _ (fixed _ x) y)
  · exact ok a x y

/-- 跨列解码。共享原子只按其本身识别，局部原子按事先选定的对象参数识别。
    同一对象有多条输入列时，须另给局部赋值相合的证据。 -/
def identify (scope : I → K) (isShared : A → Bool) (i : I) (a : A) :
    Option K × A :=
  (if isShared a then none else some (scope i),a)

theorem shared_coherent (scope : I → K) (isShared : A → Bool) (v : I → A → Prop)
    (common : A → Prop)
    (fixed : ∀ i a, isShared a → (v i a ↔ common a))
    (same : ∀ i j, scope i = scope j → ∀ a, ¬isShared a → (v i a ↔ v j a)) :
    Coherent (identify scope isShared) v := by
  intro i j a b eq
  have e : a = b := congrArg Prod.snd eq
  subst b
  by_cases s : isShared a
  · exact (fixed i a s).trans (fixed j a s).symm
  · exact same i j (by simpa [identify,s] using eq) a s

end MedicalHarness.Global.Interpretation
