import MedicalHarness.Unified.Projection

/-! 一个病史上的共同赋值。各家可共用某个已核实的坐标，也可用各自不同的坐标。
未被任何一家直接看见的通路单独消元。这里的谓词是明确的约束，不用真假标签
指代原文。自由取值与运算规则须在输入前给出。 -/
namespace MedicalHarness.Unified.Unification

open Global Projection

variable {I A : Type}

/-- k 是已读定的实例化签名。人、次、部位及说法都可在 A 中作进一步区分。
    局部谓词只读自己能看见的部分。bridge 只收那些需要额外证据的律。 -/
structure Family (I A : Type) where
  visible : I → A → Prop
  theory : I → (A → Prop) → Prop
  bridge : System A

abbrev Row (I A : Type) := I → A → Prop

def view (k : Family I A) (v : A → Prop) : Row I A :=
  fun i a => k.visible i a ∧ v a

def shared (r : Row I A) (a : A) := ∃ i, r i a

def compatible (k : Family I A) (r : Row I A) :=
  (∀ i, k.theory i (r i)) ∧ (∀ i a, r i a → k.visible i a) ∧
  ∀ i j a, k.visible i a → k.visible j a → (r i a ↔ r j a)

def fits (k : Family I A) (v : A → Prop) :=
  (∀ i, k.theory i (view k v i)) ∧ models k.bridge v

def hidden (k : Family I A) (xs : List A) :=
  ∀ a, a ∈ xs ↔ ¬∃ i, k.visible i a

/-- 这是独立给出的对应在可见语言中的限制。没有把候选统一模型的像当成条件。 -/
def admissible (k : Family I A) (xs : List A) (r : Row I A) :=
  compatible k r ∧ models (project k.bridge xs) (shared r)

theorem recover (k : Family I A) (r : Row I A) (ok : compatible k r) :
    view k (shared r) = r := by
  funext i a
  apply propext
  exact ⟨fun ⟨vis,j,h⟩ => (ok.2.2 j i a (ok.2.1 j a h) vis).mp h,
    fun h => ⟨ok.2.1 i a h,i,h⟩⟩

theorem forget (k : Family I A) (v : A → Prop) (ok : fits k v) :
    compatible k (view k v) :=
  ⟨ok.1,fun _ _ h => h.1,fun _ _ _ i j => ⟨fun t => ⟨j,t.2⟩,fun t => ⟨i,t.2⟩⟩⟩

theorem disappears (s : System A) (xs : List A) (x : A) (h : x ∈ xs)
    (c : Clause A) (t : project s xs c) : untouched x c := by
  induction xs generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with sameKey|later
    · subst y
      suffices preserved : ∀ d : System A, (∀ q, d q → untouched x q) →
          project d ys c → untouched x c by
        apply preserved (remove x s) _ t
        rintro _ ⟨_,⟨_,ok⟩|⟨_,_,_,_,_,_,_,_,rfl⟩⟩
        · exact ok
        · exact fun _ a => a.1 rfl
      clear t ih h
      induction ys with
      | nil => exact fun _ ok h => ok c h
      | cons z zs step =>
        intro d old next
        apply step (remove z d) _ next
        rintro _ ⟨_,⟨h,_⟩|⟨p,q,hp,_,_,hq,_,_,rfl⟩⟩
        · exact old _ h
        · exact fun b v => v.2.elim (old p hp b) (old q hq b)
    · exact ih _ later t

theorem to_table (s : System A) (xs : List A) (m : A → Prop) (h : models s m) :
    models (project s xs) m := by
  induction xs generalizing s with
  | nil => exact h
  | cons x tail ih => exact ih (remove x s) (forward x s m h)

theorem reconstruct (k : Family I A) (xs : List A) (partition : hidden k xs)
    (r : Row I A) (ok : admissible k xs r) :
    let v := restore k.bridge xs (shared r)
    fits k v ∧ view k v = r := by
  obtain ⟨valid,kept⟩ := construction k.bridge xs (shared r) ok.2
  have eq : view k (restore k.bridge xs (shared r)) = r := by
    refine Eq.trans ?_ (recover k r ok.1)
    funext i a
    apply propext
    by_cases h : k.visible i a
    · have hv : a ∉ xs := fun t => (partition a).mp t ⟨i,h⟩
      simp only [view,kept a hv]
    · simp [view,h]
  exact ⟨⟨by rw [eq]; exact ok.1.1,valid⟩,eq⟩

/-- 同时拼成整组，包含任意局部语句和局部模型之间的依赖。 -/
theorem simultaneous (k : Family I A) (xs : List A) (partition : hidden k xs) :
    ExactProjection (admissible k xs) (fits k) (view k) := by
  intro r
  constructor
  · exact fun ok => ⟨_,reconstruct k xs partition r ok⟩
  · rintro ⟨v,ok,rfl⟩
    refine ⟨forget k v ok,?_⟩
    intro c hc
    obtain ⟨a,b,t,e⟩ := to_table k.bridge xs v ok.2 c hc
    have seen : ∃ i, k.visible i a := Classical.byContradiction fun hn =>
      disappears k.bridge xs a ((partition a).mpr hn) c hc b t
    obtain ⟨i,hi⟩ := seen
    exact ⟨a,b,t,Iff.trans ⟨fun ⟨_,_,p⟩ => p,fun p => ⟨i,hi,p⟩⟩ e⟩

def supported (k : Family I A) (xs : List A) (i : I) (m : A → Prop) :=
  ∃ r, admissible k xs r ∧ r i = m

def whole (k : Family I A) (i : I) (m : A → Prop) :=
  k.theory i m ∧ ∀ a, m a → k.visible i a

theorem one (k : Family I A) (xs : List A) (partition : hidden k xs) (i : I) :
    ExactProjection (supported k xs i) (fits k) (fun v => view k v i) := by
  intro m
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨v,hv,e⟩ := (simultaneous k xs partition r).mp h
    exact ⟨v,hv,congrFun e i⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,(simultaneous k xs partition _).mpr ⟨v,h,rfl⟩,rfl⟩

theorem upper (k : Family I A) (xs : List A) (i : I) (m : A → Prop)
    (h : supported k xs i m) : whole k i m := by
  obtain ⟨r,ok,rfl⟩ := h
  exact ⟨ok.1.1 i,ok.1.2.1 i⟩

/-- 候选可有完全不同的潜变量。只要求它的各项判断保持指定的释义与依据。 -/
structure Reading (k : Family I A) (M : Type) where
  accepts : M → Prop
  assign : M → A → Prop
  observe : M → Row I A
  localSound : ∀ u, accepts u → ∀ i, k.theory i (observe u i)
  meanings : ∀ u, accepts u → ∀ i a, observe u i a ↔ k.visible i a ∧ assign u a
  respects : ∀ u, accepts u → models k.bridge (assign u)

variable {M : Type}

theorem largest (k : Family I A) (xs : List A) (partition : hidden k xs)
    (r : Reading k M) (u : M) (h : r.accepts u) :
    admissible k xs (r.observe u) := by
  have e : view k (r.assign u) = r.observe u :=
    funext fun i => funext fun a => propext (r.meanings u h i a).symm
  exact (simultaneous k xs partition _).mpr
    ⟨_,⟨by rw [e]; exact r.localSound u h,r.respects u h⟩,e⟩

theorem obstruction (k : Family I A) (xs : List A) (partition : hidden k xs)
    (i : I) (m : A → Prop) (localOk : whole k i m) (lost : ¬supported k xs i m)
    (r : Reading k M) : ¬ExactProjection (whole k i) r.accepts (fun u => r.observe u i) := by
  intro exactAt
  obtain ⟨u,h,e⟩ := (exactAt m).mp localOk
  exact lost ⟨_,largest k xs partition r u h,e⟩

theorem full_iff (k : Family I A) (xs : List A) (h : hidden k xs) (i : I) :
    ExactProjection (whole k i) (fits k) (fun v => view k v i) ↔
    ∀ m, whole k i m → supported k xs i m := by
  constructor
  · exact fun p m ok => (one k xs h i m).mpr ((p m).mp ok)
  · intro all m
    exact Iff.trans ⟨all m,upper k xs i m⟩ (one k xs h i m)

/-- 无论隐藏机制如何加细，保留同一组答案的准确边界只看联合纤维。
    例如一组问题既可包括病类也可包括实施、撤禁和病程顺序。 -/
theorem questions {Y : Type} (k : Family I A) (xs : List A) (h : hidden k xs)
    (i : I) (answer : (A → Prop) → Y) :
    (∀ y, (∃ v, fits k v ∧ answer (view k v i) = y) ↔
      ∃ m, whole k i m ∧ answer m = y) ↔
    ∀ m, whole k i m → ∃ n, supported k xs i n ∧ answer m = answer n := by
  constructor
  · intro eq m hm
    obtain ⟨v,hv,e⟩ := (eq _).mpr ⟨m,hm,rfl⟩
    exact ⟨_,(one k xs h i _).mpr ⟨v,hv,rfl⟩,e.symm⟩
  · intro all y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨_,upper k xs i _ ((one k xs h i _).mpr ⟨v,hv,rfl⟩),rfl⟩
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨n,hn,e⟩ := all m hm
      obtain ⟨v,hv,rfl⟩ := (one k xs h i n).mp hn
      exact ⟨v,hv,e.symm⟩

/-- 全部读取来自同一组 θ。若两条病历共享看不见的变量，它们在这里是同一个 s。 -/
theorem same_parameter {Θ S : Type} (ks : Θ → Family I A) (hide : Θ → List A)
    (ok : ∀ t, hidden (ks t) (hide t)) (choose : Θ → Prop) (domain : S → Prop)
    (evidence : S → Row I A → Prop) :
    (∃ t, choose t ∧ ∀ s, domain s → ∃ v, fits (ks t) v ∧ evidence s (view (ks t) v)) ↔
    ∃ t, choose t ∧ ∀ s, domain s → ∃ r, admissible (ks t) (hide t) r ∧ evidence s r := by
  constructor
  · rintro ⟨t,h,all⟩
    refine ⟨t,h,fun s hs => ?_⟩
    obtain ⟨v,p,e⟩ := all s hs
    exact ⟨_,(simultaneous _ _ (ok t) _).mpr ⟨v,p,rfl⟩,e⟩
  · rintro ⟨t,h,all⟩
    refine ⟨t,h,fun s hs => ?_⟩
    obtain ⟨r,p,e⟩ := all s hs
    obtain ⟨v,hv,rfl⟩ := (simultaneous _ _ (ok t) _).mp p
    exact ⟨_,hv,e⟩

end MedicalHarness.Unified.Unification
