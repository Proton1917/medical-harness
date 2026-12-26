import MedicalHarness.Global.Interpretation.Regions

/-! 同一观察上的多套分类。系统之间只共用临床对象和明确给出的对应。
    标签是关系的参数，不充当患者、病程或症候的替代编码。 -/
namespace MedicalHarness.Global.Interpretation.Classification
open MedicalHarness.Global.Interpretation.Regions

structure Observation (Feature : Type) where
  event : Event
  instant : Nat
  evidence : Evidence Feature

/-- 共用观察域 S。每个系统 i 有自己的标签域 L i。 -/
abbrev View (S I : Type) (L : I → Type) := (i : I) → S → L i → Prop

structure Result (S I : Type) (L : I → Type) where
  state : S
  member : (i : I) → L i → Prop

variable {S I : Type} {L K : I → Type}

/-- 正反条件指已给齐本条全部前件和例外排除的证据。未定项保留所有相容补值。 -/
def Accepts (base : Theory S) (yes no : View S I L) (r : Result S I L) :=
  base r.state ∧ ∀ i a, (yes i r.state a → r.member i a) ∧
    (no i r.state a → ¬r.member i a)

def Clinical (base : Theory S) (yes no : View S I L) (s : S) :=
  base s ∧ ∀ i a, yes i s a → ¬no i s a

theorem clinical_projection (base : Theory S) (yes no : View S I L) :
    ExactProjection (Clinical base yes no) (Accepts base yes no) Result.state := by
  intro s
  constructor
  · rintro ⟨h,ok⟩
    exact ⟨⟨s,fun i => yes i s⟩,⟨h,fun i a => ⟨id,fun n p => ok i a p n⟩⟩,rfl⟩
  · rintro ⟨⟨_,v⟩,⟨h,m⟩,rfl⟩
    exact ⟨h,fun i a p n => (m i a).2 n ((m i a).1 p)⟩

theorem observation_preserved (base : Theory S) (yes no : View S I L)
    (ok : ∀ s, base s → ∀ i a, yes i s a → ¬no i s a) (goal : Theory S) :
    Forced base goal ↔ Forced (Accepts base yes no) (goal ∘ Result.state) := by
  have eq : base = Clinical base yes no :=
    funext fun s => propext ⟨fun h => ⟨h,ok s h⟩,And.left⟩
  exact Iff.trans (Iff.of_eq (congrArg (fun t => Forced t goal) eq)) (projection_forced (clinical_projection base yes no) goal)

/-- 两个标签可来自同一系统，也可来自不同系统。共存见证不要求删去其他归属。 -/
theorem joint_labels {base : Theory S} {yes no : View S I L} {s : S}
    (ok : Clinical base yes no s) {i j : I} {a : L i} {b : L j}
    (pa : yes i s a) (pb : yes j s b) :
    ∃ r, Accepts base yes no r ∧ r.state = s ∧ r.member i a ∧ r.member j b := by
  obtain ⟨r,h,e⟩ := (clinical_projection base yes no s).mp ok
  subst s
  exact ⟨r,h,rfl,(h.2 _ _).1 pa,(h.2 _ _).1 pb⟩

/-- 同标签向量最多恢复到同类观察的集合。恢复整个状态需要分类映射单射。 -/
theorem recover_iff {L' : Type} [Nonempty S] (labels : S → L' → Prop) :
    (∃ read : (L' → Prop) → S, Function.LeftInverse read labels) ↔
    Function.Injective labels := by
  classical
  constructor
  · rintro ⟨read,h⟩ x y e
    exact (h x).symm.trans ((congrArg read e).trans (h y))
  · intro unique
    let read := fun v => if h : ∃ s, labels s = v then Classical.choose h else Classical.choice (inferInstance : Nonempty S)
    refine ⟨read,fun x => unique ?_⟩
    have p : ∃ s, labels s = labels x := ⟨x,rfl⟩
    simp only [read,dif_pos p]
    exact Classical.choose_spec p

theorem no_recovery {L' : Type} (labels : S → L' → Prop) {x y : S}
    (diff : x ≠ y) (same : ∀ a, labels x a ↔ labels y a) :
    ¬∃ read : (L' → Prop) → S, Function.LeftInverse read labels := by
  have : Nonempty S := ⟨x⟩
  exact fun h => diff ((recover_iff labels).mp h (funext fun a => propext (same a)))

/-- 在共同适用域内，要把目标类的所有单向后果用于来源类，恰好需要此方向的包含。
    它既不给出反向对应，也不将别的适用域带来。 -/
theorem transfer_iff (v : View S I L) (domain : Region S)
    (i j : I) (a : L i) (b : L j) :
    Forward domain (fun s => v i s a) (fun s => v j s b) ↔
    ∀ goal : Region S, Forward domain (fun s => v j s b) goal →
      Forward domain (fun s => v i s a) goal :=
  ⟨fun h _ rule => inherit_forward rule h,fun h => h _ (fun _ _ => id)⟩

/-- 共享医学判断的键。作用对象与含义独立于分类名，时点与发作必须明确对齐。 -/
structure Target (Subject Meaning : Type) where
  event : Event
  instant : Nat
  subject : Subject
  meaning : Meaning

theorem conflict_iff {Subject Meaning : Type} (x y : Target Subject Meaning) (p n : Prop) :
    (∃ m : Target Subject Meaning → Prop, (p → m x) ∧ (n → ¬m y)) ↔
    ¬(x = y ∧ p ∧ n) := by
  constructor
  · rintro ⟨m,a,b⟩ ⟨rfl,h,k⟩
    exact b k (a h)
  · intro h
    exact ⟨fun z => z = x ∧ p,fun a => ⟨rfl,a⟩,fun b k => h ⟨k.1.symm,k.2,b⟩⟩

theorem distinct_stages {Subject Meaning : Type} (event : Event) (s : Subject) (v : Meaning)
    {early late : Nat} (order : early < late) :
    ∃ m : Target Subject Meaning → Prop, m ⟨event,early,s,v⟩ ∧ ¬m ⟨event,late,s,v⟩ :=
  ⟨fun t => t.instant = early,rfl,Ne.symm (Nat.ne_of_lt order)⟩

/-- 各套术语可独立作任意双射。映射及其逆都须给定，不能以多对一替换冒充改名。 -/
structure Rename (L K : I → Type) where
  encode : (i : I) → L i → K i
  decode : (i : I) → K i → L i
  left : ∀ i, Function.LeftInverse (decode i) (encode i)
  right : ∀ i, Function.LeftInverse (encode i) (decode i)

def relabel (f : Rename L K) (v : View S I L) : View S I K :=
  fun i x b => v i x (f.decode i b)

def change (f : Rename L K) (r : Result S I L) : Result S I K :=
  ⟨r.state,fun i b => r.member i (f.decode i b)⟩

def restore (f : Rename L K) (r : Result S I K) : Result S I L :=
  ⟨r.state,fun i a => r.member i (f.encode i a)⟩

theorem relabel_member (f : Rename L K) (v : View S I L) (i : I) (x : S) (a : L i) :
    relabel f v i x (f.encode i a) ↔ v i x a := by
  simp [relabel,f.left i a]

theorem rename_projection (f : Rename L K) (base : Theory S) (yes no : View S I L) :
    ExactProjection (Accepts base yes no) (Accepts base (relabel f yes) (relabel f no))
      (restore f) := by
  intro r
  constructor
  · intro h
    refine ⟨change f r,⟨h.1,fun i b => h.2 i (f.decode i b)⟩,?_⟩
    cases r with
    | mk s v =>
      simp only [restore,change]
      have eq : (fun i a => v i (f.decode i (f.encode i a))) = v :=
        funext fun i => funext fun a => congrArg (v i) (f.left i a)
      rw [eq]
  · rintro ⟨r,⟨h,m⟩,rfl⟩
    refine ⟨h,?_⟩
    intro i a
    simpa [restore,relabel,f.left i a] using m i (f.encode i a)

theorem restore_change (f : Rename L K) (r : Result S I K) : change f (restore f r) = r := by
  cases r with
  | mk s v =>
    simp only [restore,change]
    have eq : (fun i b => v i (f.encode i (f.decode i b))) = v :=
      funext fun i => funext fun b => congrArg (v i) (f.right i b)
    rw [eq]

theorem verdict_unchanged (f : Rename L K) (base : Theory S) (yes no : View S I L)
    (q : Theory (Result S I L)) :
    Forced (Accepts base yes no) q ↔
    Forced (Accepts base (relabel f yes) (relabel f no)) (q ∘ restore f) :=
  projection_forced (rename_projection f base yes no) q

/-- 同一时刻的观察须先能补全其明示肯否，再检验各体系的归属。
    分类中的未知既不能消解观察冲突，也不会变成显式反面。 -/
theorem observation_iff {Feature : Type} (x : Observation Feature)
    (yes no : View (Observation Feature) I L) :
    (∃ r, Accepts (fun z => Possible z.evidence.Fits) yes no r ∧ r.state = x) ↔
    Disjoint x.evidence.negative x.evidence.positive ∧
      ∀ i a, yes i x a → ¬no i x a := by
  rw [← clinical_projection,← evidence_possible]
  rfl

/-- 同一套分类的两个标签没有互斥前提时，一例可以同时满足二者。
    若强加每例最多一类，则本例成为该附加假设的反例。 -/
theorem rejects_unique {base : Theory S} {yes no : View S I L} {s : S}
    (ok : Clinical base yes no s) {i : I} {a b : L i} (diff : a ≠ b)
    (pa : yes i s a) (pb : yes i s b) :
    ∃ r, Accepts base yes no r ∧ r.state = s ∧
      ¬(∀ u v, r.member i u → r.member i v → u = v) := by
  obtain ⟨r,h,e,k,j⟩ := joint_labels ok pa pb
  exact ⟨r,h,e,fun unique => diff (unique a b k j)⟩

end MedicalHarness.Global.Interpretation.Classification
