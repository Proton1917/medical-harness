import MedicalHarness.Global.Interpretation.Columns
import MedicalHarness.Global.Solver.Options

/-! 同诊特征到共同观察的有向投射。source 取本配置中已经核准、同人同刻且
    范围相符的原子。w 是同一观察内的共同谓词。不从 w 逆推任一具体特征。 -/
namespace MedicalHarness.Global.Interpretation.ObservedFeatures
open MedicalHarness.Global.Joint

variable {A : Type}

/-- 多个来源分别可以触发同一结论，每个来源单独构成一支。 -/
def WithEdges (T : Law A → Prop) (source : A → Prop) (w : A) (r : Law A) :=
  T r ∨ ∃ a, source a ∧ r = ⟨[a],some w⟩

def Hit (source X : A → Prop) := ∃ a, source a ∧ X a

def Expand (source : A → Prop) (w : A) (X : A → Prop) (a : A) :=
  X a ∨ a = w ∧ Hit source X

def External (T : Law A → Prop) (source : A → Prop) :=
  ∀ r, T r → ∀ a, source a → r.gives ≠ some a

def Closed (source : A → Prop) (w : A) (m : A → Prop) :=
  ∀ a, source a → m a → m w

variable {T : Law A → Prop} {source X m : A → Prop} {w a : A}

theorem step (ha : source a) (h : Derived (WithEdges T source w) X a) :
    Derived (WithEdges T source w) X w :=
  .step ⟨[a],some w⟩ w (.inr ⟨a,ha,rfl⟩) rfl (by simpa using h)

theorem expanded_derives (h : Derived T (Expand source w X) a) :
    Derived (WithEdges T source w) X a := by
  induction h with
  | input b given =>
    rcases given with g|⟨rfl,c,p,q⟩
    · exact .input b g
    · exact step p (.input c q)
  | step r b rule output _ ih => exact .step r b (.inl rule) output ih

/-- 原输入先补齐共同观察，恰好在其闭包对全部投射已封闭时可以省去这些边。 -/
theorem closure_iff (T : Law A → Prop) (source : A → Prop) (w : A) (X : A → Prop) :
    (∀ a, Derived (WithEdges T source w) X a ↔ Derived T (Expand source w X) a) ↔
    Closed source w (Derived T (Expand source w X)) := by
  constructor
  · intro h b hb p
    exact (h w).mp (step hb ((h b).mpr p))
  · intro h b
    refine ⟨?_,expanded_derives⟩
    intro proof
    induction proof with
    | input y given => exact .input _ (.inl given)
    | step r y rule output _ ih =>
      rcases rule with rule|⟨x,hx,rfl⟩
      · exact .step r y rule output ih
      · have eq : w = y := Option.some.inj output
        exact eq ▸ h x hx (ih x (by simp))

theorem external_only (external : External T source) (ha : source a)
    (h : Derived T X a) : X a := by
  cases h with
  | input _ k => exact k
  | step r _ hr out _ => exact (external r hr _ ha out).elim

theorem closure (external : External T source) (w : A) (X : A → Prop) (a : A) :
    Derived (WithEdges T source w) X a ↔ Derived T (Expand source w X) a := by
  apply (closure_iff _ _ _ _).mpr
  intro b hb h
  rcases external_only external hb h with given|⟨_,hit⟩
  · exact .input _ (.inr ⟨rfl,b,hb,given⟩)
  · exact .input _ (.inr ⟨rfl,hit⟩)

/-- 新边不自带拒绝律。对原有全部拒绝律，触发性逐条相同。 -/
theorem safe_iff (external : External T source) (w : A) (X : A → Prop) :
    Safe (WithEdges T source w) X ↔ Safe T (Expand source w X) := by
  constructor
  · exact fun ok r hr none h => ok r (.inl hr) none (fun x hx => expanded_derives (h x hx))
  · intro ok r hr none h
    rcases hr with hr|⟨_,_,rfl⟩
    · exact ok r hr none (fun x hx => (closure external w X x).mp (h x hx))
    · contradiction

/-- 任意模型的精确对应必须保留投射约束。即使 source 不可由基础规则生成，
    开放模型也可能自行把某个未给的来源设真。 -/
theorem fits_iff :
    fits (WithEdges T source w) X m ↔ fits T (Expand source w X) m ∧ Closed source w m := by
  constructor
  · rintro ⟨given,all⟩
    have forward : Closed source w m := by
      intro b hb k
      obtain ⟨x,e,y⟩ := all _ (.inr ⟨b,hb,rfl⟩) (by simpa [contains] using k)
      exact (Option.some.inj e).symm ▸ y
    refine ⟨⟨?_,fun r hr => all r (.inl hr)⟩,forward⟩
    rintro b (g|⟨rfl,c,hc,x⟩)
    · exact given b g
    · exact forward c hc (given c x)
  · rintro ⟨⟨given,all⟩,closed⟩
    refine ⟨fun b h => given b (.inl h),?_⟩
    rintro r (hr|⟨a,h,rfl⟩)
    · exact all r hr
    · exact fun k => ⟨_,rfl,closed a h (k a (by simp))⟩

def Restricted (T : Law A → Prop) (X : A → Prop) (D : Theory (A → Prop)) (m : A → Prop) :=
  fits T X m ∧ D m

theorem exact_domain_iff (T : Law A → Prop) (source : A → Prop) (w : A)
    (X : A → Prop) (D : Theory (A → Prop)) :
    ExactProjection (Restricted T (Expand source w X) D)
      (Restricted (WithEdges T source w) X D) id ↔
    ∀ v, Restricted T (Expand source w X) D v → Closed source w v := by
  constructor
  · intro h v ok
    obtain ⟨u,hu,rfl⟩ := (h v).mp ok
    exact (fits_iff.mp hu.1).2
  · intro h v
    constructor
    · intro ok
      exact ⟨v,⟨fits_iff.mpr ⟨ok.1,h v ok⟩,ok.2⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(fits_iff.mp hx.1).1,hx.2⟩


def Pinned (source : A → Prop) (w : A) (X m : A → Prop) :=
  ∀ a, source a → m a → Expand source w X a

/-- 只收回未由实际输入给出的来源补值。共同观察和所有下游判断保留。 -/
def trim (source : A → Prop) (w : A) (X m : A → Prop) (a : A) :=
  m a ∧ (source a → Expand source w X a)

theorem pinned_closed (base : fits T (Expand source w X) m)
    (pin : Pinned source w X m) : Closed source w m := by
  intro b hb h
  rcases pin b hb h with g|⟨_,hit⟩
  · exact base.1 w (.inr ⟨rfl,b,hb,g⟩)
  · exact base.1 w (.inr ⟨rfl,hit⟩)

theorem trim_fits (external : External T source) (h : fits T (Expand source w X) m) :
    fits T (Expand source w X) (trim source w X m) := by
  refine ⟨fun b g => ⟨h.1 b g,fun _ => g⟩,?_⟩
  intro r hr ready
  obtain ⟨x,e,k⟩ := h.2 r hr (fun b p => (ready b p).1)
  exact ⟨x,e,k,fun src => (external r hr x src e).elim⟩

theorem trim_identity (pin : Pinned source w X m) : trim source w X m = m :=
  funext fun x => propext ⟨And.left,fun k => ⟨k,fun h => pin x h k⟩⟩

/-- 域约束 D 必须在收回来源补值时保持。若 D 另要求某个来源存在，
    必须为此要求另给见证，不能在本引理中任意消去。 -/
theorem trimmed_projection (external : External T source) (w : A) (X : A → Prop)
    (D : Theory (A → Prop)) (stable : ∀ v, Restricted T (Expand source w X) D v →
      D (trim source w X v)) :
    ExactProjection (Restricted T (Expand source w X) (fun v => D v ∧ Pinned source w X v))
      (Restricted (WithEdges T source w) X D) (trim source w X) := by
  intro v
  constructor
  · rintro ⟨h,d,pin⟩
    exact ⟨v,⟨fits_iff.mpr ⟨h,pinned_closed h pin⟩,d⟩,trim_identity pin⟩
  · rintro ⟨u,⟨ok,d⟩,rfl⟩
    have h := (fits_iff.mp ok).1
    exact ⟨trim_fits external h,stable u ⟨h,d⟩,fun _ b k => k.2 b⟩

theorem extension_iff (external : External T source) (w : A) (X : A → Prop)
    (D : Theory (A → Prop)) (stable : ∀ v, Restricted T (Expand source w X) D v →
      D (trim source w X v)) :
    Possible (Restricted (WithEdges T source w) X D) ↔
      Possible (Restricted T (Expand source w X) D) := by
  constructor
  · exact fun ⟨v,h,d⟩ => ⟨v,(fits_iff.mp h).1,d⟩
  · rintro ⟨v,h,d⟩
    have pin : Pinned source w X (trim source w X v) := fun _ p k => k.2 p
    have valid := trim_fits external h
    exact ⟨_,fits_iff.mpr ⟨valid,pinned_closed valid pin⟩,stable _ ⟨h,d⟩⟩

/-- 对所有不依赖未给来源补值的询问，正反可达性均保持。 -/
theorem query_iff (external : External T source) (w : A) (X : A → Prop)
    (D Q : Theory (A → Prop)) (stable : ∀ v, Restricted T (Expand source w X) D v →
      D (trim source w X v))
    (preserved : ∀ v, Restricted T (Expand source w X) D v → Q v → Q (trim source w X v)) :
    Reachable (Restricted (WithEdges T source w) X D) Q ↔
      Reachable (Restricted T (Expand source w X) D) Q := by
  have eq := extension_iff external w X (fun v => D v ∧ Q v)
    (fun v h => ⟨stable _ ⟨h.1,h.2.1⟩,preserved _ ⟨h.1,h.2.1⟩ h.2.2⟩)
  simpa only [Reachable,Possible,Restricted,and_assoc] using eq

/-- 没有投射源作基础规则的后件，仍不足以推出开放模型完全相同。 -/
theorem open_gap :
    let T := fun _ : Law Bool => False
    let X := fun _ : Bool => False
    let S := fun a => a = true
    External T S ∧ fits T (Expand S false X) S ∧ ¬fits (WithEdges T S false) X S := by
  intro T X S
  refine ⟨fun _ h => False.elim h,⟨?_,fun _ h => False.elim h⟩,fun h => ?_⟩
  · rintro a (h|⟨_,_,_,h⟩) <;> exact False.elim h
  · exact Bool.false_ne_true ((fits_iff.mp h).2 true rfl rfl)

/-- 某个来源也可能在推理后才出现。若预加输入的旧闭包还没有 w，
    这时只在输入处投射就会漏失新结论。 -/
theorem late_source (ha : source a) (appears : Derived T (Expand source w X) a)
    (absent : ¬Derived T (Expand source w X) w) :
    Derived (WithEdges T source w) X w ∧ ¬Derived T (Expand source w X) w :=
  ⟨step ha (expanded_derives appears),absent⟩


section Signed
variable {T : Law Int → Prop} {source X : Int → Prop} {w : Int}

/-- 正负双列是明示证据。零用作空后件，不能用作共同观察的编号。 -/
theorem input_iff (source X : Int → Prop) (w : Int) (valid : w ≠ 0) :
    Replay.consistent (Expand source w X) ↔
    Replay.consistent X ∧ (Hit source X → ¬X (-w)) := by
  constructor
  · intro h
    exact ⟨fun i p n => h i (.inl p) (.inl n),
      fun hit n => h w (.inr ⟨rfl,hit⟩) (.inl n)⟩
  · rintro ⟨ok,k⟩ i (a|⟨rfl,h⟩) (b|⟨eq,g⟩)
    · exact ok i a b
    · exact k g ((by omega : i = -w) ▸ a)
    · exact k h b
    · omega

theorem direct_conflict (hit : Hit source X) (opposite : X (-w)) (T : Law Int → Prop) :
    ¬Possible (Restricted (WithEdges T source w) X Replay.consistent) := by
  rintro ⟨_,ok,valid⟩
  exact valid w ((fits_iff.mp ok).1.1 w (.inr ⟨rfl,hit⟩))
    ((fits_iff.mp ok).1.1 (-w) (.inl opposite))

theorem signed_possible (T : Law Int → Prop) (X : Int → Prop) :
    Possible (Restricted T X Replay.consistent) ↔
      Safe T X ∧ Replay.consistent (Derived T X) := by
  constructor
  · rintro ⟨m,h,valid⟩
    exact ⟨(joint_iff _ _).mp ⟨_,h⟩,fun i p n => valid _ (least h p) (least h n)⟩
  · exact fun ⟨h,k⟩ => ⟨_,canonical h,k⟩

theorem signed_iff (external : External T source) (w : Int) (X : Int → Prop) :
    Possible (Restricted (WithEdges T source w) X Replay.consistent) ↔
      Safe T (Expand source w X) ∧ Replay.consistent (Derived T (Expand source w X)) := by
  rw [signed_possible,safe_iff external]
  simp only [Replay.consistent,closure external]

def Clash (T : Law Int → Prop) (Y : Int → Prop) :=
  (∃ r, T r ∧ r.gives = none ∧ contains (Derived T Y) r.needs) ∨
  ∃ a, Derived T Y a ∧ Derived T Y (-a)

theorem refutation_iff (external : External T source) (w : Int) (X : Int → Prop) :
    ¬Possible (Restricted (WithEdges T source w) X Replay.consistent) ↔
      Clash T (Expand source w X) := by
  rw [signed_iff external]
  constructor
  · intro bad
    exact Classical.byContradiction fun miss =>
      bad ⟨fun r h n p => miss (.inl ⟨r,h,n,p⟩),fun a p n => miss (.inr ⟨a,p,n⟩)⟩
  · rintro (⟨r,h,n,p⟩|⟨a,p,n⟩) ⟨ok,coherent⟩
    · exact ok r h n p
    · exact coherent a p n

/-- 已给的析取证据。如所有被选成员都不是可收回的来源，去掉来源的自由补值
    不会破坏任一已满足的析取。触发项可以减少，排除条件不会凭空增加。 -/
def ChoiceDomain (ops : Solver.Options.Choice → Prop) (m : Int → Prop) :=
  Replay.consistent m ∧ ∀ o, ops o → Solver.Options.realizes m o

theorem choices_stable {ops : Solver.Options.Choice → Prop}
    (kept : ∀ o, ops o → ∀ p ∈ o.members, ¬source p.1)
    (w : Int) (X m : Int → Prop) (h : ChoiceDomain ops m) :
    ChoiceDomain ops (trim source w X m) := by
  refine ⟨fun i p n => h.1 _ p.1 n.1,?_⟩
  intro o on hit
  obtain ⟨p,k,yes,no⟩ := h.2 o on hit.1
  exact ⟨p,k,⟨yes,fun s => (kept o on p k s).elim⟩,fun n => no n.1⟩

theorem choice_projection {ops : Solver.Options.Choice → Prop}
    (external : External T source) (kept : ∀ o, ops o → ∀ p ∈ o.members, ¬source p.1)
    (w : Int) (X : Int → Prop) :
    ExactProjection
      (Restricted T (Expand source w X) (fun v => ChoiceDomain ops v ∧ Pinned source w X v))
      (Restricted (WithEdges T source w) X (ChoiceDomain ops)) (trim source w X) :=
  trimmed_projection external w X _ (fun v h => choices_stable kept w X v h.2)

/-- 若原有析取满足已证的保守扩展检查，就可以用有向闭包的反证判据
    替代这个带析取的相容性查询。以下给出使用这些检查的充分条件。 -/
theorem choices_refutation_iff (external : External T source)
    (allRules : List (Law Int)) (allChoices : List Solver.Options.Choice)
    {t : Solver.Options.Blocks} {ops : Solver.Options.Choice → Prop}
    (checked : Solver.Options.compatible t allRules allChoices)
    (selected : ∀ r, WithEdges T source w r → r ∈ allRules)
    (enabled : ∀ o, ops o → o ∈ allChoices ∧ WithEdges T source w o.denial)
    (initial : ∀ a, X a → -a ∉ t) :
    ¬Possible (Restricted (WithEdges T source w) X (ChoiceDomain ops)) ↔
    Clash T (Expand source w X) := by
  rw [← refutation_iff external]
  exact not_congr (Solver.Options.conservative allRules allChoices checked selected enabled initial).symm

end Signed


theorem hit_exact (hit : Hit source X) (T : Law A → Prop) (w : A)
    (D : Theory (A → Prop)) :
    ExactProjection (Restricted T (Expand source w X) D)
      (Restricted (WithEdges T source w) X D) id :=
  (exact_domain_iff _ _ _ _ _).mpr (fun _ h _ _ _ => h.1.1 w (.inr ⟨rfl,hit⟩))

/-- 若可行模型在收回来源的自由补值后仍满足 D，则检验新增不可满足性
    只需固定原表验证共同观察是否可行。未给任何来源时不需要加 w。 -/
theorem decision_iff (external : External T source) (w : A) (X : A → Prop)
    (D : Theory (A → Prop)) (stable : ∀ v, Restricted T (Expand source w X) D v →
      D (trim source w X v)) :
    Possible (Restricted (WithEdges T source w) X D) ↔
      Possible (Restricted T X D) ∧ (Hit source X → Reachable (Restricted T X D) (fun v => v w)) := by
  rw [extension_iff external w X D stable]
  constructor
  · rintro ⟨v,⟨g,rules⟩,d⟩
    have base : Restricted T X D v := ⟨⟨fun a h => g a (.inl h),rules⟩,d⟩
    exact ⟨⟨v,base⟩,fun hit => ⟨v,base,g w (.inr ⟨rfl,hit⟩)⟩⟩
  · rintro ⟨⟨v,h⟩,on⟩
    by_cases hit : Hit source X
    · obtain ⟨u,⟨⟨g,rules⟩,d⟩,h⟩ := on hit
      exact ⟨u,⟨fun _ k => k.elim (g _) (fun pos => pos.1.symm ▸ h),rules⟩,d⟩
    · exact ⟨v,⟨fun _ k => h.1.1 _ (k.resolve_right (fun p => hit p.2)),h.1.2⟩,h.2⟩

theorem new_conflict_iff (external : External T source) (w : A) (X : A → Prop)
    (D : Theory (A → Prop)) (stable : ∀ v, Restricted T (Expand source w X) D v →
      D (trim source w X v)) (base : Possible (Restricted T X D)) :
    ¬Possible (Restricted (WithEdges T source w) X D) ↔
      Hit source X ∧ Forced (Restricted T X D) (fun v => ¬v w) := by
  rw [decision_iff external w X D stable]
  constructor
  · intro bad
    exact ⟨Classical.byContradiction fun miss =>
      bad ⟨base,fun hit => (miss hit).elim⟩,
      base,fun v h k => bad ⟨base,fun _ => ⟨v,h,k⟩⟩⟩
  · rintro ⟨hit,_,all⟩ ⟨_,h⟩
    obtain ⟨v,p,k⟩ := h hit
    exact all v p k

end MedicalHarness.Global.Interpretation.ObservedFeatures
