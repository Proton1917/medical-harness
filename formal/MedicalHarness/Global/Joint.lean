import MedicalHarness.Global.Semantics
import MedicalHarness.Global.Solver

/-! 有向规则按同一病例的已知条件和可推出条件解释。明确的否定是有符号的输入，
不把未能推出改写成相反事实。互斥、数值和版本依赖需加入共同的约束。 -/
namespace MedicalHarness.Global.Joint

variable {R P A S D : Type}

/-- A 是已绑定参数的判断，含语气、对象、病程及时间。禁止同时成立的组合用空结论。 -/
structure Law (A : Type) where
  needs : List A
  gives : Option A

def contains (m : A → Prop) (body : List A) := ∀ a ∈ body, m a

def obey (m : A → Prop) (r : Law A) :=
  contains m r.needs → ∃ a, r.gives = some a ∧ m a

def fits (rules : Law A → Prop) (given : A → Prop) (m : A → Prop) :=
  (∀ a, given a → m a) ∧ ∀ r, rules r → obey m r

/-- 有限证明树。零前件的给定事实可用，单纯的环不能生出事实。 -/
inductive Derived (rules : Law A → Prop) (given : A → Prop) : A → Prop
  | input (a : A) : given a → Derived rules given a
  | step (r : Law A) (a : A) : rules r → r.gives = some a →
      (∀ x ∈ r.needs, Derived rules given x) → Derived rules given a

def Safe (rules : Law A → Prop) (given : A → Prop) :=
  ∀ r, rules r → r.gives = none → ¬contains (Derived rules given) r.needs

theorem least {rules : Law A → Prop} {given m : A → Prop}
    (ok : fits rules given m) {a : A} (h : Derived rules given a) : m a := by
  induction h with
  | input a h => exact ok.1 a h
  | step r a hr ha _ ih =>
    obtain ⟨b,hb,h⟩ := ok.2 r hr ih
    exact Option.some.inj (hb.symm.trans ha) ▸ h

theorem canonical {rules : Law A → Prop} {given : A → Prop} (h : Safe rules given) :
    fits rules given (Derived rules given) := by
  refine ⟨Derived.input,?_⟩
  intro r hr active
  cases eq : r.gives with
  | none => exact False.elim (h r hr eq active)
  | some a => exact ⟨a,rfl,Derived.step r a hr eq active⟩

theorem joint_iff (rules : Law A → Prop) (given : A → Prop) :
    Possible (fits rules given) ↔ Safe rules given := by
  constructor
  · rintro ⟨m,hm⟩ r hr hn active
    obtain ⟨_,e,_⟩ := hm.2 r hr (fun a k => least hm (active a k))
    simp [hn] at e
  · exact fun h => ⟨_,canonical h⟩

theorem forced_iff_derived {rules : Law A → Prop} {given : A → Prop}
    (ok : Safe rules given) (a : A) :
    Forced (fits rules given) (fun m => m a) ↔ Derived rules given a := by
  exact ⟨fun h => h.2 _ (canonical ok),
    fun h => ⟨⟨_, canonical ok⟩, fun _ m => least m h⟩⟩

theorem forward_mono {rules : Law A → Prop} {a b : A → Prop}
    (sub : ∀ x, a x → b x) {x : A} (h : Derived rules a x) : Derived rules b x := by
  induction h with
  | input x hx => exact .input _ (sub x hx)
  | step r x hr hx _ ih => exact .step r x hr hx ih

/-- 先固定分支的全部前件。在完整规则库上检查最小输入，已冲突的分支不能靠补值挽救。 -/
theorem reachable_iff (rules : Law A → Prop) (given : A → Prop) (need : List A) :
    Reachable (fits rules given) (fun m => contains m need) ↔
      Safe rules (fun a => given a ∨ a ∈ need) := by
  rw [← joint_iff]
  constructor
  · rintro ⟨m, ⟨h,all⟩, ready⟩
    exact ⟨m, fun a e => e.elim (h a) (ready a), all⟩
  · rintro ⟨m,h,all⟩
    exact ⟨m, ⟨fun a e => h a (.inl e),all⟩, fun a e => h a (.inr e)⟩

theorem input_domain_iff (domain : S → Prop) (rules : P → Law A → Prop)
    (observed : S → A → Prop) :
    Uniform domain (fun p s => fits (rules p) (observed s)) ↔
      ∃ p, ∀ s, domain s → Safe (rules p) (observed s) := by
  simp only [Uniform, ← joint_iff, Possible]

/-- 从原句的归组到实际送验的约束可以多对一。两个方向缺一不可。 -/
def Active (t : CorpusTheory R P (A → Prop)) (p : P)
    (compile : R → Law A → Prop) (q : Law A) :=
  ∃ r, t.accept p r ∧ compile r q

theorem corpus_exact (t : CorpusTheory R P (A → Prop)) (p : P)
    (compile : R → Law A → Prop) (sent : Law A → Prop)
    (both : ∀ q, sent q ↔ Active t p compile q)
    (faithful : ∀ r, t.accept p r → ∀ m,
      t.meaning p r m ↔ ∀ q, compile r q → obey m q) (m : A → Prop) :
    t.Models p m ↔ ∀ q, sent q → obey m q := by
  constructor
  · intro h q hq
    obtain ⟨r,on,hr⟩ := (both q).mp hq
    exact (faithful r on m).mp (h r on) q hr
  · intro h r on
    exact (faithful r on m).mpr fun q hq => h q ((both q).mpr ⟨r,on,hq⟩)

theorem corpus_iff (t : CorpusTheory R P (A → Prop)) (p : P)
    (compile : R → Law A → Prop) (sent : Law A → Prop)
    (both : ∀ q, sent q ↔ Active t p compile q)
    (faithful : ∀ r, t.accept p r → ∀ m,
      t.meaning p r m ↔ ∀ q, compile r q → obey m q) (given : A → Prop) :
    (∃ m, t.Models p m ∧ ∀ a, given a → m a) ↔ Safe sent given := by
  rw [← joint_iff]
  simp only [Possible, fits, corpus_exact t p compile sent both faithful, and_comm]

/-- 同一 θ 决定所有规则、跨书同一性、传本、数值和共享边界。
    不同病例只有观测与个别补全可变。背景可以包含不属于单调片段的约束。 -/
theorem shared_model (background : P → Prop) (rules : P → Law A → Prop)
    (given : S → A → Prop) :
    (∃ p, ∃ v : S → A → Prop, background p ∧ ∀ s, fits (rules p) (given s) (v s)) ↔
    ∃ p, background p ∧ ∀ s, Safe (rules p) (given s) := by
  rw [join_iff (X := fun _ : S => A → Prop) background
       (fun s p => fits (rules p) (given s))]
  simp only [← joint_iff,Possible]

/-- 可达与所有输入可扩展不同。即使所有分支各有见证，二者同给也可能无解。 -/
theorem unsafe_extension {rules : Law A → Prop} {given more : A → Prop}
    (sub : ∀ a, given a → more a) (bad : ¬Safe rules given) :
    ¬Possible (fits rules more) := by
  rintro ⟨m,h,k⟩
  exact bad ((joint_iff _ _).mp ⟨m,fun a ha => h a (sub a ha),k⟩)

/-- 同一项的肯否、同次禁宜等约束由 t 明列，未列者不能因两个词相似而合并。
    任何生效子理论的反证可以直接排除整份配置。 -/
theorem inherited_conflict {M : Type} (t : CorpusTheory R P M) (p : P)
    (core : R → Prop) (included : ∀ r, core r → t.accept p r)
    (contradiction : ∀ m, (∀ r, core r → t.meaning p r m) → False) :
    ¬ Possible (t.Models p) :=
  fun ⟨m,hm⟩ => contradiction m fun r hr => hm r (included r hr)

end MedicalHarness.Global.Joint
