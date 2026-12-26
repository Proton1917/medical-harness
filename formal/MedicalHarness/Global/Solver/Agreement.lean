import MedicalHarness.Global.Solver.Options
import MedicalHarness.Global.Coverage

/-! 固定临床输入与共享解释。每个体系的投影只规定必须保留的内容。
    缺证或仍可选择的字段不由某一份见证强行固定。 -/
namespace MedicalHarness.Global.Solver.Agreement
open MedicalHarness.Global.Joint

variable {A : Type} {V : Type}
abbrev State (A : Type) := A → Prop

def Extends (t : Theory (State A)) (given : State A) (views : V → State A)
    (selected : V → Prop) (m : State A) :=
  t m ∧ Within given m ∧ ∀ v, selected v → Within (views v) m

def combined (given : State A) (views : V → State A) (selected : V → Prop) (a : A) :=
  given a ∨ ∃ v, selected v ∧ views v a

theorem joint_iff (t : Theory (State A)) (given : State A) (views : V → State A)
    (selected : V → Prop) (m : State A) :
    Extends t given views selected m ↔ t m ∧ Within (combined given views selected) m := by
  constructor
  · rintro ⟨h,g,u⟩
    refine ⟨h,?_⟩
    rintro a (ha | ⟨v,hv,hp⟩)
    · exact g _ ha
    · exact u v hv a hp
  · rintro ⟨h,u⟩
    exact ⟨h,fun x hx => u x (.inl hx),fun v hv a ha => u a (.inr ⟨v,hv,ha⟩)⟩

theorem preserve {t : Theory (State A)} {given : State A} {views : V → State A}
    {selected small : V → Prop} {m : State A}
    (sub : Within small selected) (h : Extends t given views selected m) :
    Extends t given views small m :=
  ⟨h.1,h.2.1,fun v hv => h.2.2 v (sub _ hv)⟩

/-- 使用同一规则表逐一求出必需输出。加入任意视图组合后，各自原来的推导仍成立。 -/
theorem necessary_outputs (laws : Law A → Prop) (given : State A) (seeds : V → State A)
    (selected : V → Prop) (m : State A) (ok : fits laws (combined given seeds selected) m)
    (v : V) (hv : selected v) :
    Within (Derived laws (fun x => given x ∨ seeds v x)) m := by
  have hk : fits laws (fun x => given x ∨ seeds v x) m := by
    refine ⟨?_,ok.2⟩
    intro x hx
    exact ok.1 x (hx.imp_right fun h => ⟨v,hv,h⟩)
  exact fun _ h => least hk h

theorem separate {t : Theory (State A)} {given : State A} {views : V → State A}
    {selected : V → Prop} (joint : Possible (Extends t given views selected)) :
    ∀ v, selected v → Possible (Extends t given views (· = v)) := by
  rintro v hv
  obtain ⟨m,h⟩ := joint
  exact ⟨m,preserve (by rintro _ rfl; exact hv) h⟩

/-- 同一决定上的同义资格才进入此排斥。排斥是假设，不从同名推得。 -/
theorem obstruction {t : Theory (State A)} {given : State A} {views : V → State A}
    {selected : V → Prop} {v w : V} {x y : A}
    (left : selected v) (right : selected w) (yes : views v x) (no : views w y)
    (exclude : ∀ m, t m → m x → ¬m y) :
    ¬Possible (Extends t given views selected) := by
  rintro ⟨m,tok,_,all⟩
  exact exclude m tok (all v left x yes) (all w right y no)

/-- 两个独立补全可各自成立，同一观察、同一目标的相反约束不能同时成立。 -/
theorem not_converse :
    (∀ b : Bool, Possible (Extends Replay.consistent (fun x => x = 2)
      (fun flag a => a = if flag then 1 else -1) (· = b))) ∧
    ¬ Possible (Extends Replay.consistent (fun x => x = 2)
      (fun flag : Bool => fun a => a = if flag then 1 else -1) (fun _ => True)) := by
  constructor
  · intro b
    refine ⟨fun a => a = 2 ∨ a = if b then 1 else -1, ?_,fun _ h => Or.inl h,?_⟩
    · intro a ha hn
      cases b <;> simp at ha hn <;> omega
    · rintro _ rfl _ h
      exact Or.inr h
  · exact obstruction (v:=true) (w:=false) (x:=1) (y:=-1)
      trivial trivial rfl rfl (fun _ ok h => ok 1 h)

/-- 如果两种适用范围已作为给定事实共同录入，基底冲突阻止任何视图的延拓。 -/
theorem fixed_conflict {t : Theory (State A)} {given : State A}
    (bad : ¬∃ m, t m ∧ Within given m) (views : V → State A) (selected : V → Prop) :
    ¬Possible (Extends t given views selected) :=
  fun ⟨m,h⟩ => bad ⟨m,h.1,h.2.1⟩

/-- 每个撤项都恢复一份全表模型，故真子集不可能仍然冲突。 -/
theorem deletion_minimal (t : Theory (State A)) (xs : State A)
    (bad : ¬∃ m, t m ∧ Within xs m)
    (restore : ∀ a, xs a → ∃ m, t m ∧ Within (fun x => xs x ∧ x ≠ a) m) :
    MinimalBad (fun g => ¬∃ m, t m ∧ Within g m) xs :=
  ⟨bad,fun a h n => n (restore a h)⟩

/-- 绑定可由患者、病程、诊次、动作及判断层次构成。定理只说明何时必须使用同一赋值。
    不同索引仅证明各自可满足，未给出两次处置间的真实转变。 -/
def Indexed {K : Type} (base left right : Theory (State A)) (i j : K) :=
  ∃ f : K → State A, (∀ k, base (f k)) ∧ left (f i) ∧ right (f j)

theorem alignment_iff {K : Type} (base left right : Theory (State A)) (i j : K)
    (l : ∃ m, base m ∧ left m) (r : ∃ m, base m ∧ right m) :
    Indexed base left right i j ↔
      (i = j → ∃ m, base m ∧ left m ∧ right m) := by
  constructor
  · rintro ⟨f,hb,hl,hr⟩ rfl
    exact ⟨_,hb _,hl,hr⟩
  · classical
    intro same
    by_cases e : i=j
    · obtain ⟨m,hb,hl,hr⟩ := same e
      exact ⟨fun _ => m,fun _ => hb,hl,hr⟩
    · obtain ⟨x,hx,lx⟩ := l
      obtain ⟨y,hy,ry⟩ := r
      refine ⟨fun z => if z=i then x else y,?_,by simp [lx],by simp [Ne.symm e,ry]⟩
      intro k
      dsimp only
      split <;> assumption

theorem release_one (base left right : Theory (State A))
    (l : ∃ m, base m ∧ left m) (r : ∃ m, base m ∧ right m)
    (obstruction : ¬∃ m, base m ∧ left m ∧ right m) (k : Fin 4) :
    (¬Indexed base left right (fun _ : Fin 4 => false) (fun _ => false)) ∧
    Indexed base left right (fun _ : Fin 4 => false) (fun i => decide (i=k)) := by
  rw [alignment_iff _ _ _ _ _ l r,alignment_iff _ _ _ _ _ l r]
  refine ⟨fun h => obstruction (h rfl),fun e => ?_⟩
  have bad := congrFun e k
  simp at bad

end MedicalHarness.Global.Solver.Agreement
