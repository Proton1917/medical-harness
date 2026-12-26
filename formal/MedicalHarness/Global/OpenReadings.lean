import MedicalHarness.Global.Semantics
import MedicalHarness.Global.Books.BC

/-! 缺文、缺方与数目无逐项回指的表达。源证只约束可见的域。
未见的值在模型中用变量绑定，不把任选补值当作新传本。 -/
namespace MedicalHarness.Global.OpenReadings

/-- 给定可核的投影，余项用任意类型的参数表示。两种扩展保留全部已有值。 -/
def Extends {I V : Type} (partialMap : I → Option V) (total : I → V) :=
  ∀ i a, partialMap i = some a → total i = a

theorem open_cell {I V : Type} (p : I → Option V) (i : I) (blank : p i = none)
    (a b : V) (different : a ≠ b) :
    ∃ f g, Extends p f ∧ Extends p g ∧ f i = a ∧ g i = b ∧ f i ≠ g i ∧
      ∀ j, j ≠ i → f j = g j := by
  classical
  let f := fun j => (p j).getD a
  let g := fun j => if j = i then b else f j
  refine ⟨f,g,fun j v h => by simp [f,h],?_,by simp [f,blank],by simp [g],
    by simp [f,g,blank,different], fun j h => by simp [g,h]⟩
  intro j v h
  have ne : j ≠ i := fun e => by subst j; simp [blank] at h
  simp [g,ne,f,h]

/-- 题头的计数域是证位，未承诺它与条号一一对应。一个证位映到哪个候选出处
    可以另加文献依据。只给总数和两个可选出处不能唯一决定它。 -/
def CitationSlots (n : Nat) (α : Type) := Fin n → α

theorem count_does_not_identify {α : Type} (n : Nat) (pos : 0 < n)
    (a b : α) (ne : a ≠ b) :
    ∃ f g : Fin n → α, f ≠ g :=
  ⟨fun _ => a,fun _ => b,fun h => ne (congrFun h ⟨0,pos⟩)⟩

theorem three_counts :
    ∀ n ∈ [31,4,48], ∃ f g : Fin n → Bool, f ≠ g := by
  intro n h
  exact count_does_not_identify n (by simp at h; omega) true false (by decide)

/-- 只在两候选方案内比较，草药名与制品同指需额外前提。
    “未见其方”和“注家提出候选”并不构成“原方就是候选”。 -/
def proposal {V : Type} (transmitted : Option V) (suggested : List V) (answer : V) :=
  (∀ v, transmitted = some v → answer = v) ∧ answer ∈ suggested

theorem proposal_open {V : Type} (candidates : List V) (a b : V)
    (x : a ∈ candidates) (y : b ∈ candidates) (ne : b ≠ a) :
    Underdetermined (proposal none candidates) (· = a) :=
  ⟨⟨a,by simp [proposal, x],rfl⟩,⟨b,by simp [proposal, y],ne⟩⟩

/-- 肝重两说以一斤十六两计。五脏合重未给，不强加一个总数。 -/
def organTotal (jin : Nat) := jin*16 + 4 + 12 + 35 + 51 + 17

theorem two_totals :
    organTotal 4 = 183 ∧ organTotal 2 = 151 ∧
    Underdetermined (fun n : Nat => n = 4 ∨ n = 2) (fun n => organTotal n = 183) :=
  ⟨rfl,rfl,⟨4,.inl rfl,rfl⟩,⟨2,.inr rfl,by decide⟩⟩

def ingredients (vinegar honey : Bool) : Nat := 35 + vinegar.toNat + honey.toNat

theorem vinegar_honey (vinegar honey : Bool) :
    ingredients vinegar honey = 36 ↔ vinegar ≠ honey := by
  cases vinegar <;> cases honey <;> decide

/-- 无关联的开关也共用一份赋值。先保留所有可观测量，不能借任一失败分支推出别的判断。 -/
theorem fixed_extension {M P : Type} (theory : Theory M) (choices : Theory P)
    (possible : Possible choices) :
    ExactProjection theory (fun x : M × P => theory x.1 ∧ choices x.2) Prod.fst := by
  obtain ⟨p,h⟩ := possible
  intro m
  constructor
  · exact fun a => ⟨(m,p),⟨a,h⟩,rfl⟩
  · rintro ⟨⟨a,_⟩,⟨k,_⟩,rfl⟩
    exact k

end MedicalHarness.Global.OpenReadings
