import MedicalHarness.Global.Interpretation.Instantiation
import MedicalHarness.Global.Solver.Options
import MedicalHarness.Global.Solver.Provenance
import MedicalHarness.Global.Combined
import MedicalHarness.Global.Books.NJ.Volumes

/-! 全表验收。固定配置和对象解释后，所有分书约束、正反证据、真析取及
规定共存的输入共用一个赋值。分书各自可满足，尚不足以构造下述赋值。 -/
namespace MedicalHarness.Global.Acceptance
open Joint Binding Interpretation
open Solver.Options

variable {R P I K : Type}

/-- ρ 的识别由完整规则及其来源组成。技术性拒绝条件也须出现在应验表中。
    编译后的条件可分成多行，不能在旧读和采用读法之间拼接。 -/
structure Run (R P I K : Type) where
  registry : Registry Int R P
  fixed : P
  laws : List (Law Int)
  receipt : ∀ q, q ∈ laws ↔ registry.selected fixed q
  decode : I → Int → K
  given : I → Int → Prop
  members : List Choice
  parameters : P → Prop

def Run.Models (d : Run R P I K) (m : K → Prop) :=
  d.parameters d.fixed ∧ ∀ i,
    let v := m ∘ d.decode i
    d.registry.theory.Models d.fixed v ∧ Replay.consistent v ∧
      (∀ a, d.given i a → v a) ∧ ∀ c ∈ d.members, realizes v c

/-- 反向是由各列解码同一处真值相等来构造唯一的一份关系解释。
    对没有出现过的对象，不要求解释唯一。 -/
theorem model_iff (d : Run R P I K) :
    Possible d.Models ↔ d.parameters d.fixed ∧
      ∃ v, Coherent d.decode v ∧ ∀ i,
        fits (· ∈ d.laws) (d.given i) (v i) ∧ Replay.consistent (v i) ∧
        ∀ c ∈ d.members, realizes (v i) c := by
  constructor
  · rintro ⟨m,params,h⟩
    refine ⟨params,fun i => m ∘ d.decode i,(coherent_iff _ _).mpr ⟨m,fun _ => rfl⟩,?_⟩
    intro i
    obtain ⟨rules,ok,seen,choices⟩ := h i
    exact ⟨⟨seen,(exact_registry _ _ _ d.receipt _).mp rules⟩,ok,choices⟩
  · rintro ⟨params,v,agree,h⟩
    obtain ⟨m,decode⟩ := (coherent_iff _ _).mp agree
    refine ⟨m,params,?_⟩
    intro i
    have hi := h i
    rw [decode i] at hi
    exact ⟨(exact_registry _ _ _ d.receipt _).mpr hi.1.2,hi.2.1,hi.1.1,hi.2.2⟩

/-- 逐列回代的判据。输入、析取补值和共同量都要在同一次回代的赋值中。 -/
theorem checked (d : Run R P I K) (columns : Replay.Columns) (atRow : I → Nat)
    (fixed : d.parameters d.fixed) (correct : d.laws.all (Replay.back columns))
    (observed : ∀ i a, d.given i a → atRow i ∈ Replay.values columns a)
    (valid : ∀ i, Replay.consistent (column (Replay.values columns) (atRow i)))
    (members : ∀ i c, c ∈ d.members → realizes (column (Replay.values columns) (atRow i)) c)
    (agree : Coherent d.decode (fun i => column (Replay.values columns) (atRow i))) :
    Possible d.Models := by
  apply (model_iff d).mpr
  refine ⟨fixed,_,agree,fun i => ⟨⟨observed i,?_⟩,valid i,members i⟩⟩
  exact fun r h => Replay.back_sound _ _ (List.all_eq_true.mp correct r h) _

theorem parameter_conflict (d : Run R P I K) (h : ¬ d.parameters d.fixed) :
    ¬Possible d.Models := fun m => h ((model_iff d).mp m).1

/-- 只要必需列的一条反证成立，即使允许的析取分支尚未选定也不能挽救它。 -/
theorem rejected (d : Run R P I K) (i : I) (facts : List Int) (trace : List Nat)
    (required : ∀ a ∈ facts, d.given i a)
    (no : Replay.trace d.laws.toArray facts trace) :
    ¬ Possible d.Models := by
  intro h
  obtain ⟨_,v,_,all⟩ := (model_iff d).mp h
  have x := all i
  exact Replay.trace_sound _ (v i) x.2.1
    (fun r hr => x.1.2 r (by simpa using hr)) facts trace
    (fun a ha => x.1.1 a (required a ha)) no

/-- 临床观察的缺证与明否不同。即使缺证，也必须先有完整理论的相反补全，
    才能说目标未定。 -/
theorem both_extensions (d : Run R P I K) (q : K) (left right : K → Prop)
    (l : d.Models left) (r : d.Models right) (h : left q) (n : ¬right q) :
    Underdetermined d.Models (fun m => m q) :=
  ⟨⟨left,l,h⟩,⟨right,r,n⟩⟩

/-- 第 51 条的许可与第 83 条的禁令，限同一人、病程、观察和发汗决定。
    这里是对全部满足这三条要求的解释作反证，没有假定患者已经发汗。 -/
theorem dry_float (v : Int → Prop) (patient pulse dry allow ban : Int)
    (permits : obey v ⟨[patient,pulse],some allow⟩)
    (forbids : obey v ⟨[patient,dry],some ban⟩)
    (norm : obey v ⟨[allow,ban],none⟩)
    (who : v patient) (p : v pulse) (d : v dry) : False := by
  obtain ⟨a,ea,y⟩ := permits (by simp [contains,who,p])
  obtain ⟨b,eb,n⟩ := forbids (by simp [contains,who,d])
  cases ea
  cases eb
  simp [obey,contains,y,n] at norm

/-- 不能要求每个合法输入都可补全，即使所有规定的非空实例各有且共用见证。 -/
theorem no_uniform {Θ S M : Type} (domain : S → Prop)
    (fitsAt : Θ → S → M → Prop) (s : S) (legal : domain s)
    (blocked : ∀ θ, ¬Possible (fitsAt θ s)) :
    ¬ Uniform domain fitsAt := fun ⟨θ,h⟩ => blocked θ (h s legal)

/-- 强统一试验把正文总量和分项精确和同时施加给同一个量。 -/
theorem exact_total_impossible :
    ¬∃ n, n = Studies.NJ42.stated 16 ∧
      n = (Studies.NJ42.capacities 16).sum ∧ n = Studies.LS30.capacity.sum := by
  rintro ⟨n,h,x,y⟩
  exact (Combined.quantity_iff True True).mp ⟨n,fun _ => h,fun _ => ⟨x,y⟩⟩ ⟨trivial,trivial⟩

end MedicalHarness.Global.Acceptance
