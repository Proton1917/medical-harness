import MedicalHarness.Global.Interpretation.Witness
import MedicalHarness.Global.Books.BC

namespace MedicalHarness.Global.Interpretation
open MedicalHarness.Global.Books

/-- 主药编号由本草登记提供，不能从附药、药用部位或显示名反推。 -/
def middleRequest (index : Material → Option Nat) (b : Bool) :
    Witness (Material × Bool) :=
  ⟨.material,fun d => d.part = none ∧ d.process = none ∧
    ∃ n, index d = some n ∧ 121 ≤ n ∧ n ≤ 240,[fun d => (d,b)]⟩

def toxicity (index : Material → Option Nat) (v : Nat → Bool) (a : Material × Bool) :=
  ∃ n, index a.1 = some n ∧ v n = a.2

theorem middle_iff (index : Material → Option Nat)
    (complete : ∀ n, 121 ≤ n → n ≤ 240 →
      ∃ d, d.part = none ∧ d.process = none ∧ index d = some n)
    (v : Nat → Bool) :
    (∀ b, (middleRequest index b).Realized (toxicity index v)) ↔ BC.Middle v := by
  simp only [middleRequest,Witness.Realized,List.mem_singleton,forall_eq,toxicity,Frame.Arg]
  constructor
  · rintro h b
    obtain ⟨d,⟨_,_,n,e,h1,h2⟩,k,eq,value⟩ := h b
    exact ⟨n,h1,h2,(Option.some.inj (eq.symm.trans e)) ▸ value⟩
  · intro h b
    obtain ⟨n,h1,h2,k⟩ := h b
    obtain ⟨d,hp,hc,e⟩ := complete n h1 h2
    exact ⟨d,⟨hp,hc,n,e,h1,h2⟩,n,e,k⟩

/-- 兼宜要求至少两项不同制法作用于同一个对象，入汤酒保留为合语。 -/
abbrev PreparationAtom := Modal (Material × String)

def methodsRequest (xs : List String) : Witness PreparationAtom :=
  ⟨.material,fun _ => True,xs.map fun m d => ⟨.advised,d,m⟩⟩

def banRequest : Witness PreparationAtom :=
  ⟨.material,fun _ => True,[fun d => ⟨.forbidden,d,"入湯酒"⟩]⟩

def methodModel (s : Material → String → Prop) (b : Material → Prop) (a : PreparationAtom) :=
  match a.aspect with
  | .advised => s a.content.1 a.content.2
  | .forbidden => a.content.2 = "入湯酒" ∧ b a.content.1
  | _ => False

def preparationRequirements (v : PreparationAtom → Prop) :=
  (∀ m ∈ BC.methods, (methodsRequest [m]).Realized v) ∧
  (∃ m ∈ BC.methods, ∃ n ∈ BC.methods, m ≠ n ∧ (methodsRequest [m,n]).Realized v) ∧
  banRequest.Realized v

theorem preparation_iff (s : Material → String → Prop) (b : Material → Prop) :
    preparationRequirements (methodModel s b) ↔ BC.Preparation s b := by
  simp [preparationRequirements,methodModel,methodsRequest,banRequest,Witness.Realized,
    BC.Preparation,Frame.Arg]
  intro _ _ _
  exact ⟨fun ⟨x,hx,y,hy,diff,d,h,k⟩ => ⟨d,x,hx,y,hy,diff,h,k⟩,
    fun ⟨d,x,hx,y,hy,diff,h,k⟩ => ⟨x,hx,y,hy,diff,d,h,k⟩⟩

/-- 各种可能补全下中品的两项存在均保留。另列的制法允许匿名对象，
    不能由构造见证倒填正文药名。 -/
theorem materia_coexist (index : Material → Option Nat)
    (complete : ∀ n, 121 ≤ n → n ≤ 240 →
      ∃ d, d.part = none ∧ d.process = none ∧ index d = some n)
    (v : Nat → Bool) (fit : ∀ n, BC.Accepts (BC.evidence n) (v n))
    (x y z : Material) :
    (∀ b, (middleRequest index b).Realized (toxicity index v)) ∧
    preparationRequirements (methodModel (BC.assignment x y) (· = z)) :=
  ⟨(middle_iff index complete v).mpr (BC.middle_witnesses fit).2.2,
    (preparation_iff _ _).mpr (BC.preparation_model x y z)⟩

end MedicalHarness.Global.Interpretation
