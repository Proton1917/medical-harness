import MedicalHarness.Unified.FourExams

/-! 一次决定的可见病史。记录号和时标离散编号，观察的词义和归属由题目给定。 -/
namespace MedicalHarness.Application.Record

open MedicalHarness.Global MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Unified

structure Decision where
  episode : Episode
  visit : Nat
  phase : Nat
  cutoff : Nat
  dose : Option Nat

structure Stamp where
  event : Event
  visit : Nat
  phase : Nat
  occurred : Nat
  known : Nat

def Visible (d : Decision) (s : Stamp) :=
  s.event.episode = d.episode ∧ s.occurred ≤ s.known ∧ s.known ≤ d.cutoff

def Current (d : Decision) (s : Stamp) :=
  Visible d s ∧ s.visit = d.visit ∧ s.phase = d.phase

variable {X I : Type}

/-- 先取当时所知的本次发作。以后才获知的报告不能参加本次异议筛查。 -/
def history (d : Decision) (stamp : X → Stamp) (file : X → Prop) :=
  fun r => file r ∧ Visible d (stamp r)

theorem mask (d : Decision) (stamp : X → Stamp) (file extra : X → Prop)
    (hidden : ∀ r, extra r → ¬Visible d (stamp r))
    {B : Type} (read : (X → Prop) → B) :
    read (history d stamp (fun r => file r ∨ extra r)) = read (history d stamp file) := by
  apply congrArg read
  funext r
  apply propext
  exact ⟨fun h => ⟨h.1.resolve_right (fun e => hidden r e h.2),h.2⟩,
    fun h => ⟨Or.inl h.1,h.2⟩⟩

/-- 医嘱不能充当实服。recorded 只取已核准的肯定实服记录，ref 为复察所指剂次。 -/
def review (d : Decision) (stamp : X → Stamp) (file recorded : X → Prop)
    (number : X → Nat) (ref : X → Option Nat) (r : X) :=
  file r ∧ Current d (stamp r) ∧ ref r = d.dose ∧
  ∃ a, history d stamp file a ∧ recorded a ∧ some (number a) = ref r ∧
    (stamp a).occurred < (stamp r).occurred

theorem same_dose (d : Decision) (stamp : X → Stamp) (file recorded : X → Prop)
    (number : X → Nat) (unique : Function.Injective number) (ref : X → Option Nat)
    (r s : X) (hr : review d stamp file recorded number ref r)
    (hs : review d stamp file recorded number ref s) :
    ∃ a, history d stamp file a ∧ recorded a ∧ some (number a) = d.dose ∧
      (stamp a).occurred < (stamp r).occurred ∧ (stamp a).occurred < (stamp s).occurred := by
  obtain ⟨_,_,er,a,ha,pa,na,ar⟩ := hr
  obtain ⟨_,_,es,b,_,_,nb,bs⟩ := hs
  have eq : a = b := unique (Option.some.inj ((na.trans er).trans (nb.trans es).symm))
  exact ⟨a,ha,pa,na.trans er,ar,eq.symm ▸ bs⟩

/-- 在已经核准可并读的记录上按有号条件取像。保留原始见证，未知项不进任一边。 -/
def facts (used : X → Prop) (sign : X → Bool) (key : X → I) : Evidence I :=
  ⟨Core.image (fun r => used r ∧ sign r = true) key,
   Core.image (fun r => used r ∧ sign r = false) key⟩

def Compatible (used : X → Prop) (sign : X → Bool) (key : X → I) :=
  ∀ x y, key x = key y → used x ∧ sign x = true → ¬(used y ∧ sign y = false)

/-- 不论记录多少，合写成一个判断的障碍恰是同一键上相反的两份可见记录。 -/
theorem compatible_iff (used : X → Prop) (sign : X → Bool) (key : X → I) :
    Possible (facts used sign key).Fits ↔ Compatible used sign key := by
  rw [show Compatible used sign key ↔ _ from
    (Core.signed (fun r => used r ∧ sign r = true) (fun r => used r ∧ sign r = false) key).symm]
  constructor
  · rintro ⟨f,p,n⟩
    exact ⟨f,fun r hr => p _ ⟨r,hr,rfl⟩,fun r hr => n _ ⟨r,hr,rfl⟩⟩
  · rintro ⟨f,p,n⟩
    refine ⟨f,?_,?_⟩
    · rintro _ ⟨r,hr,rfl⟩
      exact p r hr
    · rintro _ ⟨r,hr,rfl⟩
      exact n r hr

theorem unrecorded (used : X → Prop) (sign : X → Bool) (key : X → I)
    (ok : Compatible used sign key) (i : I) (absent : ∀ r, used r → key r ≠ i) :
    Underdetermined (facts used sign key).Fits (fun x => x i) := by
  apply silence _ ((evidence_possible _).mp ((compatible_iff used sign key).mpr ok))
  · exact fun ⟨r,h,e⟩ => absent r h.1 e
  · exact fun ⟨r,h,e⟩ => absent r h.1 e

/-- 十六难两端读法。gate 包含假令及本次确得该脉，I 仅取另列的内外证和病候。 -/
theorem attribution (used : X → Prop) (sign : X → Bool) (key : X → I) (gate q : Prop) :
    (∃ x, (facts used sign key).Fits x ∧ (gate → FourExams.Ends x q)) ↔
      Compatible used sign key ∧ (gate →
        ((∀ i, ∃ r, (used r ∧ sign r = true) ∧ key r = i) → q) ∧
        ((∀ i, ∃ r, (used r ∧ sign r = false) ∧ key r = i) → ¬q)) := by
  rw [FourExams.complete_iff, ← evidence_possible, compatible_iff]
  rfl

/-- 任意两次不同的取脉操作，都有一对记录能区分保留部位和删去部位。 -/
theorem site_loss {S : Type} (left right : S) (diff : left ≠ right) :
    Possible (facts (fun _ : Bool => True) id (fun b => if b then left else right)).Fits ∧
    ¬Possible (facts (fun _ : Bool => True) id (fun _ => ())).Fits := by
  rw [compatible_iff, compatible_iff]
  constructor
  · rintro x y eq ⟨_,hx⟩ ⟨_,hy⟩
    exact diff (by simpa [show x = true from hx, show y = false from hy] using eq)
  · exact fun bad => bad true false rfl ⟨trivial,rfl⟩ ⟨trivial,rfl⟩

end MedicalHarness.Application.Record
