import MedicalHarness.Global.Joint
import MedicalHarness.Global.Books.JG
import MedicalHarness.Global.Books.WB

/-! 《金匮要略》2.20 与《温病条辨》湿家禁汗。两处转述共同支持一条引述。
“湿门亦有发汗之条，兼寒者也”指出例外，不能反推所有兼寒者都宜发汗。 -/
namespace MedicalHarness.Global.Moisture

structure Setting where
  adopt : Prop
  wet : Prop
  painful : Prop
  nonCold : Prop
  samePatient : Prop
  sameAction : Prop
  sameDecision : Prop
  endorse : Prop
  exclusive : Prop

structure World where
  reported : Prop
  advised : Prop
  fireBan : Prop
  appliedBan : Prop
  actual : Prop
  cold : Prop

def applies (s : Setting) (m : World) :=
  m.reported ∧ s.endorse ∧ s.samePatient ∧ s.sameAction ∧ s.sameDecision ∧
    (s.adopt → ¬m.cold)

def TheoryAt (s : Setting) (m : World) :=
  m.reported ∧ (s.nonCold → ¬m.cold) ∧
  (s.wet ∧ s.painful → m.advised ∧ m.fireBan) ∧
  (applies s m → m.appliedBan) ∧
  (s.exclusive → m.advised → ¬m.appliedBan)

/-- 撤去一项为不再要求该项，不要求该项为假。 -/
def clash (s : Setting) :=
  s.wet ∧ s.painful ∧ s.endorse ∧ s.samePatient ∧ s.sameAction ∧ s.sameDecision ∧
  s.exclusive ∧ (s.adopt → s.nonCold)

def sample (s : Setting) (actual : Prop) : World :=
  ⟨True, s.wet ∧ s.painful, s.wet ∧ s.painful,
   s.endorse ∧ s.samePatient ∧ s.sameAction ∧ s.sameDecision ∧ (s.adopt → s.nonCold),
   actual, ¬s.nonCold⟩

theorem refutation {s : Setting} (h : clash s) : ¬ Possible (TheoryAt s) := by
  rintro ⟨m,r,c,j,w,x⟩
  obtain ⟨a,b,d,e,f,g,k,l⟩ := h
  exact x k (j ⟨a,b⟩).1 (w ⟨r,d,e,f,g,fun p => c (l p)⟩)

theorem model {s : Setting} (h : ¬clash s) (actual : Prop) :
    TheoryAt s (sample s actual) := by
  refine ⟨trivial, fun a k => k a, fun p => ⟨p,p⟩, ?_, ?_⟩
  · rintro ⟨_,a,b,c,d,e⟩
    exact ⟨a,b,c,d,fun f => Classical.byContradiction (e f)⟩
  · rintro k ⟨a,b⟩ ⟨d,e,f,g,l⟩
    exact h ⟨a,b,d,e,f,g,k,l⟩

theorem decision_iff (s : Setting) :
    Possible (TheoryAt s) ↔ ¬ clash s :=
  ⟨fun p bad => refutation bad p, fun ok => ⟨_,model ok False⟩⟩

theorem action_open {s : Setting} (h : ¬clash s) :
    Underdetermined (TheoryAt s) World.actual :=
  ⟨⟨_,model h True,trivial⟩,⟨_,model h False,id⟩⟩

/-- “非兼寒”是该读法的显式试验输入。没有这条证据，不能把禁令直接用于本次。 -/
theorem cold_branch (s : Setting) (a : s.adopt) (u : ¬s.nonCold) :
    Reachable (TheoryAt s) (fun m => m.cold ∧ ¬m.appliedBan) := by
  have ok : ¬clash s := fun h => u (h.2.2.2.2.2.2.2 a)
  exact ⟨_,model ok False,u,fun h => u (h.2.2.2.2 a)⟩

theorem no_converse :
    ∃ s m, TheoryAt s m ∧ s.wet ∧ s.adopt ∧ m.cold ∧ ¬m.advised := by
  let s : Setting := ⟨True,True,False,False,True,True,True,True,True⟩
  have h : ¬clash s := fun e => e.2.1
  exact ⟨s,_,model h False,trivial,trivial,id,fun e => e.2⟩

theorem refutes_corpus {R P M : Type} (t : CorpusTheory R P M) (p : P)
    (s : Setting) (bad : clash s) (observation : M → World)
    (part : ∀ m, t.Models p m → TheoryAt s (observation m)) :
    ¬Possible (t.Models p) :=
  fun ⟨m,ok⟩ => refutation bad ⟨_,part m ok⟩

end MedicalHarness.Global.Moisture
