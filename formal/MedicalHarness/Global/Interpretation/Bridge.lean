import MedicalHarness.Global.Interpretation.Witness
import MedicalHarness.Global.Books.JG

namespace MedicalHarness.Global.Interpretation
open MedicalHarness.Global.Joint MedicalHarness.Global.Binding
open MedicalHarness.Studies MedicalHarness.Global.Books

variable {A B : Type}

/-- 传输时允许重排、去重，不允许漏掉条件或改变后件。 -/
def SameLaw (a b : Law A) := a.gives = b.gives ∧ ∀ x, x ∈ a.needs ↔ x ∈ b.needs

theorem same_law_iff {a b : Law A} (h : SameLaw a b) (v : A → Prop) :
    obey v a ↔ obey v b := by
  simp only [obey,contains,h.1,h.2]

theorem normalized_iff (source sent : Law A → Prop)
    (kept : ∀ q, source q → ∃ r, sent r ∧ SameLaw q r)
    (known : ∀ r, sent r → ∃ q, source q ∧ SameLaw q r) (v : A → Prop) :
    (∀ q, source q → obey v q) ↔ (∀ r, sent r → obey v r) := by
  constructor
  · intro h r hr
    obtain ⟨q,on,k⟩ := known r hr
    exact (same_law_iff k v).mp (h q on)
  · intro h q hq
    obtain ⟨r,on,k⟩ := kept q hq
    exact (same_law_iff k v).mpr (h r on)

def allOf (xs : List A) : Test A :=
  xs.foldr (fun x body => .together (.given x) body) .top

theorem all_of_iff (xs : List A) (v : A → Prop) : (allOf xs).Holds v ↔ contains v xs := by
  induction xs with
  | nil => simp [allOf,Test.Holds,contains]
  | cons x xs ih =>
    change (v x ∧ (allOf xs).Holds v) ↔ _
    rw [ih]
    simp [contains]

/-- 复用《金匮》既有表的全部前件，同一处置内保留选方和后服禁令的对象。 -/
abbrev Decision := Frame.Arg .decision
abbrev DoseAtom := Decision × (String ⊕ (Concept .prescription × String))

def dosing : Scope (String ⊕ (Concept .prescription × String)) DoseAtom :=
  ⟨.decision,fun _ => True,fun e a => (e,a)⟩

def doseRule (rx : Concept .prescription) (b : JGCore.Branch) :
    Rule (String ⊕ (Concept .prescription × String)) :=
  ⟨allOf (b.needs.map Sum.inl),some (.inr (rx,b.conclusion))⟩

def doseModel (observed : Decision → JGCore.Context)
    (ban : Decision → Concept .prescription → String → Prop) : DoseAtom → Prop
  | (e,.inl x) => x ∈ observed e
  | (e,.inr (rx,act)) => ban e rx act

theorem dose_iff (b : JGCore.Branch) (rx : Concept .prescription)
    (observed : Decision → JGCore.Context) (ban : Decision → Concept .prescription → String → Prop) :
    (∀ q, dosing.emits (doseRule rx b) q → obey (doseModel observed ban) q) ↔
    ∀ e, JGCore.Applies b (observed e) → ban e rx b.conclusion := by
  rw [← specialization]
  simp [Scope.all,Scope.specialize,dosing,doseRule,Rule.Satisfied,all_of_iff,
    contains,doseModel,JGCore.Applies]

theorem stop_iff (observed : Decision → JGCore.Context)
    (ban : Decision → Concept .prescription → String → Prop) :
    (∀ q, dosing.emits (doseRule ⟨"guizhi"⟩ JG.cinnamon) q ∨
          dosing.emits (doseRule ⟨"ginger_pinellia"⟩ JG.ginger) q → obey (doseModel observed ban) q) ↔
    (∀ e, "桂枝汤" ∈ observed e ∧ "一服汗出" ∈ observed e ∧ "病瘥" ∈ observed e →
      ban e ⟨"guizhi"⟩ "停后服") ∧
    (∀ e, "生姜半夏汤" ∈ observed e ∧ "呕止" ∈ observed e →
      ban e ⟨"ginger_pinellia"⟩ "停后服") := by
  simp only [or_imp,forall_and,dose_iff,(JG.stop_iff _).1,(JG.stop_iff _).2]
  rfl

/-- 时间与事件各自作为参数。两个症候、次序与判断共用同一对事件。
    后件沿用原模型的四个关系，预期缓解始终单列。 -/
abbrev EventTerm := JG.CourseModel → Pair → Prop
abbrev EventAtom := Pair × EventTerm

def pairModel (m : JG.CourseModel) (a : EventAtom) := a.2 m a.1

def forwardRule (result : JG.CourseModel → Event → Event → Prop) : Rule EventTerm :=
  ⟨allOf [fun m p => m.thirsty p.left,fun m p => m.vomits p.right,
    fun m p => Event.Before m.time p.left p.right],some fun m p => result m p.left p.right⟩

def reverseRule : Rule EventTerm :=
  ⟨allOf [fun m p => m.thirsty p.left,fun m p => m.vomits p.right,
    fun m p => Event.Before m.time p.right p.left],some fun m p => m.easing p.left p.right⟩

def pairScope : Scope EventTerm EventAtom :=
  ⟨.eventPair,fun _ => True,fun e f => (e,f)⟩

def pairLaws (q : Law EventAtom) :=
  pairScope.emits (forwardRule JG.CourseModel.water) q ∨
  pairScope.emits (forwardRule JG.CourseModel.drink) q ∨
  pairScope.emits (forwardRule JG.CourseModel.indicated) q ∨ pairScope.emits reverseRule q

theorem event_iff (m : JG.CourseModel) :
    (∀ q, pairLaws q → obey (pairModel m) q) ↔ JG.clauses m := by
  have term (f : EventTerm) (p : Pair) : (∃ a : EventTerm, f = a ∧ a m p) ↔ f m p :=
    ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨f,rfl,h⟩⟩
  simp only [pairLaws,or_imp,forall_and,← specialization]
  simp only [Scope.all,pairScope,Scope.specialize,forwardRule,reverseRule,
    Rule.Satisfied,all_of_iff,contains,Function.comp_apply,pairModel,true_implies]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,
    forall_eq,Option.some.injEq,term]
  constructor
  · rintro ⟨w,d,i,h⟩ ⟨e,t⟩ ⟨f,v⟩
    by_cases same : e = f
    · subst f
      exact ⟨fun a => ⟨w ⟨e,t,v⟩ a,d ⟨e,t,v⟩ a,i ⟨e,t,v⟩ a⟩,fun a => h ⟨e,t,v⟩ a⟩
    · exact ⟨fun a => (same a.2.2.1).elim,fun a => (same a.2.2.1.symm).elim⟩
  · intro h
    exact ⟨fun p a => ((h _ _).1 a).1,fun p a => ((h _ _).1 a).2.1,
      fun p a => ((h _ _).1 a).2.2,fun p a => (h _ _).2 a⟩

end MedicalHarness.Global.Interpretation
