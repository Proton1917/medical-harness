import MedicalHarness.Global.Books.WB

/-! 《温病条辨》三段发汗论述的共同解释。卷一暑温第二十五条注“最喜发汗”
    按直接建议或一般指征两读。卷四《汗论》“此”承前四项，保留不可省略。
    卷六《六气当汗不当汗论》原文“寒门”与移读“伤寒门”分别取证。 -/
namespace MedicalHarness.Global.Books.WB.Sweat

/-- 字段指本次已给的证据。缺少自汗证据不等于汗不能自出。 -/
structure Observation where
  cold : Prop
  door : Prop
  wind : Prop
  spontaneous : Prop
  yinExcess : Prop
  yangDeficient : Prop
  coldAttack : Prop
  cannot : Prop

def inScope (corrected : Bool) (s : Observation) := if corrected then s.cold else s.door
def fourth (s : Observation) :=
  s.cold ∧ s.yinExcess ∧ s.yangDeficient ∧ s.coldAttack ∧ s.cannot
def sixth (corrected : Bool) (s : Observation) :=
  inScope corrected s ∧ s.wind ∧ s.spontaneous

/-- 只在同次观察且“不能自出”与“自汗”同指时，才另行排除此种输入。 -/
def coherent (s : Observation) := ¬(s.spontaneous ∧ s.cannot)

/-- 两条正向依据各自保留。直接读下共同支持同一决定，不要求两处都触发。 -/
structure Interpretation where
  indicated : Prop
  advised : Prop
  forbidden : Prop
  mayOmit : Prop
  performed : Prop

def respects (general required ban : Prop) (direct : Bool) (m : Interpretation) :=
  (general → m.indicated) ∧
  (direct = true → m.indicated → m.advised) ∧
  (required → m.advised ∧ ¬m.mayOmit) ∧
  (ban → m.forbidden) ∧
  (m.forbidden → ¬m.advised)

def model (general required ban : Prop) (direct : Bool) (done : Prop) : Interpretation :=
  ⟨general,(direct = true ∧ general) ∨ required,ban,¬required,done⟩

theorem exact_model (general required ban : Prop) (direct : Bool) (done : Prop) :
    respects general required ban direct (model general required ban direct done) ↔
    ¬(((direct = true ∧ general) ∨ required) ∧ ban) := by
  constructor
  · rintro h ⟨a,b⟩
    exact h.2.2.2.2 b a
  · intro ok
    exact ⟨id,fun d g => .inl ⟨d,g⟩,fun r => ⟨.inr r,fun n => n r⟩,id,fun b a => ok ⟨a,b⟩⟩

theorem possible_iff (general required ban : Prop) (direct : Bool) :
    (∃ m, respects general required ban direct m) ↔
    ¬(((direct = true ∧ general) ∨ required) ∧ ban) := by
  constructor
  · rintro ⟨m,h⟩ ⟨a,b⟩
    apply h.2.2.2.2 (h.2.2.2.1 b)
    exact a.elim (fun ⟨d,g⟩ => h.2.1 d (h.1 g)) (fun r => (h.2.2.1 r).1)
  · intro h
    exact ⟨_,(exact_model _ _ _ _ False).mpr h⟩

/-- 任意相容输入域上用同一套指征解释。卷四一旦触发，不许省略。
    规范未强迫已经实施，所以两种实施值均给出模型。 -/
theorem layered_all (corrected : Bool) (s : Observation) (h : coherent s) (done : Prop) :
    respects s.cold (fourth s) (sixth corrected s) false
      (model s.cold (fourth s) (sixth corrected s) false done) := by
  apply (exact_model _ _ _ _ _).mpr
  rintro ⟨⟨d,_⟩|f,b⟩
  · contradiction
  · exact h ⟨b.2.2,f.2.2.2.2⟩

theorem literal_iff (corrected : Bool) (s : Observation) :
    (∃ m, respects s.cold (fourth s) (sixth corrected s) true m) ↔
    ¬(s.cold ∧ inScope corrected s ∧ s.wind ∧ s.spontaneous) := by
  rw [possible_iff]
  exact ⟨fun h ⟨g,b⟩ => h ⟨.inl ⟨rfl,g⟩,b⟩,
    fun h ⟨a,b⟩ => h ⟨a.elim And.right And.left,b⟩⟩

/-- 三个输入均满足同次观察的相容性。第一例只适用卷一，第二例落实卷四，
    第三例给卷六禁例。第三例不能靠删去卷四解决卷一与卷六的分歧。 -/
def ordinary : Observation := ⟨True,True,False,False,False,False,False,False⟩
def requiredCase : Observation := ⟨True,True,False,False,True,True,True,True⟩
def exceptionCase : Observation := ⟨True,True,True,True,False,False,False,False⟩

theorem live (c : Bool) :
    (coherent ordinary ∧ ordinary.cold ∧ ¬fourth ordinary ∧ ¬sixth c ordinary) ∧
    (coherent requiredCase ∧ fourth requiredCase ∧ ¬sixth c requiredCase) ∧
    (coherent exceptionCase ∧ ¬fourth exceptionCase ∧ sixth c exceptionCase) := by
  cases c <;> simp [coherent,ordinary,requiredCase,exceptionCase,fourth,sixth,inScope]

theorem literal_fails (c : Bool) :
    ¬∃ m, respects exceptionCase.cold (fourth exceptionCase) (sixth c exceptionCase) true m :=
  fun h => (literal_iff _ _).mp h ⟨trivial,(live c).2.2.2.2⟩

/-- 约束选择的包含最小性。以每个可撤项是否保留作为输入，
    原读另需寒门，采用读法只需伤寒。固定同次诊察、同一处置和宜禁相斥。 -/
theorem selection_iff (c : Bool) (s : Observation) (one four six : Prop) (h : coherent s) :
    (∃ m, respects (one ∧ s.cold) (four ∧ fourth s) (six ∧ sixth c s) true m) ↔
    ¬(one ∧ s.cold ∧ six ∧ inScope c s ∧ s.wind ∧ s.spontaneous) := by
  rw [possible_iff]
  constructor
  · rintro ok ⟨a,b,d,e⟩
    exact ok ⟨.inl ⟨rfl,a,b⟩,d,e⟩
  · rintro no ⟨⟨_,a,b⟩|⟨_,f⟩,d,e⟩
    · exact no ⟨a,b,d,e⟩
    · exact h ⟨e.2.2,f.2.2.2.2⟩

end MedicalHarness.Global.Books.WB.Sweat
