import MedicalHarness.Research
import MedicalHarness.Studies.SW74D
import MedicalHarness.Studies.WB06A

namespace MedicalHarness.Studies.X06
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
/-- “属”先按归类理解。兼有湿因的解释另加一步，风因仍独立。 -/
structure Case where
  spasm : Prop
  stiff : Prop
  acute : Prop
  assigned : Prop
  damp : Prop
  wind : Prop

def Narrow (s : Case) := s.spasm → s.stiff → s.assigned
def Broad (s : Case) := s.spasm → s.assigned
def Wu (s : Case) := s.acute → s.spasm → s.damp → s.wind
def CauseLink (s : Case) := s.assigned → s.damp
def OnlyDamp (s : Case) := s.spasm → s.damp → ¬s.wind

def mixed : Case := ⟨True,True,True,True,True,True⟩
def loose : Case := ⟨True,False,True,False,False,True⟩
def classification : Case := ⟨True,True,True,True,False,True⟩

theorem compatible : Broad mixed ∧ Narrow mixed ∧ Wu mixed ∧ CauseLink mixed ∧
    mixed.spasm ∧ mixed.stiff ∧ mixed.acute ∧ mixed.damp ∧ mixed.wind :=
  ⟨id,fun _ => id,fun _ _ => id,id,trivial,trivial,trivial,trivial,trivial⟩

theorem proper : (∀ x, Broad x → Narrow x) ∧
    (Narrow loose ∧ Wu loose ∧ CauseLink loose ∧ loose.spasm ∧ ¬loose.stiff ∧ ¬Broad loose) :=
  ⟨fun _ h p _ => h p,fun _ => id,fun _ _ x => x.elim,id,trivial,id,fun h => h trivial⟩

theorem category_only :
    Narrow classification ∧ Wu classification ∧ classification.spasm ∧
    classification.stiff ∧ classification.assigned ∧ ¬CauseLink classification :=
  ⟨fun _ => id,fun _ _ h => h.elim,trivial,trivial,trivial,fun h => h trivial⟩

theorem combined {x : Case} (n : Narrow x) (w : Wu x) (l : CauseLink x)
    (a : x.acute) (s : x.spasm) (t : x.stiff) : x.damp ∧ x.wind := by
  have d := l (n s t)
  exact ⟨d,w a s d⟩

theorem exclusive_conflict {x : Case} (n : Narrow x) (w : Wu x) (l : CauseLink x)
    (a : x.acute) (s : x.spasm) (t : x.stiff) (only : OnlyDamp x) : False :=
  WB06A.acute_conflict (fun early => w early s) a (l (n s t)) (only s)

/-- 在同一组潜在病例中比较“有湿痉”与“所有痉都属湿”。 -/
def family (i : Bool) := if i then mixed else loose

theorem damp_some_not_all :
    (∀ i, Narrow (family i) ∧ Wu (family i) ∧ CauseLink (family i)) ∧
    (∃ i, (family i).spasm ∧ (family i).damp) ∧
    ¬(∀ i, Broad (family i)) := by
  refine ⟨?_, ⟨true,trivial,trivial⟩, fun a => proper.2.2.2.2.2.2 (a false)⟩
  rintro (_|_)
  · exact ⟨proper.2.1,proper.2.2.1,proper.2.2.2.1⟩
  · exact ⟨compatible.2.1,compatible.2.2.1,compatible.2.2.2.1⟩

def chronic : Case := { mixed with acute := False, wind := False }

theorem lack_onset : Narrow chronic ∧ CauseLink chronic ∧ Wu chronic ∧
    chronic.spasm ∧ chronic.stiff ∧ chronic.damp ∧ ¬chronic.wind :=
  ⟨fun _ => id,id,fun a => a.elim,trivial,trivial,trivial,id⟩

def terms : SW74D.Terms Bool :=
  ⟨fun i => (family i).spasm,fun i => (family i).stiff,fun i => (family i).assigned⟩

theorem sw_consistent : SW74D.Forward terms ∧ ¬(∀ i, terms.spasm i → terms.damp i) :=
  ⟨fun i => (damp_some_not_all.1 i).1,damp_some_not_all.2.2⟩

theorem narrow_from_record {m : SWCore.Fact → Prop}
    (h : SWCore.Valid SW74D.rules [⟨.sign,"痉"⟩,⟨.sign,"项强"⟩] m) {x : Case}
    (l : m ⟨.relation,"属湿"⟩ → x.assigned) : x.assigned :=
  l (SW74D.spasm.1 _ h)

/-- 可能病因的清单不同于某一病例实际具备的原因。 -/
theorem possible_and_specific :
    WB06A.AllCan (· ∈ WB06A.six) ∧ SW74D.Forward terms ∧
    (∀ i, Wu (family i)) ∧ (∃ i, (family i).spasm ∧ ¬(family i).damp) ∧
    ¬(∀ x ∈ WB06A.six, x = "湿") :=
  ⟨WB06A.compatible.1,sw_consistent.1,fun i => (damp_some_not_all.1 i).2.1,
    ⟨false,trivial,id⟩,(WB06A.not_only WB06A.compatible.1).2⟩

def evidence : List Quote := [⟨"SW74D",1960,"諸痙項強，皆屬於濕"⟩,
  ⟨"WB06A",1521,"覺六氣皆能致痙"⟩,⟨"WB06A",1521,"蓋風字誤傳為濕字也"⟩,⟨"WB06A",1525,"吾所疑者諸字皆字"⟩,
  ⟨"WB06A",1525,"吾見濕因致痙，先病後痙者多"⟩,
  ⟨"WB06A",1525,"初起之濕痙，必兼風而後成也"⟩]

def findings : List Finding := [
  ⟨"X06.scope","痉兼项强归湿能推出一切痉都归湿吗？",evidence,
    ["窄读以痉和项强合取为条件。宽读只要求痉。归属先不解释为成因。"],
    "宽读推出窄读。假设有痉而无项强者不归湿，仍满足窄读和吴氏初起湿痉条件。归湿本身也不蕴含湿因。六气皆可参与不要求每个病例都有湿因。风字误传仅为后书假说。",
    .refuted,[``compatible,``proper,``sw_consistent,``possible_and_specific,``narrow_from_record,``damp_some_not_all,``category_only],
    obj [("possible_causes",strings WB06A.six),("narrow",strings ["痉","项强"]),("broad",strings ["痉"]),("text",str "濕"),("conjecture",str "風")]⟩,
  ⟨"X06.causes","加入归湿即伴湿因，能否再排除风因？",evidence,
    ["对同一初起痉兼项强者，归属湿推出有湿因。","采用吴氏初起湿痉必兼风的解释。再假设湿因排斥风因。"],
    "两因并存有相容模型，额外排斥风因才在该例中矛盾。去掉初起条件，同组限定也容许有湿因而无风因。此反例只检验初起湿痉一句，未纳入吴氏其他风因判断。",
    .conflict,[``compatible,``combined,``exclusive_conflict,``lack_onset],
    obj [("acute",flag true),("joint_causes",strings ["湿","风"])]⟩]

end MedicalHarness.Studies.X06
