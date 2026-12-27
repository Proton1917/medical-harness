import MedicalHarness.Global.Interpretation.Regions
import MedicalHarness.Unified.Core
import MedicalHarness.Studies.WB01B
import MedicalHarness.Studies.WB01E
import MedicalHarness.Studies.WB02E

/-! 叶氏外感篇与吴氏太阴条。同名分层须另给对应。只问指定条文的分层证据，
    不从方名反推病位，不以未记作否定。 -/
namespace MedicalHarness.Unified.Defence

open MedicalHarness.Global MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Studies MedicalHarness.Studies.WBCore

/-- 索引四个分层问题。每项可以独立未定。 -/
inductive Query where
  | wei | qi | ying | blood
  deriving DecidableEq

open Query

/-- 同一人的同一病程同诊资料。吴氏沿用原路径词项，叶氏舌心、四边及全舌分开。
    章注初感和叶文初传各自取证。布尔量指已有证据。 -/
structure Exam where
  wu : List String := []
  initialFever : Bool := false
  slightChill : Bool := false
  vexedThirst : Bool := false
  vexedHeat : Bool := false
  dryCentre : Bool := false
  redEdges : Bool := false
  yellowOrWhiteCentre : Bool := false
  firstTransfer : Bool := false
  mixedOnCrimson : Bool := false
  externalScope : Bool := false
  sameEvent : Bool := false
  deriving DecidableEq

/-- 对应开关固定用于全组，均不由求解结果选择。 -/
structure Reading where
  rimSuffices : Bool := false
  acceptScope : Bool := true
  alignBlood : Bool := true
  alignYing : Bool := true
  withZhang : Bool := true

def given (r : Reading) (x : Exam) :=
  if r.rimSuffices && x.sameEvent && x.redEdges then "舌赤" :: x.wu else x.wu

def onQi (g : List String) :=
  matchesPath WB01E.paths[8] g || matchesPath WB01E.paths[10] g

def onBlood (g : List String) :=
  matchesPath WB01E.paths[9] g || matchesPath WB01E.paths[13] g

def onYing (g : List String) := matchesPath WB01B.paths[32] g

/-- 固定所依赖的前件和底本行，防止增删原表路径后误接。 -/
theorem row_keys :
    ([WB01B.paths[32],WB01E.paths[8],WB01E.paths[9],WB01E.paths[10],WB01E.paths[13]].map
      fun p => (p.line,p.needs)) =
    [(153,["太阴温病","寸脉大","舌绛而干","反不渴"]),
     (274,["太阴伏暑","舌白","口渴","无汗"]), (276,["太阴伏暑","舌赤","口渴","无汗"]),
     (278,["太阴伏暑","舌白","口渴","有汗"]), (280,["太阴伏暑","舌赤","口渴","汗多"])] :=
  by decide

def upperHeat (x : Exam) :=
  x.vexedThirst && x.vexedHeat && x.dryCentre && x.redEdges && x.yellowOrWhiteCentre

def applicable (r : Reading) (x : Exam) :=
  r.acceptScope && x.externalScope && x.sameEvent

/-- 叶氏“初传”段的气分余邪。仅吴氏第十五条给出入营根据，初传及兼色须另证。 -/
def residual (r : Reading) (x : Exam) :=
  applicable r x && r.alignYing && onYing (given r x) && x.firstTransfer && x.mixedOnCrimson

/-- 目标是本组共同分层语中的支持。血分明否只取叶文“此非血分也”。
    不对齐时撤去跨文转用，原说仍可单查 upperHeat。 -/
def support (r : Reading) (x : Exam) : Evidence Query where
  positive
    | wei => applicable r x && r.withZhang && x.initialFever && x.slightChill
    | qi => onQi (given r x) || residual r x
    | ying => onYing (given r x)
    | blood => onBlood (given r x)
  negative
    | blood => applicable r x && r.alignBlood && upperHeat x
    | _ => False

def clash (r : Reading) (x : Exam) :=
  applicable r x && r.alignBlood && upperHeat x && onBlood (given r x)

theorem compatible (r : Reading) (x : Exam) :
    Disjoint (support r x).negative (support r x).positive ↔ clash r x = false := by
  constructor
  · intro h
    have p := h blood
    simp only [support] at p
    simp [clash]
    grind
  · intro h q n y
    cases q with
    | blood =>
      have t : clash r x = true := Bool.and_eq_true_iff.mpr ⟨n,y⟩
      simp [h] at t
    | _ => exact n

/-- 固定读法，任意多个人、发作和诊次可同时补全的充要条件。
    此处未施加诊次间传变律。 -/
theorem joint_iff {I : Type} (r : Reading) (d : I → Exam) :
    (∃ m : I → Region Query, ∀ i, (support r (d i)).Fits (m i)) ↔
    ∀ i, clash r (d i) = false := by
  rw [Core.fixed (fun i => (support r (d i)).Fits)]
  exact forall_congr' fun i => (evidence_possible _).trans (compatible r (d i))

/-- 不能把缺项当作否定。任一不相冲诊次，两个方向分别且恰由所列证据强制。 -/
theorem forced_iff (r : Reading) (x : Exam) (h : clash r x = false) (q : Query) :
    (Entails (support r x).Fits (fun m => m q) ↔ (support r x).positive q) ∧
    (Entails (support r x).Fits (fun m => ¬m q) ↔ (support r x).negative q) :=
  evidence_forced _ ((compatible _ _).mpr h) q

/-- 第38至41条的主支，依原表保留有汗与汗多之别。 -/
def samples : Bool → Bool → Exam
  | false, false => { wu := WB01E.paths[8].needs }
  | true, false => { wu := WB01E.paths[9].needs }
  | false, true => { wu := WB01E.paths[10].needs }
  | true, true => { wu := WB01E.paths[13].needs }

/-- 第一坐标指本四条中舌赤，第二坐标指两条表虚支。 -/
def visible (x : Exam) :=
  (x.wu.contains "太阴伏暑", x.wu.contains "口渴", x.wu.contains "无汗")

theorem four_rows (red weak : Bool) :
    visible (samples red weak) = (true,true,!weak) ∧
    onBlood (samples red weak).wu = red ∧ onQi (samples red weak).wu = !red ∧
    clash {} (samples red weak) = false := by
  cases red <;> cases weak <;> decide

/-- 任意编码都不能从此粗投影恢复四条的血分肯定依据。 -/
theorem no_position_decoder {A : Type} (encode : Bool × Bool × Bool → A) :
    ¬∃ f : A → Bool, ∀ red weak,
      f (encode (visible (samples red weak))) = onBlood (samples red weak).wu := by
  rintro ⟨f,h⟩
  have same := (Core.recover_iff (fun _ : Bool × Bool => True)
    (fun z => encode (visible (samples z.1 z.2))) (fun z => onBlood (samples z.1 z.2).wu)).mp
    ⟨f,fun z _ => h z.1 z.2⟩
  exact Bool.noConfusion (same (false,false) (true,false) trivial trivial rfl)

/-- 不是恢复“确无血分”。白舌条允许两种补全。 -/
theorem white_open (weak : Bool) :
    Undecided (support {} (samples false weak)).Fits (fun m => m blood) := by
  apply silence _ ((compatible _ _).mpr (four_rows _ _).2.2.2)
  · cases weak <;> change ¬ onBlood _ = true <;> decide
  · cases weak <;> change ¬ (_ && _ && _) = true <;> decide

/-- 吴氏“热在营中”与自注“邪热入营”，加上独立的初传及兼色记录。 -/
def mixed : Exam :=
  { wu := WB01B.paths[32].needs, firstTransfer := true, mixedOnCrimson := true,
    sameEvent := true, externalScope := true }

theorem mixed_transfer :
    Entails (support {} mixed).Fits (fun m => m ying ∧ m qi) ∧
    Undecided (support {alignYing := false} mixed).Fits (fun m => m qi) := by
  refine ⟨⟨(evidence_possible _).mpr ((compatible _ _).mpr (by decide)),?_⟩,?_⟩
  · intro m h
    exact ⟨h.1 ying (show onYing _ = true by decide),
      h.1 qi (show (_ || _) = true by decide)⟩
  · apply silence _ ((compatible _ _).mpr (by decide))
    · change ¬ (_ || _) = true
      decide
    · exact id

theorem no_exclusive_stage :
    ¬∃ m, (support {} mixed).Fits m ∧ (m ying → ¬m qi) := by
  rintro ⟨m,h,e⟩
  exact (mixed_transfer.1.2 m h).elim e

/-- 有吴氏独立依据时仍能判气分。否则调换患者、病程或诊次后不从叶文补入。 -/
theorem separate (r : Reading) (x : Exam) (a b : Event) (ne : a ≠ b) :
    let y := { x with sameEvent := decide (a = b) }
    given r y = x.wu ∧ residual r y = false ∧
    ((support r y).positive qi ↔ onQi x.wu = true) ∧ ¬(support r y).negative blood := by
  simp [given,residual,support,applicable,ne]

theorem mixed_controls (first colour : Bool) :
    let x := { mixed with firstTransfer := first, mixedOnCrimson := colour }
    Entails (support {} x).Fits (fun m => m qi) ↔ first = true ∧ colour = true := by
  dsimp only
  rw [(forced_iff _ _ rfl qi).1]
  cases first <;> cases colour <;> change ((_ || _) = true ↔ _) <;> decide

/-- 同场试设。两文病类、口渴与烦渴均独立明给，不能从一方自动补齐。 -/
def edge : Exam :=
  { wu := ["太阴伏暑","口渴","无汗"], vexedThirst := true, vexedHeat := true,
    dryCentre := true, redEdges := true, yellowOrWhiteCentre := true,
    sameEvent := true, externalScope := true }

def early : Exam :=
  { initialFever := true, slightChill := true, externalScope := true, sameEvent := true }

/-- 章注可撤。四种问题的肯定支、血分明否支同时在一套解释内有例。 -/
theorem witnesses :
    (∃ m : Exam → Region Query, ∀ x, x ∈ [early,mixed,edge,samples true false] →
      (support {} x).Fits (m x) ∧
      m early wei ∧ m mixed ying ∧ m mixed qi ∧ m (samples true false) blood ∧ ¬m edge blood) ∧
    Undecided (support {withZhang := false} early).Fits (fun m => m wei) := by
  constructor
  · refine ⟨fun x => (support {} x).positive,fun x hx =>
      ⟨⟨fun _ => id,(compatible _ _).mpr ?_⟩,rfl,rfl,rfl,rfl,?_⟩⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> decide
    · change ¬onBlood _ = true
      decide
  · apply silence _ ((compatible _ _).mpr (by decide))
    · change ¬ (_ && _ && _ && _) = true
      decide
    · exact id

theorem rim_test :
    Entails (support {} edge).Fits (fun m => ¬m blood) ∧
    ¬Possible (support {rimSuffices := true} edge).Fits ∧
    Undecided (support {alignBlood := false} edge).Fits (fun m => m blood) := by
  refine ⟨(forced_iff _ _ (by decide) blood).2.mpr ?_,?_,?_⟩
  · change (_ && _ && _) = true
    decide
  · rw [evidence_possible,compatible]
    decide
  · apply silence _ ((compatible _ _).mpr (by decide))
    · change ¬onBlood _ = true
      decide
    · change ¬ (_ && _ && _) = true
      decide

/-- 在只给边红试设的分支中，分别切换两条的观察、同诊及对应条件。 -/
def deletion (f t a b c d e s u : Bool) : Exam :=
  { edge with
    wu := (if f then ["太阴伏暑"] else []) ++ (if t then ["口渴"] else []) ++
      (if a then ["无汗"] else []),
    vexedThirst := b, vexedHeat := c, dryCentre := d, redEdges := e,
    yellowOrWhiteCentre := s, sameEvent := u }

/-- 另行固定叶文适用的取证，acceptScope 表示允许把范围延至本例。
    对任意开关组求充分且必要的阻断条件，含全开和每种单撤。 -/
theorem exact_obstruction (f t a b c d e s u wide scope link : Bool) :
    ¬Possible (support {rimSuffices := wide, acceptScope := scope, alignBlood := link}
      (deletion f t a b c d e s u)).Fits ↔
    (f && t && a && b && c && d && e && s && u && wide && scope && link) = true := by
  rw [evidence_possible,compatible]
  have row (w : Bool) :
      onBlood (if w then "舌赤" :: (deletion f t a b c d e s u).wu
        else (deletion f t a b c d e s u).wu) = (w && f && t && a) := by
    cases f <;> cases t <;> cases a <;> cases w <;> simp only [deletion] <;> decide
  unfold clash given
  rw [row]
  simp [applicable,upperHeat,deletion,edge]
  grind

/-- 中焦篇第41条以邪在气分、热搏血分分别作前件，无权由舌象逆推。 -/
theorem spread_guard :
    answers WB02E.paths[4] ["暑温蔓延三焦","舌滑微黄"] = [] ∧
    answers WB02E.paths[5] ["暑温蔓延三焦","邪气久留","舌绛苔少"] = [] ∧
    answers WB02E.paths[4] WB02E.paths[4].needs ≠ [] ∧
    answers WB02E.paths[5] WB02E.paths[5].needs ≠ [] := by decide

end MedicalHarness.Unified.Defence
