import MedicalHarness.Studies.SHMore
import MedicalHarness.Studies.SH08E
import MedicalHarness.Studies.Passages
import MedicalHarness.Temporal
import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Studies.SH05B
import MedicalHarness.Studies.SH08C
import MedicalHarness.Studies.X20

/-! 同一次观察下给定的证据与其所有补全。保留许可、禁止和方后记载各自的语气。 -/
namespace MedicalHarness.Global.Books.SH
open MedicalHarness.Studies

theorem extensible (o : Option Bool) : ∃ b, Completes o b := by
  cases o <;> simp [completes_iff]

theorem certain (o : Option Bool) (b : Bool) :
    (∀ v, Completes o v → v = b) ↔ o = some b := by
  cases o <;> cases b <;> simp [completes_iff, Bool.forall_bool]

/-- 第15条限太阳病下后，第209条限本条试后。共用证据语义，各自检验气上冲和转矢气。 -/
theorem permissions (given : Bool) (obs : Option Bool) (positive : Bool) :
    (SH05B.choice given obs = some positive ↔
      given ∧ ∀ v, Completes obs v → v = positive) ∧
    (SH08C.permit given obs = some positive ↔
      given ∧ ∀ v, Completes obs v → v = positive) := by
  simp only [certain]
  cases given <;> simp [SH05B.choice, SH08C.permit]

theorem both (a b : Option Bool) :
    (a = some true ∧ b = some true) ↔ ∀ x y, Completes a x → Completes b y → x ∧ y := by
  obtain ⟨x, hx⟩ := extensible a
  obtain ⟨y, hy⟩ := extensible b
  constructor
  · exact fun h _ _ u v => ⟨(u _ h.1).symm, (v _ h.2).symm⟩
  · exact fun h => ⟨(certain _ _).mp fun _ u => (h _ _ u hy).1,
      (certain _ _).mp fun _ v => (h _ _ hx v).2⟩

/-- 第12条桂枝汤。停止与再服考察同一次初服；缩短间隔另需第二次不汗。 -/
def stop (initial improved : Option Bool) := initial = some true ∧ improved = some true
def again (initial : Option Bool) := initial = some false
def shorten (initial later : Option Bool) := again initial ∧ later = some false

theorem repeated (a b c : Option Bool) :
    (stop a b → ¬again a) ∧ (shorten a c → again a) ∧
    (stop a b ↔ ∀ x y, Completes a x → Completes b y → x ∧ y) ∧
    (shorten a c ↔ ∀ x y, Completes a x → Completes c y → ¬x ∧ ¬y) := by
  obtain ⟨x, hx⟩ := extensible a
  obtain ⟨z, hz⟩ := extensible c
  refine ⟨fun h k => by simp [again, h.1] at k, fun h => h.1, both a b, ?_, ?_⟩
  · intro h i j u v
    simp [(u _ h.1).symm, (v _ h.2).symm]
  · exact fun h => ⟨(certain _ _).mp fun _ u => Bool.eq_false_iff.mpr (h _ _ u hz).1,
      (certain _ _).mp fun _ v => Bool.eq_false_iff.mpr (h _ _ hx v).2⟩

theorem repeat_runs :
    stop true true ∧ again false ∧ ¬shorten false none ∧ shorten false false ∧
    ¬stop true none ∧ ¬again none := by simp [stop, again, shorten]

/-- 只比较本次服十枣汤后是否符合次日条件，不把符合条件当成次日实际服用。
    《金匮》所说不下不要求病情持续与否。 -/
def song (evac persists : Option Bool) := evac = some true ∧ persists = some true
def jin (evac : Option Bool) := evac = some false

theorem next_day (evac persists : Option Bool) :
    (song evac persists ↔ ∀ x y, Completes evac x → Completes persists y →
      X20.nextSong (x = true) (y = true)) ∧
    (jin evac ↔ ∀ x, Completes evac x → X20.nextJin (x = true)) := by
  refine ⟨both evac persists, ?_⟩
  simp only [X20.nextJin, Bool.not_eq_true, certain, jin]

theorem next_day_exact (evac persists : Option Bool) :
    ¬(song evac persists ∧ jin evac) ∧
    (evac = none → ¬song evac persists ∧ ¬jin evac) := by
  cases evac <;> simp [song,jin] <;> grind

theorem next_day_witnesses :
    song true true ∧ jin false ∧ ¬song true false ∧ ¬jin true ∧ ¬song true none ∧
    (Completes none true ∧ Completes none false) := by simp [song, jin, completes_iff]

/-- 第123条，固定同一病史。前段六件齐备、明确否认先极吐下，末段三件齐备。
    若还接受末段对病史的推断，两个前件本身即不相容，先于方剂建议的比较。 -/
def histories (front tail previous : Prop) :=
  (front → ¬previous) ∧ (tail → previous)

theorem history_iff (front tail : Prop) :
    (∃ prior, histories front tail prior) ↔ ¬(front ∧ tail) := by
  constructor
  · exact fun ⟨_,f,t⟩ ⟨x,y⟩ => f x (t y)
  · exact fun h => ⟨tail, fun f t => h ⟨f,t⟩, id⟩

/-- 第49、50、51、52、83至87条。同人同次诊察，以脉浮数、脉浮紧分别有浮为前提。
    只比较发汗许可和禁令。方药、汗解、汗出与实际发汗不代入这两个谓词。 -/
structure Signs where
  floating : Prop
  rapid : Prop
  tight : Prop
  after : Prop
  heavy : Prop
  palpitations : Prop
  slowChi : Prop
  dry : Prop
  lin : Prop
  sores : Prop
  nosebleed : Prop
  bloodLoss : Prop

def permitAt (s : Signs) (p : Prop) :=
  (s.floating → p) ∧ (s.floating ∧ s.rapid → p)

def banAt (s : Signs) (b : Prop) :=
  (s.floating ∧ s.rapid ∧ s.after ∧ s.heavy ∧ s.palpitations → b) ∧
  (s.floating ∧ s.tight ∧ s.slowChi → b) ∧
  (s.dry → b) ∧ (s.lin → b) ∧ (s.sores → b) ∧ (s.nosebleed → b) ∧ (s.bloodLoss → b)

/-- 增加两种依据同一次生效且不得并存的假设。保留全部原分支。 -/
def fits (s : Signs) (strict : Prop) :=
  ∃ p b : Prop, permitAt s p ∧ banAt s b ∧ (strict → p → b → False)

def danger (s : Signs) :=
  (s.rapid ∧ s.after ∧ s.heavy ∧ s.palpitations) ∨
  (s.tight ∧ s.slowChi) ∨ s.dry ∨ s.lin ∨ s.sores ∨ s.nosebleed ∨ s.bloodLoss

def blocked (s : Signs) :=
  (s.floating ∧ s.rapid ∧ s.after ∧ s.heavy ∧ s.palpitations) ∨
  (s.floating ∧ s.tight ∧ s.slowChi) ∨ s.dry ∨ s.lin ∨ s.sores ∨ s.nosebleed ∨ s.bloodLoss

theorem sweating_iff (s : Signs) (strict : Prop) :
    fits s strict ↔ ¬(strict ∧ s.floating ∧ danger s) := by
  constructor
  · rintro ⟨p,b,⟨yes,_⟩,⟨a,c,d,e,f,g,h⟩,sep⟩ ⟨force,fl,risk⟩
    apply sep force (yes fl)
    rcases risk with r|r|r|r|r|r|r
    · exact a ⟨fl,r⟩
    · exact c ⟨fl,r⟩
    · exact d r
    · exact e r
    · exact f r
    · exact g r
    · exact h r
  · intro ok
    refine ⟨s.floating, blocked s, ⟨id,And.left⟩, ?_, fun x y z => ok ⟨x,y,?_⟩⟩
    · unfold banAt blocked
      grind
    · unfold danger
      unfold blocked at z
      grind

/-- 不强制两种依据在同次决定中互斥时，可记录二者。强制后，存在不兼容输入。
    这里仅要求脉浮与咽喉干燥同见，并未宣称临床出现过此例。 -/
theorem sweating_counter (s : Signs) (fl : s.floating) (dry : s.dry) :
    fits s False ∧ ¬fits s True := by
  refine ⟨(sweating_iff s False).mpr (fun h => h.1), ?_⟩
  exact fun h => (sweating_iff s True).mp h ⟨trivial,fl,Or.inr (Or.inr (Or.inl dry))⟩

/-- 第325条，固定少阴病、下利、脉微涩、呕而汗出。“必数更衣”与后文反少分开。
    不能仅因有“反少者”的条件句就断言实际有反少例。 -/
def frequency (requireLow actual exclusive : Prop) :=
  ∃ predicted frequent low warm useMoxa : Prop, predicted ∧
    (low → warm ∧ useMoxa) ∧ (requireLow → low) ∧ (actual → predicted → frequent) ∧
    (exclusive → low → ¬frequent)

theorem frequency_iff (requireLow actual exclusive : Prop) :
    frequency requireLow actual exclusive ↔ ¬(requireLow ∧ actual ∧ exclusive) := by
  constructor
  · rintro ⟨_,_,_,_,_,pred,_,l,f,e⟩ ⟨a,b,c⟩
    exact e c (l a) (f b pred)
  · intro h
    exact ⟨True,actual,requireLow,requireLow,requireLow,trivial,fun x => ⟨x,x⟩,id,fun h _ => h,
      fun z x y => h ⟨x,y,z⟩⟩

/-- 原八道前提矛盾题。保留两感、合病不利但呕、但头汗兼发热等指定例。
    182至184条共享同一病程，同一恶寒取值也供问句解释使用。
    第32、334条在此共同试验预期是否必须兑现，后者不另计旧题。 -/
structure Choice where
  staticChills : Prop
  questionNow : Prop
  broad : Prop
  alignSoft : Prop
  realize : Prop
  countHead : Bool
  transfer : Prop
  sameDose : Prop
  inheritDose : Bool
  candidate : Bool

def alignments (c : Choice) :=
  (∃ h : MedicalHarness.Temporal.History Unit,
    MedicalHarness.Temporal.Reading h () 1 2 ∧
    Passages.Timing (h.chills () 2) (h.chills () 1) (MedicalHarness.Temporal.Change h () 1 2) ∧
    (c.staticChills → MedicalHarness.Temporal.Static h) ∧ (c.questionNow → h.chills () 2)) ∧
  (∃ dies, SHMore.premise c.broad True dies) ∧
  (∃ a b, SHMoreReadings.soft false true a ∧ SHMoreReadings.soft true true b ∧
    (c.alignSoft → a = b)) ∧
  (∃ p d plus, SHMore.joint p True True d plus ∧ (c.realize → p → d)) ∧
  (∃ p blood throat, SHMore.course334 p False blood throat ∧ (c.realize → p → False)) ∧
  (∃ y : Prop, ((SH08E.verdict c.countHead true false true true true true).1 → ¬y) ∧
    ((SH08E.verdict c.countHead true false true true true true).2 → y)) ∧
  (∃ powder caution, SHMoreSteps.passages powder caution ∧ (c.transfer → powder → caution)) ∧
  (∀ a ∈ SHMoreDoses.differences, ∃ x y, SHMoreDoses.Entries a x y ∧
    (c.sameDose → SHMoreDoses.activated c.inheritDose c.candidate a → x = y))

/-- 芒硝和大黄两处明列异量在任何继承、候选开关下都在。 -/
theorem old_choices (c : Choice) :
    alignments c ↔ ¬c.staticChills ∧ ¬c.questionNow ∧ ¬c.broad ∧ ¬c.alignSoft ∧
       ¬c.realize ∧ c.countHead = false ∧ ¬c.transfer ∧ ¬c.sameDose := by
  constructor
  · rintro ⟨⟨h,r,q,s,a⟩,⟨d,dh⟩,⟨u,v,soft,other,link⟩,⟨p,t,m,j,force⟩,_,
      ⟨y,no,yes⟩,⟨_,_,texts,same⟩,amounts⟩
    refine ⟨fun k => MedicalHarness.Temporal.reading_refutes_static h r (s k),
      fun k => Passages.questionCollision q (a k),fun k => dh.1 (.inl k) (dh.2 trivial),
      fun k => SHMoreReadings.incompatibleReadings true v ⟨link k ▸ soft,other⟩,
      fun k => SHMore.exceptionConflict j trivial (force k),?_,
      fun k => SHMoreSteps.together texts (same k), ?_⟩
    · apply Bool.eq_false_iff.mpr
      intro k
      rw [k] at no yes
      exact SH08E.collision y no yes
    · intro k
      let salt := SHMoreDoses.differences[2]
      obtain ⟨x,z,entries,e⟩ := amounts salt (by decide)
      have active : SHMoreDoses.activated c.inheritDose c.candidate salt := rfl
      exact (by decide : salt.first ≠ salt.second) (entries.1.symm.trans ((e k active).trans entries.2))
  · rintro ⟨a,b,d,e,f,g,i,j⟩
    have r := MedicalHarness.Temporal.two_day_model
    obtain ⟨u,v,h,h'⟩ := SHMoreReadings.separateEpisodes
    refine ⟨⟨_,r,⟨r.2.2.1.2.1.1,r.2.2.1.2.1,r.2.2.1.2.1.2⟩,
      fun k => (a k).elim,fun k => (b k).elim⟩,⟨True,?_,id⟩,
      ⟨u,v,h,h',fun k => (e k).elim⟩,
      ⟨_,_,_,SHMore.bothPredictions.1,fun k => (f k).elim⟩,
      ⟨_,_,_,SHMore.persistence.1,fun k => (f k).elim⟩,⟨True,?_,fun _ => trivial⟩,
      ⟨_,_,SHMoreSteps.separate,fun k => (i k).elim⟩,fun _ _ => ⟨_,_,⟨rfl,rfl⟩,fun k => (j k).elim⟩⟩
    · exact fun alt => alt.elim (fun k => (d k).elim) id
    · rw [g]
      decide

/-- 三个篇末题举的证数。即便额外要求每证对应不同条、保持书中次序，
    候选条数大于证位数时，仍可有两个不同的保序单射。这只是计数约束的反例。 -/
theorem ordered_slots (n k : Nat) (p : 0 < n) (extra : n < k) :
    ∃ f g : Fin n → Fin k, f ≠ g ∧
      (∀ i j, i < j → f i < f j) ∧ (∀ i j, i < j → g i < g j) := by
  let f : Fin n → Fin k := fun i => ⟨i.val,by omega⟩
  let g : Fin n → Fin k := fun i => ⟨i.val+1,by omega⟩
  refine ⟨f,g,fun eq => ?_,fun _ _ h => h,fun _ _ h => Nat.add_lt_add_right h 1⟩
  exact (by decide : (0:Nat) ≠ 1) (congrArg Fin.val (congrFun eq ⟨0,p⟩))

/-- 限 SH17.references 四个候选。在恰得四证的全部读法中，三个条号总在，
    是否另纳瓜蒂散禁令与是否分开第120条的两组日数互补。 -/
theorem four_invariants (history days addFormula split : Bool)
    (h : (SHMoreReadings.index history days addFormula split).length = 4) :
    let refs := (SHMoreReadings.index history days addFormula split).map Prod.fst
    23 ∈ refs ∧ 120 ∈ refs ∧ 121 ∈ refs ∧ (166 ∈ refs ↔ days = false) ∧
      (166 ∈ refs → split = false) := by
  have a := (SHMoreReadings.whenFour _ _ _ _).mp h
  rcases a with ⟨rfl,⟨rfl,n⟩|⟨n,rfl,s⟩⟩
  · rw [Bool.eq_false_iff.mpr n]
    cases split <;> decide
  · rw [Bool.eq_false_iff.mpr n,Bool.eq_false_iff.mpr s]
    decide

/-- 原序“二百余”不直接给出人数。沿用两比例精确读法，
    所有整数解的三个数共享一个正倍数。 -/
theorem exact_family (n d h : Nat) :
    SH00.Family n d h ↔ ∃ k : Nat, 14 ≤ k ∧ n = 15*k ∧ d = 10*k ∧ h = 7*k := by
  unfold SH00.Family
  constructor
  · intro hyp
    exact ⟨n / 15,by omega⟩
  · rintro ⟨k,_,_,_,_⟩
    omega

/-- 第141条。直接按卷内名录取第六项无值；即使承认有某个六项编号系统，
    一至三项及“第六”这个序号仍不足以推出第六项的药名。 -/
theorem sixth_partial (x y : String) (ne : x ≠ y) :
    SHMoreCatalogue.beforeNote[5]? = none ∧
    ∃ a b : List String, a.take 3 = b.take 3 ∧ a[5]? = some x ∧ b[5]? = some y ∧ a ≠ b := by
  let pre := SHMoreCatalogue.beforeNote.map (·.title)
  let extend := fun z => pre ++ ["甲","乙",z]
  refine ⟨SHMoreCatalogue.noSixth.2.1,extend x,extend y,rfl,rfl,rfl,?_⟩
  intro h
  exact ne (Option.some.inj (congrArg (fun a : List String => a[5]?) h))

end MedicalHarness.Global.Books.SH
