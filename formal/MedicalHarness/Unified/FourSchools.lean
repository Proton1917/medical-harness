import MedicalHarness.Global.Interpretation.ActionDomains
import MedicalHarness.Studies.JG15

/-! 酒病的寒热、开通与复加，宿饮酒积、伤酒及酒疸的治法。
每条病程的初见、当次反应和后访有序，长短不指定。各项都是局部条件。 -/
namespace MedicalHarness.Unified.FourSchools

open MedicalHarness.Global MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Global.Interpretation.ActionDomains
open MedicalHarness.Studies MedicalHarness.Studies.JGCore

/-- 投影到这次发作的局部判断。时间顺序取初见、处置、反应、随访四段。
    复加专指酒力散后病情转重，不以未记为未发生。 -/
structure Episode where
  chills : Prop
  inducedVomit : Prop
  sweat : Prop
  eased : Prop
  worseLater : Prop

/-- 病因、病机和处置条件分别核定；病机并非由“恶寒”或“汗出”倒填。 -/
structure Conditions where
  alcoholInjury : Prop
  heat : Prop
  blocked : Prop
  severe : Prop
  warmed : Prop
  overdrank : Prop
  dispersal : Prop

/-- 刘氏取酒隔喜暖、郁甚恶寒和因而过醉的一支。李氏取发散汗出一支。
    初次开通和后来转重分开，汗出并不说明先前用了哪种方法。 -/
def Mechanism (c : Conditions) (e : Episode) (opened : Prop) :=
  (c.alcoholInjury → c.heat) ∧
  (c.heat → c.blocked → c.severe → e.chills) ∧
  (c.heat → c.blocked → c.warmed → opened) ∧
  (opened → e.eased) ∧
  (opened → c.overdrank → e.worseLater) ∧
  (c.alcoholInjury → c.dispersal → e.sweat → e.eased)

def ForcedOpen (c : Conditions) := c.heat ∧ c.blocked ∧ c.warmed

/-- 消去中间的开通判断，列出给定病机条件下，原始资料相容的充要条件。 -/
theorem project (c : Conditions) (e : Episode) :
    (∃ opened, Mechanism c e opened) ↔
    (c.alcoholInjury → c.heat) ∧
    (c.heat ∧ c.blocked ∧ c.severe → e.chills) ∧
    (ForcedOpen c ∨ (c.alcoholInjury ∧ c.dispersal ∧ e.sweat) → e.eased) ∧
    (ForcedOpen c ∧ c.overdrank → e.worseLater) := by
  constructor
  · rintro ⟨_, a, b, f, g, h, k⟩
    exact ⟨a, fun ⟨x,y,z⟩ => b x y z,
      fun r => r.elim (fun ⟨x,y,z⟩ => g (f x y z)) (fun ⟨x,y,z⟩ => k x y z),
      fun ⟨⟨x,y,z⟩,d⟩ => h (f x y z) d⟩
  · rintro ⟨a,b,g,h⟩
    exact ⟨ForcedOpen c, a, fun x y z => b ⟨x,y,z⟩, fun x y z => ⟨x,y,z⟩,
      fun f => g (.inl f), fun f d => h ⟨f,d⟩, fun x y z => g (.inr ⟨x,y,z⟩)⟩

/-- 将张氏头汗、朱氏大汗纳入同一汗出观察，是否符合李氏发散另给。 -/
def sweatCase (vomit : Prop) : Episode := ⟨True,vomit,True,True,False⟩
def afterDispersal (blocked : Prop) : Conditions :=
  ⟨True,True,blocked,False,False,False,True⟩
def afterWarmth (excess : Prop) : Conditions :=
  ⟨True,True,True,True,True,excess,False⟩
def transient (late : Prop) : Episode := ⟨True,False,False,True,late⟩

/-- 取同一套规则，张氏吐宿酒而汗和朱氏大汗可各有见证。
    朱氏医案没有报告催吐；这里对两种补全都证明。 -/
theorem joint_examples (v : Prop) :
    Mechanism (afterDispersal False) (sweatCase True) False ∧
    Mechanism (afterDispersal True) (sweatCase v) False ∧
    Mechanism (afterWarmth True) (transient True) True := by
  simp [Mechanism,afterDispersal,sweatCase,afterWarmth,transient]

/-- 释放的依据不能抹掉时段。在过醉支上一概排除后患会使该支为空。 -/
theorem relapse (c : Conditions) (e : Episode) {o : Prop}
    (m : Mechanism c e o) (f : ForcedOpen c) (d : c.overdrank) :
    e.eased ∧ e.worseLater := by
  have p := (project c e).mp ⟨o,m⟩
  exact ⟨p.2.2.1 (.inl f), p.2.2.2 ⟨f,d⟩⟩

/-- 去掉过醉前提，同样的初期反应下，后访可以有两种补全。 -/
theorem late_open (d late : Prop) :
    (∃ o, Mechanism (afterWarmth d) (transient late) o) ↔ (d → late) := by
  rw [project]
  simp [ForcedOpen,afterWarmth,transient]

/-- 在同一组酒热、内郁、发散及汗出条件下，催吐仍有两种可能。 -/
theorem sweat_does_not_identify_action :
    ∀ v : Prop, ∃ e, Mechanism (afterDispersal True) e False ∧
      e.chills ∧ e.sweat ∧ e.eased ∧ (e.inducedVomit ↔ v) :=
  fun v => ⟨sweatCase v,(joint_examples v).2.1,trivial,trivial,trivial,Iff.rfl⟩

/-- 《金匮》原分支定位。三种对应取自旧表，不重新创建酒疸和酒黄疸词条。 -/
def firstPurge := JG15.branches[14]
def lateDark := JG15.branches[16]

theorem original_rows :
    firstPurge.source = JG15.q2470 ∧ firstPurge.needs = ["酒黄疸","脉沉弦"] ∧
    firstPurge.conclusion = "先下" ∧ lateDark.source = JG15.q2474 ∧
    lateDark.needs = ["酒疸","下之","久久"] ∧
    lateDark.conclusion = "黑疸，目青面黑，大便黑，脉浮弱" :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem old_guards (f : Context) :
    (Applies firstPurge f ↔ "酒黄疸" ∈ f ∧ "脉沉弦" ∈ f) ∧
    (Applies lateDark f ↔ "酒疸" ∈ f ∧ "下之" ∈ f ∧ "久久" ∈ f) := by
  have eq := original_rows
  simp [Applies, eq.2.1, eq.2.2.2.2.1]

theorem first_is_not_done :
    Applies firstPurge ["酒黄疸","脉沉弦","酒疸","久久"] ∧
    ¬Applies lateDark ["酒黄疸","脉沉弦","酒疸","久久"] ∧
    ¬Applies lateDark ["酒黄疸","脉沉弦","酒疸","下之"] ∧
    Applies lateDark ["酒黄疸","脉沉弦","酒疸","下之","久久"] := by
  simp only [(old_guards _).1, (old_guards _).2]
  decide

/-- 下法局部比较。X 保留病人、决策时点、方法等完整行动实参。
    张氏方药列举升为最终建议、李氏批评升为禁令均是另给的读法。 -/
structure Reading (X : Type) where
  middle : X
  seed : X
  first : X
  condemned : X
  purges : Region X
  siteFinal : Prop
  listFinal : Prop
  pulseFinal : Prop
  namedBan : Prop
  allWineBan : Prop
  jaundiceBan : Prop
  excludes : Prop

structure Input where
  stored : Prop
  middleSite : Prop
  eligible : Prop
  accumulation : Prop
  yellowEyes : Prop
  dryMouth : Prop
  severe : Prop
  injury : Prop
  liJaundice : Prop
  classic : Context

variable {X : Type} (r : Reading X) (s : Input)

def BySite := s.stored ∧ s.middleSite ∧ s.eligible ∧ r.siteFinal
def ByList := s.accumulation ∧ s.yellowEyes ∧ s.dryMouth ∧ s.severe ∧ s.eligible ∧ r.listFinal
def ByPulse := Applies firstPurge s.classic ∧ r.pulseFinal

def Advice : Region X := fun x =>
  Requires r.middle (BySite r s) x ∨ Requires r.seed (ByList r s) x ∨
    Requires r.first (ByPulse r s) x

def Restrict : Region X := fun x =>
  (s.injury ∧ r.namedBan ∧ x = r.condemned) ∨
  (r.purges x ∧ ((s.injury ∧ r.allWineBan) ∨ (s.liJaundice ∧ r.jaundiceBan)))

def Theory := Valid (Advice r s) (fun _ => False) (Restrict r s) r.excludes False

def Obstruction :=
  r.excludes ∧ ((BySite r s ∧ Restrict r s r.middle) ∨
    (ByList r s ∧ Restrict r s r.seed) ∨ (ByPulse r s ∧ Restrict r s r.first))

/-- 任意读法、任何完整行动身份、任意输入。三路任一路撞上对应禁令才会相冲。 -/
theorem exact_boundary : Possible (Theory r s) ↔ ¬Obstruction r s := by
  unfold Theory
  rw [valid_iff]
  constructor
  · rintro ⟨h,_⟩ ⟨e,a|b|c⟩
    · exact h e _ (.inl ⟨a.1,rfl⟩) a.2
    · exact h e _ (.inr (.inl ⟨b.1,rfl⟩)) b.2
    · exact h e _ (.inr (.inr ⟨c.1,rfl⟩)) c.2
  · intro h
    refine ⟨?_,False.elim⟩
    rintro e _ (⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩) b
    · exact h ⟨e,.inl ⟨p,b⟩⟩
    · exact h ⟨e,.inr (.inl ⟨p,b⟩)⟩
    · exact h ⟨e,.inr (.inr ⟨p,b⟩)⟩

theorem action_open (h : Possible (Theory r s)) (x : X) :
    Underdetermined (Theory r s) (fun m => m.done x) :=
  actual_open _ _ _ _ _ x h


/-- 不同处置的比较试验。0 是中脘所说的下，1 是用牵牛下，2 是沉弦先下。
    只把第二个对应到李氏点名批评的这一法。广禁的试设才同时覆盖三个。 -/
def distinct (site drug pulse named wide black : Prop) : Reading (Fin 3) :=
  ⟨0, 1, 2, 1, fun _ => True, site, drug, pulse, named, wide, black, True⟩

/-- 所有资格都给足的逻辑试验。先下不等于已经下过。 -/
def jointInput : Input :=
  ⟨True, True, True, True, True, True, True, True, True, ["酒黄疸","脉沉弦"]⟩

def CanCombine (site drug pulse named wide black : Prop) :=
  Possible (Theory (distinct site drug pulse named wide black) jointInput)

/-- 七对极小冲突组成的完整判据。每条边的一端是建议，另一端是禁令。 -/
theorem seven_pairs (a b c n w j : Prop) :
    CanCombine a b c n w j ↔
    ¬((a ∧ w) ∨ (a ∧ j) ∨ (b ∧ w) ∨ (b ∧ j) ∨ (c ∧ w) ∨ (c ∧ j) ∨ (b ∧ n)) := by
  unfold CanCombine
  rw [exact_boundary]
  simp [Obstruction,BySite,ByList,ByPulse,(old_guards _).1,Restrict,jointInput,distinct]
  grind only

/-- 三个互不包含的极大可行范围。任一可行选择都包含在其中之一。 -/
theorem three_faces (a b c n w j : Prop) :
    CanCombine a b c n w j ↔
      (¬a ∧ ¬b ∧ ¬c) ∨ (¬b ∧ ¬w ∧ ¬j) ∨ (¬n ∧ ¬w ∧ ¬j) := by
  rw [seven_pairs]
  grind only

theorem maximal_examples :
    CanCombine False False False True True True ∧
    CanCombine True False True True False False ∧
    CanCombine True True True False False False := by
  simp [three_faces]

/-- 固定同一套读法。就当前正面证据语言而言，检查联合输入足以覆盖所有输入；
    这不宣称联合输入本身就是病案。 -/
theorem all_inputs :
    (∀ d, Possible (Theory r d)) ↔ Possible (Theory r jointInput) := by
  constructor
  · exact fun f => f _
  · intro ok d
    apply (exact_boundary r d).mpr
    intro h
    have ban : ∀ x, Restrict r d x → Restrict r jointInput x := by
      rintro x (⟨_,n,e⟩ | ⟨p,⟨_,w⟩|⟨_,j⟩⟩)
      · exact .inl ⟨trivial,n,e⟩
      · exact .inr ⟨p,.inl ⟨trivial,w⟩⟩
      · exact .inr ⟨p,.inr ⟨trivial,j⟩⟩
    apply (exact_boundary r jointInput).mp ok
    refine ⟨h.1,?_⟩
    rcases h.2 with ⟨a,u⟩ | ⟨b,u⟩ | ⟨c,u⟩
    · exact .inl ⟨⟨trivial,trivial,trivial,a.2.2.2⟩,ban _ u⟩
    · exact .inr (.inl ⟨⟨trivial,trivial,trivial,trivial,trivial,b.2.2.2.2.2⟩,ban _ u⟩)
    · have old : Applies firstPurge jointInput.classic := by
        rw [(old_guards _).1]
        decide
      exact .inr (.inr ⟨⟨old,c.2⟩,ban _ u⟩)

/-- 强读同一酒积重证中的精确局部代价，具体到每项原始证据。
    仅开列药建议和点名禁令，余两条建议和两条广禁均不参与。 -/
theorem named_cost (recommend forbid : Prop) :
    Possible (Theory (distinct False recommend False forbid False False) s) ↔
    ¬(s.accumulation ∧ s.yellowEyes ∧ s.dryMouth ∧ s.severe ∧ s.eligible ∧
      s.injury ∧ recommend ∧ forbid) := by
  rw [exact_boundary]
  simp [Obstruction,BySite,ByList,ByPulse,Restrict,distinct]
  grind only

/-- 共同病程和规范可作同一个模型，
    不把病例里的实际动作强加给处置建议。 -/
theorem combined_example :
    ∃ (m : Norms (Fin 3)) (e : Episode),
      Theory (distinct True False True True False False) jointInput m ∧
      Mechanism (afterDispersal True) e False ∧ e.sweat ∧ e.eased ∧
      m.advice 0 ∧ m.advice 2 ∧ m.ban 1 ∧ ¬m.done 2 := by
  let k := distinct True False True True False False
  have ok : Possible (Theory k jointInput) := maximal_examples.2.1
  obtain ⟨m, hm, notDone⟩ := (action_open k jointInput ok 2).2
  have old : Applies firstPurge jointInput.classic := by
    rw [(old_guards _).1]
    decide
  exact ⟨m,sweatCase True,hm,(joint_examples True).2.1,trivial,trivial,
    hm.1 _ (.inl ⟨⟨trivial,trivial,trivial,trivial⟩,rfl⟩),
    hm.1 _ (.inr (.inr ⟨⟨old,trivial⟩,rfl⟩)),
    hm.2.2.1 _ (.inl ⟨trivial,trivial,rfl⟩),notDone⟩


/-- 两条泛称的治法若被一概落实为受禁的同一方法，原来的中间方案也会失败。 -/
theorem method_cost (a b k : X) :
    let r' : Reading X := ⟨a,k,b,k,fun _ => True,True,False,True,True,False,False,True⟩
    Possible (Theory r' jointInput) ↔ a ≠ k ∧ b ≠ k := by
  dsimp only
  rw [exact_boundary]
  simp [Obstruction,BySite,ByList,ByPulse,(old_guards _).1,Restrict,jointInput]

/-- 同一人的初见伤酒判断和实际行动贯通病程、规范与金匮后果。
    只把已实施而且已对齐的行动加入旧证据；不推定遵嘱。 -/
noncomputable def afterAction (facts : Context) (carried : Prop) : Context := by
  classical
  exact if carried then "下之" :: facts else facts

def Coupled (c : Conditions) (e : Episode) (same dark : Prop)
    (m : Norms X) (o : Prop) :=
  (s.injury ↔ c.alcoholInjury) ∧ Mechanism c e o ∧ Theory r s m ∧
    (Applies lateDark (afterAction s.classic (same ∧ m.done r.first)) → dark)

/-- 对给定实际行动记录，完整刻画哪些局部判断可联合。允许已有“下之”凭据独立生效。 -/
theorem coupled_iff (c : Conditions) (e : Episode) (same dark : Prop) (did : Region X) :
    (∃ m o, Coupled r s c e same dark m o ∧ m.done = did) ↔
      (s.injury ↔ c.alcoholInjury) ∧ (∃ o, Mechanism c e o) ∧ ¬Obstruction r s ∧
      ("酒疸" ∈ s.classic → ("下之" ∈ s.classic ∨ (same ∧ did r.first)) →
        "久久" ∈ s.classic → dark) := by
  have key : (Applies lateDark (afterAction s.classic (same ∧ did r.first)) → dark) ↔
      ("酒疸" ∈ s.classic → ("下之" ∈ s.classic ∨ (same ∧ did r.first)) →
        "久久" ∈ s.classic → dark) := by
    rw [(old_guards _).2]
    by_cases t : same ∧ did r.first <;> simp [afterAction,t]
  constructor
  · rintro ⟨m,o,⟨a,b,d,g⟩,e'⟩
    rw [e'] at g
    exact ⟨a,⟨o,b⟩,(exact_boundary r s).mp ⟨m,d⟩,key.mp g⟩
  · rintro ⟨a,⟨o,b⟩,d,g⟩
    obtain ⟨m,v⟩ := (exact_boundary r s).mpr d
    exact ⟨{m with done := did},o,⟨a,b,v,key.mpr g⟩,rfl⟩

/-- 同一组资料，只换处置是否实施及本次行动是否就是金匮所说之下。
    这里没有其他独立下法记录。 -/
theorem pulse_followup (same acted dark : Prop) :
    let d := {jointInput with classic := ["酒黄疸","脉沉弦","酒疸","久久"]}
    let k := distinct True False True True False False
    (∃ m o, Coupled k d (afterDispersal True) (sweatCase True) same dark m o ∧
      m.done = Requires k.first acted) ↔ (same → acted → dark) := by
  intro d k
  rw [coupled_iff]
  have h : ¬Obstruction k d :=
    (exact_boundary k d).mp ((all_inputs k).mpr maximal_examples.2.1 d)
  have f : ∃ o, Mechanism (afterDispersal True) (sweatCase True) o :=
    ⟨False,(joint_examples True).2.1⟩
  simp only [h,f,true_and]
  simp [Requires,d,jointInput,afterDispersal]


/-- 卷四对照，固定同一时段的一名受诊者。双手各有沉证，不能自动补弦。 -/
structure Mixed where
  undigestedColdFood : Prop
  retainedWine : Prop
  bodyHeat : Prop
  chills : Prop
  trembling : Prop
  headAndNapePain : Prop
  stiffBack : Prop
  leftDeep : Prop
  rightDeep : Prop

def Mixed.full (d : Mixed) :=
  d.undigestedColdFood ∧ d.retainedWine ∧ d.bodyHeat ∧ d.chills ∧ d.trembling ∧
  d.headAndNapePain ∧ d.stiffBack ∧ d.leftDeep ∧ d.rightDeep

/-- 仅为两条核对路径读取卷十二配伍中的两个药名。
    黑牵牛是否满足“牵牛”的量词范围，另由包含假设控制。 -/
def namedParts : List String := ["大黃","黑牽牛"]

structure FormulaLink where
  sameRecipe : Prop
  aimedAtWine : Prop
  asPurge : Prop
  banInMixture : Prop
  rhubarb : Prop
  seed : Prop
  blackCounts : Prop

def Covers (b : FormulaLink) :=
  b.sameRecipe ∧ b.aimedAtWine ∧ b.asPurge ∧ b.banInMixture ∧
    (("大黃" ∈ namedParts ∧ b.rhubarb) ∨
      ("黑牽牛" ∈ namedParts ∧ b.seed ∧ b.blackCounts))

/-- 由单味名传到复方的两条独立路径。在同一行动上检验最终许可和禁止。
    若把治疗冷食与治疗酒伤的目标分开，本题的受禁路径即不成立。 -/
theorem mixture_iff (d : Mixed) (b : FormulaLink) (given banned : X)
    (adopt ban exclusive : Prop) :
    Possible (Valid (fun _ => False) (Requires given (d.full ∧ adopt))
      (Requires banned (ban ∧ Covers b)) False exclusive) ↔
    ¬(exclusive ∧ d.full ∧ adopt ∧ ban ∧ given = banned ∧ b.sameRecipe ∧
      b.aimedAtWine ∧ b.asPurge ∧ b.banInMixture ∧ (b.rhubarb ∨ (b.seed ∧ b.blackCounts))) := by
  rw [pair_iff]
  simp [Covers,namedParts]
  grind only

/-- 即使不采用黑牵牛的归类，大黄一路仍足以造成这次局部冲突。
    同样，单撤大黄不能消除已经成立的另一条路径。 -/
theorem two_paths (a b c : Prop) :
    Covers ⟨True,True,True,True,a,b,c⟩ ↔ (a ∨ (b ∧ c)) := by
  simp [Covers,namedParts]

/-- 只用“酒疸下之，久久为黑疸”作条件后果，不增禁令。若把李氏的
    “慎不可犯此戒”作为禁下，与沉弦先下相抵所需的每项前提可分别撤除。 -/
theorem cited_warning (pulse ban : Prop) :
    Possible (Theory (distinct False False pulse False False ban) s) ↔
    ¬("酒黄疸" ∈ s.classic ∧ "脉沉弦" ∈ s.classic ∧ pulse ∧ s.liJaundice ∧ ban) := by
  rw [exact_boundary]
  simp [Obstruction,BySite,ByList,ByPulse,Restrict,distinct,(old_guards _).1]


/-- 任意状态编码只要同一时段的“已缓”和“转重”互斥，就必须区分两次所见。
    反向用两个单点谓词给出一个精确表示，不限定状态的取值总数。 -/
theorem separate_visits {Y : Type} (u v : Y) (c : Conditions) (e : Episode)
    {o : Prop} (m : Mechanism c e o) (f : ForcedOpen c) (d : c.overdrank) :
    (∃ eased worse : Region Y, Disjoint eased worse ∧
      (eased u ↔ e.eased) ∧ (worse v ↔ e.worseLater)) ↔ u ≠ v := by
  obtain ⟨g,b⟩ := relapse c e m f d
  constructor
  · rintro ⟨_,_,sep,x,y⟩ rfl
    exact sep _ (x.mpr g) (y.mpr b)
  · intro ne
    exact ⟨(· = u),(· = v),fun _ x y => ne (x.symm.trans y),
      ⟨fun _ => g,fun _ => rfl⟩,⟨fun _ => b,fun _ => rfl⟩⟩


/-- 只数六个独立开关。改换行动同一关系后不可沿用此数。 -/
def passes (a b c n w j : Bool) : Bool :=
  (!a && !b && !c) || (!b && !w && !j) || (!n && !w && !j)

theorem count_guard (a b c n w j : Bool) :
    passes a b c n w j ↔ CanCombine a b c n w j := by
  rw [three_faces]
  simp [passes, Bool.and_eq_true, Bool.or_eq_true,and_assoc,or_assoc]

def countChoices : List Bool :=
  let bits := [true,false]
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    bits.flatMap fun n => bits.flatMap fun w => bits.map (passes a b c n w)

theorem count_result :
    countChoices.length = 64 ∧ countChoices.count true = 18 ∧
      countChoices.count false = 46 := by decide

end MedicalHarness.Unified.FourSchools
