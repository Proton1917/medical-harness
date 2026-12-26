import MedicalHarness.Studies.SH05A

/-! 国卫办医急函〔2023〕4号附件十一（八）与《伤寒论》第3、6条。
研究对象是文字所列条件在一次补全中是否齐备。既不判实病，也不由缺项断病名为假。 -/
namespace MedicalHarness.Unified.Standard

open MedicalHarness.Studies.SH05A (cold warmth)

/-- 行号只定位查询。原表 1.2 至 1.6、2.1 共十五个具名证候。 -/
abbrev Row := Fin 15
abbrev Vector := Row → Bool

/-- 五个段落依次为轻、中、重、危重、恢复。进入哪一段由外部记录指定。
儿童重、危重仅按 2.2 参照原段，不添一套新证名。 -/
abbrev Band := Bool × Fin 5

/-- 同一观察内要求重合的三项，均须出自同一时点和同一含义。 -/
structure Signs where
  fever : Bool
  chill : Bool
  thirst : Bool
  deriving DecidableEq

/-- 选择每一处“或”所带随证是否另需至少一组；“恶风寒”是否投至恶寒。
两种取法各自贯穿所有病历。 -/
structure Reading where
  extra : Bool
  windCold : Bool
  deriving DecidableEq

/-- 每段只读一次主脉原称和舌质主色。其余列是观察，不含证名。 -/
structure Sheet where
  band : Band
  pulse : String
  color : String
  has : String → Bool

/-- 空表表示该列没有要求。分组内部并取，组间择一。 -/
structure Formula where
  bands : List Band
  pulses : List String
  colors : List String
  core : List String
  choice : List (List String) := []
  extra : List (List String) := []

def light : List Band := [(false,0)]
def medium : List Band := [(false,1)]
def heavy : List Band := [(false,2),(true,2)]
def critical : List Band := [(false,3),(true,3)]
def recovery : List Band := [(false,4)]
def younger : List Band := [(true,0),(true,1)]

/-- 逐行的私有条件。发热、恶寒、渴三列另在 gate 中与古典问项共享。
“舌淡胖”等分列主色与形态；未把复合脉名拆成无条件继承的特征。 -/
def formula : Row → Formula
  | 0 => ⟨light, ["浮数"], ["红"], ["头痛","无汗","周身酸痛","痰粘少","鼻塞","浊涕"],
      [["咽痒","咳嗽"],["咽干","咽痛"]], []⟩
  | 1 => ⟨light, ["濡","滑"], ["淡"], ["乏力","周身酸痛","咽干","舌胖"],
      [["苔白腻"],["苔腐腻"]], [["咳嗽","咯痰"],["恶心","腹泻","大便黏腻"]]⟩
  | 2 => ⟨light, ["滑数","濡"], ["红"], ["周身酸痛","咽干","咽痛","口干","不欲多饮","舌略胖"],
      [["苔白腻"],["苔厚"],["苔黄"]], [["咳嗽","痰少"],["胸闷","纳呆","腹泻","大便黏腻"]]⟩
  | 3 => ⟨medium, ["滑数","弦滑"], ["红","暗"],
      ["咳嗽","恶风寒","周身酸痛","咽干","咽痛","舌胖","苔腻"], [],
      [["憋闷","腹胀","便秘"]]⟩
  | 4 => ⟨medium, ["濡"], ["淡","淡红"], ["干咳","痰少","倦怠","乏力","胸闷","脘痞"],
      [["苔白"],["苔白腻"]], [["呕恶","便溏"]]⟩
  | 5 => ⟨medium, ["浮紧"], ["淡"], ["咳嗽","咽干","咽痛","苔薄白","少津而干"], [],
      [["便秘"]]⟩
  | 6 => ⟨heavy, ["滑数"], ["红"],
      ["气喘促","胸闷","咳嗽","喘憋","口干","口苦","口黏","大便不畅","小便短赤","苔黄腻"],
      [["痰黄黏少"],["痰中带血"]], []⟩
  | 7 => ⟨heavy, ["沉细数","浮大而数"], ["绛"], ["大热","烦渴","喘憋","气促","神昏","谵语"],
      [["少苔"],["无苔"]], [["发斑疹"],["咳血"],["抽搐"]]⟩
  | 8 => ⟨heavy, ["沉细","弱"], ["淡"],
      ["胸闷","气促","面色淡白","四肢不温","乏力","呕恶","纳差","便溏"],
      [["少苔"],["苔白"]], []⟩
  | 9 => ⟨critical, ["浮大无根"], ["紫暗"],
      ["呼吸困难","动则气喘","神昏","烦躁","汗出","肢冷"], [["苔厚腻"],["苔燥"]], []⟩
  | 10 => ⟨recovery, [], ["淡"], ["气短","倦怠","乏力","纳差","呕恶","痞满","大便无力",
      "便溏不爽","舌胖","苔白腻"], [], []⟩
  | 11 => ⟨recovery, ["细","虚无力"], ["红"],
      ["乏力","气短","口干","心悸","汗多","纳差","干咳","痰少","舌少津"], [], []⟩
  | 12 => ⟨recovery, ["弦紧"], [], ["遇冷加重","过敏而发","白痰难咯","苔白腻"],
      [["痒咳"],["阵咳"],["呛咳"],["夜咳"]], []⟩
  | 13 => ⟨younger, ["浮数"], ["红"],
      ["干咳","痰少","咽痛","鼻塞","流涕","烦躁哭闹","乏力","纳差","苔黄腻"], [], []⟩
  | 14 => ⟨younger, ["濡"], ["淡红"],
      ["头痛","鼻塞","咳嗽","倦怠","乏力","呕恶","纳呆","苔白腻"], [], []⟩

def accepts (a : List String) (v : String) : Bool := a.isEmpty || a.contains v

def alternation (s : Sheet) (xs : List (List String)) : Bool :=
  xs.isEmpty || xs.any (fun row => row.all s.has)

def compatible (s : Sheet) (f : Formula) : Bool :=
  f.bands.contains s.band && accepts f.pulses s.pulse && accepts f.colors s.color

/-- 第一行另有一组独立选择；第五行“未热”只在明确无热的补全使用。
低热须另核身热不扬。“未记”允许在不同补全中取不同值。 -/
def privateTest (r : Reading) (s : Sheet) (z : Signs) (i : Row) : Bool :=
  let f := formula i
  compatible s f && f.core.all s.has && alternation s f.choice &&
    (!r.extra || alternation s f.extra) &&
    (i != 0 || s.has "苔薄白" || s.has "苔薄黄") &&
    (i != 4 || (if z.fever then s.has "低热" && s.has "身热不扬" else !s.has "低热"))

def gate (r : Reading) (z : Signs) : Row → Bool
  | 0 | 1 | 2 | 5 | 13 => z.fever
  | 3 => z.fever && (!r.windCold || z.chill)
  | 7 => z.fever && z.thirst
  | 11 => z.thirst
  | 14 => z.fever && z.chill
  | _ => true

def modern (r : Reading) (s : Sheet) (z : Signs) : Vector :=
  fun i => privateTest r s z i && gate r z i

/-- 《伤寒论》第3、6条均在独立给定太阳病的前提下使用。
体痛、呕逆、脉阴阳俱紧另记，不从现代某一复合脉或病名自动补出。 -/
structure Detail where
  ache : Bool
  retch : Bool
  bothTight : Bool
  deriving DecidableEq

def ancient (z : Signs) (d : Detail) : Bool × Bool :=
  (cold (some z.fever) z.chill d.ache d.retch d.bothTight,
   warmth (some z.fever) (some z.chill) z.thirst)

def apart (a b : List String) : Bool :=
  !(a.isEmpty || b.isEmpty || a.any (fun v => b.contains v))

def common (a b : Formula) : Bool :=
  a.bands.any (fun p => b.bands.contains p) && !apart a.pulses b.pulses &&
    !apart a.colors b.colors

theorem same_value (a b : List String) (v : String)
    (l : accepts a v) (h : accepts b v) : apart a b = false := by
  simp [accepts] at l h
  rcases l with l|l
  · simp [apart,l]
  rcases h with h|h
  · simp [apart,h]
  have hit : a.any (fun q => b.contains q) := by
    exact List.any_eq_true.mpr ⟨v,l, by simpa using h⟩
  rw [apart,hit]
  simp

theorem shared (a b : Formula) (s : Sheet)
    (l : compatible s a) (h : compatible s b) : common a b := by
  simp only [compatible,Bool.and_eq_true] at l h
  have hit : a.bands.any (fun p => b.bands.contains p) := by
    exact List.any_eq_true.mpr ⟨s.band,by simpa using l.1.1,h.1.1⟩
  rw [common, hit, same_value _ _ _ l.1.2 h.1.2, same_value _ _ _ l.2 h.2]
  rfl

set_option maxRecDepth 4000 in
/-- 只有两条恢复期描述能共用分段、主脉原称和舌质主色。 -/
theorem pair_table : ∀ i j : Row, common (formula i) (formula j) →
    i = j ∨ (i = 10 ∧ j = 12) ∨ (i = 12 ∧ j = 10) := by decide

def blank : Vector := fun _ => false
def one (i : Row) : Vector := fun j => i == j
def two : Vector := fun j => one 10 j || one 12 j

def Shape (m : Vector) := m = blank ∨ (∃ i, m = one i) ∨ m = two

theorem narrow (m : Vector)
    (h : ∀ i j, m i → m j → common (formula i) (formula j)) : Shape m := by
  by_cases any : ∃ i, m i = true
  · obtain ⟨i,hi⟩ := any
    by_cases both : m 10 ∧ m 12
    · right; right
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [two,one,Bool.or_eq_true,beq_iff_eq]
      constructor
      · intro hj
        rcases pair_table 10 j (h _ _ both.1 hj) with e | e | e
        · exact .inl e
        · exact .inr e.2.symm
        · exact .inl e.2.symm
      · rintro (rfl|rfl)
        · exact both.1
        · exact both.2
    · right; left
      refine ⟨i,?_⟩
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [one,beq_iff_eq]
      constructor
      · intro hj
        rcases pair_table i j (h _ _ hi hj) with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact e
        · exact (both ⟨hi,hj⟩).elim
        · exact (both ⟨hj,hi⟩).elim
      · rintro rfl
        exact hi
  · left
    funext i
    exact Bool.eq_false_iff.mpr fun e => any ⟨i,e⟩

theorem compatible_of_hit (r : Reading) (s : Sheet) (z : Signs) (i : Row)
    (h : modern r s z i) : compatible s (formula i) := by
  simp only [modern,privateTest,Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem shape_of (r : Reading) (s : Sheet) (z : Signs) : Shape (modern r s z) :=
  narrow _ fun i j l h => shared _ _ s
    (compatible_of_hit r s z i l) (compatible_of_hit r s z j h)

/-- 每行取第一组选项，实际重新核十五项。第五行有热时选低热一支。 -/
def entries (fever : Bool) (i : Row) : List String :=
  let f := formula i
  f.core ++ f.choice.headD [] ++ f.extra.headD [] ++
    (if i = 0 then ["苔薄白"] else if i = 4 ∧ fever then ["低热","身热不扬"] else [])

def sample (fever : Bool) (i : Row) : Sheet :=
  let f := formula i
  ⟨f.bands.headD (false,0),f.pulses.headD "其余主脉",f.colors.headD "其余主色",(entries fever i).contains⟩

def overlap : Sheet :=
  ⟨(false,4),"弦紧","淡",(entries false 10 ++ entries false 12).contains⟩

def silent : Sheet := ⟨(false,0),"其余主脉","其余主色",fun _ => false⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem samples : ∀ (e f : Bool) (j : Row),
    privateTest ⟨e,false⟩ silent ⟨f,false,false⟩ j = blank j ∧
    privateTest ⟨e,false⟩ overlap ⟨f,false,false⟩ j = two j ∧
    ∀ i : Row, privateTest ⟨e,false⟩ (sample f i) ⟨f,false,false⟩ j = one i j := by
  decide

theorem realize (r : Reading) (z : Signs) (m : Vector) (h : Shape m) :
    ∃ s, ∀ j, privateTest r s z j = m j := by
  rcases h with rfl | ⟨i,rfl⟩ | rfl
  · exact ⟨silent,fun j => (samples r.extra z.fever j).1⟩
  · exact ⟨sample z.fever i,fun j => (samples r.extra z.fever j).2.2 i⟩
  · exact ⟨overlap,fun j => (samples r.extra z.fever j).2.1⟩

def Enters (r : Reading) (m : Vector) (z : Signs) :=
  ∀ i, m i → gate r z i

theorem modern_at (r : Reading) (m : Vector) (z : Signs) :
    (∃ s, modern r s z = m) ↔ Shape m ∧ Enters r m z := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨shape_of r s z,fun i h => (Bool.and_eq_true _ _ |>.mp h).2⟩
  · rintro ⟨ok,allowed⟩
    obtain ⟨s,hs⟩ := realize r z m ok
    refine ⟨s,?_⟩
    funext j
    rw [modern,hs]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    exact ⟨And.left,fun h => ⟨h,allowed j h⟩⟩

theorem ancient_at (z : Signs) (c w : Bool) :
    (∃ d, ancient z d = (c,w)) ↔
    (c → z.chill) ∧ w = (z.fever && !z.chill && z.thirst) := by
  constructor
  · rintro ⟨d,h⟩
    have left := congrArg Prod.fst h
    have right := congrArg Prod.snd h
    simp [ancient,cold] at left
    simp [ancient,warmth] at right
    constructor
    · intro hc
      rw [hc] at left
      simp at left
      exact left.1.1.1
    · exact right.symm
  · rintro ⟨h,rfl⟩
    refine ⟨⟨c,true,true⟩,?_⟩
    cases c
    · simp [ancient,cold,warmth]
    · simp [ancient,cold,warmth,h rfl]

/-- 整组答案在共享观察固定后恰能拼合的条件。 -/
def AtSigns (r : Reading) (m : Vector) (z : Signs) (c w : Bool) :=
  ∃ s d, modern r s z = m ∧ ancient z d = (c,w)

theorem exact_at (r : Reading) (m : Vector) (z : Signs) (c w : Bool) :
    AtSigns r m z c w ↔
    (Shape m ∧ Enters r m z) ∧ (c → z.chill) ∧
      w = (z.fever && !z.chill && z.thirst) := by
  rw [←modern_at,←ancient_at]
  exact ⟨fun ⟨s,d,l,h⟩ => ⟨⟨s,l⟩,⟨d,h⟩⟩,fun ⟨⟨s,l⟩,⟨d,h⟩⟩ => ⟨s,d,l,h⟩⟩

def Joint (r : Reading) (m : Vector) (c w : Bool) :=
  ∃ z, AtSigns r m z c w

theorem open_gate (r : Reading) (m : Vector) (w : Bool)
    (ok : w → ¬m 14 ∧ (r.windCold → ¬m 3)) : Enters r m ⟨true,!w,true⟩ := by
  intro i h
  match i with
  | 3 =>
    cases w
    · simp [gate]
    · have off : ¬r.windCold := fun on => (ok rfl).2 on h
      simp [gate, off]
  | 14 =>
    cases w
    · rfl
    · exact ((ok rfl).1 h).elim
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl

/-- 忘掉三项原始观察，两个完整分类向量的联合像仍可精确给出。 -/
theorem exact_labels (r : Reading) (m : Vector) (c w : Bool) :
    Joint r m c w ↔ Shape m ∧ ¬(c ∧ w) ∧
      (w → ¬m 14 ∧ (r.windCold → ¬m 3)) := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨ok,enter⟩,hc,hw⟩ := (exact_at r m z c w).mp h
    have off : w → ¬z.chill := by
      rw [hw]
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact fun h p => Bool.noConfusion (h.1.2.symm.trans p)
    refine ⟨ok,fun h => off h.2 (hc h.1),fun t => ⟨?_,?_⟩⟩
    · intro p
      exact off t (Bool.and_eq_true _ _ |>.mp (enter 14 p)).2
    · intro strict p
      have seen := enter 3 p
      simp [gate,strict] at seen
      exact off t seen.2
  · rintro ⟨ok,apartCW,limited⟩
    refine ⟨⟨true,!w,true⟩,(exact_at _ _ _ _ _).mpr
      ⟨⟨ok,open_gate r m w limited⟩,?_,?_⟩⟩
    · intro h
      change (!w) = true
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun a => apartCW ⟨h,a⟩
    · simp

/-- 两方各自能在原来的整组答案范围内得到扩充。 -/
theorem projections (r : Reading) :
    (∀ m, (∃ c w, Joint r m c w) ↔ Shape m) ∧
    ∀ c w, (∃ m, Joint r m c w) ↔ ¬(c ∧ w) := by
  constructor
  · intro m
    constructor
    · rintro ⟨c,w,h⟩
      exact ((exact_labels _ _ _ _).mp h).1
    · intro h
      exact ⟨true,false,(exact_labels _ _ _ _).mpr ⟨h,by simp⟩⟩
  · intro c w
    constructor
    · rintro ⟨m,h⟩
      exact ((exact_labels _ _ _ _).mp h).2.1
    · intro h
      exact ⟨one 0,(exact_labels _ _ _ _).mpr
        ⟨.inr (.inl ⟨0,rfl⟩),h,fun _ => ⟨by decide,fun _ => by decide⟩⟩⟩

/-- 强反例只需非空的单证记录。每一见证都同时核两边的所有位。 -/
theorem two_directions (r : Reading) :
    (¬∃ f : Vector → Bool × Bool, ∀ m c w, Joint r m c w → f m = (c,w)) ∧
    (¬∃ g : Bool × Bool → Vector, ∀ m c w, Joint r m c w → g (c,w) = m) := by
  have a : Joint r (one 0) true false :=
    (exact_labels _ _ _ _).mpr ⟨.inr (.inl ⟨0,rfl⟩),by simp⟩
  have b : Joint r (one 0) false true :=
    (exact_labels _ _ _ _).mpr ⟨.inr (.inl ⟨0,rfl⟩),by simp,
      fun _ => ⟨by decide,fun _ => by decide⟩⟩
  have e : Joint r (one 14) true false :=
    (exact_labels _ _ _ _).mpr ⟨.inr (.inl ⟨14,rfl⟩),by simp⟩
  constructor
  · rintro ⟨f,h⟩
    have fail := (h _ _ _ a).symm.trans (h _ _ _ b)
    exact Bool.noConfusion (congrArg Prod.fst fail)
  · rintro ⟨g,h⟩
    have fail := (h _ _ _ a).symm.trans (h _ _ _ e)
    exact Bool.noConfusion (congrFun fail 0)

/-- 任意值域上，两边都能由标签确定读出的共同量只能是常数。
这与允许配对中有真正的排除关系并不冲突。 -/
theorem only_constant {A : Type} (r : Reading) (f : Vector → A) (g : Bool × Bool → A)
    (agrees : ∀ m c w, Joint r m c w → f m = g (c,w)) :
    (∀ m, Shape m → f m = g (true,false)) ∧
    (∀ c w : Bool, ¬(c ∧ w) → g (c,w) = g (true,false)) := by
  have fixed (m) (hm : Shape m) : f m = g (true,false) :=
    agrees m true false ((exact_labels _ _ _ _).mpr ⟨hm,by simp⟩)
  refine ⟨fixed,?_⟩
  intro c w hw
  obtain ⟨m,h⟩ := ((projections r).2 c w).mpr hw
  exact (agrees m c w h).symm.trans (fixed m ((exact_labels _ _ _ _).mp h).1)

theorem child_cold (r : Reading) :
    Joint r (one 14) true false ∧ Joint r (one 14) false false ∧
      ¬Joint r (one 14) false true := by
  have ok : Shape (one 14) := .inr (.inl ⟨14,rfl⟩)
  simp [exact_labels,ok,one]

theorem reading_changes (r : Reading) :
    Joint r (one 3) false true ↔ r.windCold = false := by
  have ok : Shape (one 3) := .inr (.inl ⟨3,rfl⟩)
  rw [exact_labels]
  simp [ok,one]

/-- “口干不欲多饮”没有占用“渴”这一共同列，在同一现代证型下仍可分开取值。 -/
theorem mouth_open (r : Reading) (t : Bool) :
    AtSigns r (one 2) ⟨true,false,t⟩ false t := by
  apply (exact_at _ _ _ _ _).mpr
  refine ⟨⟨.inr (.inl ⟨2,rfl⟩),?_⟩,by simp⟩
  intro i h
  have e : (2 : Row) = i := beq_iff_eq.mp h
  subst i
  rfl

/-- 若同时固定“不恶寒且渴”、现代首行独命中、两条古典命名条件皆未齐，
三者不可合。撤去任一项后给出另外两项兼容的完全见证。 -/
def Observed (r : Reading) (m : Vector) (c w k t : Bool) :=
  ∃ f, AtSigns r m ⟨f,k,t⟩ c w

theorem three_way (r : Reading) :
    ¬Observed r (one 0) false false false true ∧
    Observed r (one 0) false true false true ∧
    Observed r (one 0) false false true true ∧
    Observed r (one 10) false false false true := by
  have first (f k t c w : Bool) :
      AtSigns r (one 0) ⟨f,k,t⟩ c w ↔
        f ∧ (c → k) ∧ w = (f && !k && t) := by
    rw [exact_at]
    have enr : Enters r (one 0) ⟨f,k,t⟩ ↔ f := by
      constructor
      · exact fun h => h 0 rfl
      · intro yes i h
        have e : (0 : Row) = i := beq_iff_eq.mp h
        subst i
        exact yes
    have ok : Shape (one 0) := .inr (.inl ⟨0,rfl⟩)
    simp [enr,ok]
  refine ⟨?_,⟨true,(first _ _ _ _ _).mpr (by decide)⟩,
    ⟨true,(first _ _ _ _ _).mpr (by decide)⟩,⟨false,?_⟩⟩
  · rintro ⟨f,h⟩
    have no := (first _ _ _ _ _).mp h
    simp at no
  · apply (exact_at _ _ _ _ _).mpr
    refine ⟨⟨.inr (.inl ⟨10,rfl⟩),?_⟩,by simp⟩
    intro i h
    have e : (10 : Row) = i := beq_iff_eq.mp h
    subst i
    rfl

/-- “已发热”可以指本病程曾发热。第3条两支都收，故只要明确其肯否，
用曾经值替换现值不改变该条命名条件。遗漏记录仍不能直接命名。 -/
theorem history_free (z : Signs) (d : Detail) (past : Bool) :
    (cold (some past) z.chill d.ache d.retch d.bothTight,
     warmth (some z.fever) (some z.chill) z.thirst) = ancient z d ∧
    cold none z.chill d.ache d.retch d.bothTight = false := by
  exact ⟨rfl,rfl⟩

/-- “浮紧”的主脉原称不决定“脉阴阳俱紧”这一分部问题。
固定现代第六行及古典伤寒支其余条件，只改变两部俱紧。 -/
theorem tight_not_both (r : Reading) (v : Bool) :
    ∃ s, s.pulse = "浮紧" ∧ modern r s ⟨true,true,true⟩ = one 5 ∧
      ancient ⟨true,true,true⟩ ⟨true,true,v⟩ = (v,false) := by
  refine ⟨sample true 5,rfl,?_,?_⟩
  · funext j
    rw [modern,show privateTest r (sample true 5) ⟨true,true,true⟩ j = one 5 j from
      (samples r.extra true j).2.2 5]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    exact ⟨And.left,fun h => ⟨h,open_gate r (one 5) false (by simp) j h⟩⟩
  · cases v <;> rfl

/-- 另加第1条太阳病列举的恶寒必为当前所见，整组像只余伤寒支可开可关。 -/
theorem first_clause (r : Reading) (m : Vector) (c w : Bool) :
    (∃ z, z.chill = true ∧ AtSigns r m z c w) ↔ Shape m ∧ w = false := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨⟨ok,_⟩,_,hw⟩ := (exact_at _ _ _ _ _).mp h
    exact ⟨ok,by simpa [hz] using hw⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨⟨true,true,true⟩,rfl,(exact_at _ _ _ _ _).mpr
      ⟨⟨ok,open_gate r m false (by simp)⟩,fun _ => rfl,rfl⟩⟩

/-- 兼见项的两种读法虽有同一个联合像，对同一张现成的记录却可给不同结果。
现代第六行的便秘明确为否，其余按所列选项给足。 -/
def withoutConstipation : Sheet :=
  { sample true 5 with has := fun a => a != "便秘" && (sample true 5).has a }

theorem extra_matters : ∀ b : Bool,
    modern ⟨false,b⟩ withoutConstipation ⟨true,true,true⟩ 5 ∧
    ¬modern ⟨true,b⟩ withoutConstipation ⟨true,true,true⟩ 5 := by decide

/-- 把上一组反证中的“不恶寒”和“渴”分开撤除；两项均不可省。 -/
theorem remove_thirst (r : Reading) :
    Observed r (one 0) false false false false := by
  refine ⟨true,(exact_at _ _ _ _ _).mpr ⟨⟨.inr (.inl ⟨0,rfl⟩),?_⟩,by simp⟩⟩
  intro i h
  have e : (0 : Row) = i := beq_iff_eq.mp h
  subst i
  rfl

/-- 同一方若已把观察列定到这三项，另一方不必暗带任何局部答案。
任意病例集可用同一读法同时复原，不逐案改义。 -/
theorem joint_family {I : Type} (r : Reading) (m : I → Vector)
    (z : I → Signs) (c w : I → Bool) :
    (∃ (s : I → Sheet) (d : I → Detail),
      ∀ i, modern r (s i) (z i) = m i ∧ ancient (z i) (d i) = (c i,w i)) ↔
    ∀ i, (Shape (m i) ∧ Enters r (m i) (z i)) ∧ (c i → (z i).chill) ∧
      w i = ((z i).fever && !(z i).chill && (z i).thirst) := by
  constructor
  · rintro ⟨s,d,h⟩ i
    exact (exact_at _ _ _ _ _).mp ⟨s i,d i,h i⟩
  · intro h
    have pick (i : I) : ∃ p : Sheet × Detail,
        modern r p.1 (z i) = m i ∧ ancient (z i) p.2 = (c i,w i) := by
      obtain ⟨s,d,fit⟩ := (exact_at _ _ _ _ _).mpr (h i)
      exact ⟨(s,d),fit⟩
    exact ⟨fun i => (Classical.choose (pick i)).1,
      fun i => (Classical.choose (pick i)).2,fun i => Classical.choose_spec (pick i)⟩

end MedicalHarness.Unified.Standard
