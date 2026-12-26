import Std

/-! “治未病”四处用例。每份病程属于同一人，时间取自然数。
“知肝傳脾”记为对将来的预期，与实际发生分开。 -/
namespace MedicalHarness.Prevention

universe u

inductive Organ where
  | liver | spleen | other
  deriving DecidableEq

inductive Phase where
  | onset | peak | decline
  deriving DecidableEq

structure History (Disease : Type u) where
  ill : Disease → Organ → Nat → Prop
  enters : Disease → Organ → Phase → Nat → Prop
  expects : Disease → Organ → Organ → Nat → Nat → Prop

inductive Target (Disease : Type u) where
  | whole
  | organ (o : Organ)
  | incoming (d : Disease) (o : Organ)
  | phase (d : Disease) (o : Organ) (s : Phase)

variable {Disease : Type u} (h : History Disease) (d : Disease) (t : Nat)

/-- “全身无病”看当下。其余三种“尚未”回看本病程直至 t，含 t。 -/
def Pending : Target Disease → Prop
  | .whole => ∀ a o, ¬h.ill a o t
  | .organ o => ∀ a i, i ≤ t → ¬h.ill a o i
  | .incoming a o => ∀ i, i ≤ t → ¬h.ill a o i
  | .phase a o s => ∀ i, i ≤ t → ¬h.enters a o s i

/-- 《素问》〈四氣調神大論篇第二〉。在所讨论的时刻有防治目标，
圣人所取的目标尚未形成。“不治已病”只限这项对照。 -/
def Suwen (care : Target Disease → Prop) :=
  (∃ a, care a) ∧ ∀ a, care a → Pending h t a

/-- 《灵枢》〈逆順第五十五〉。保留原句的六个对象，两处“其次”共用评语。
只比较原词，不据此断定临床价值相同。 -/
inductive Window where
  | beforeIllness | notYetStrong | declining | attacking | full | contrary

inductive Rank where
  | upper | next | lower

def Lingshu (rank : Window → Rank) :=
  rank .beforeIllness = .upper ∧ rank .notYetStrong = .next ∧ rank .declining = .next ∧
  rank .attacking = .lower ∧ rank .full = .lower ∧ rank .contrary = .lower

/-- 把“上工”所刺的时机对应到某一防治目标，另需此语义假设。 -/
def UpperReading (rank : Window → Rank) (aim : Target Disease) :=
  rank .beforeIllness = .upper → Pending h t aim

/-- 两书肝脾例共同的情境，只讨论已见肝病并预见传脾的情形。 -/
def LiverCase := h.ill d .liver t ∧ ∃ j, t < j ∧ h.expects d .liver .spleen t j

/-- 同一“實”字复用动作。脏腑之外的对象限定另记，不补写“氣”。 -/
structure Instruction where
  verb : String
  site : Organ
  qualifier : Option String
  deriving DecidableEq

def fortifySpleen : Instruction := ⟨"實", .spleen, none⟩
def fortifySpleenQi : Instruction := { fortifySpleen with qualifier := some "氣" }
def supplementSpleen : Instruction := { fortifySpleen with verb := "補" }

structure NanAdvice where
  recommends : Instruction → Prop
  preventEntry : Prop

def NanAdvice.fortifyQi (n : NanAdvice) := n.recommends fortifySpleenQi

/-- 《难经》七十七难。“無令得受”记为目的，不预设防治成功。 -/
def Nanjing (n : NanAdvice) := LiverCase h d t ∧ n.fortifyQi ∧ n.preventEntry

structure JinAdvice where
  seasonApplies : Prop
  spleenStrong : Prop
  resistant : Prop
  recommends : Instruction → Prop

def JinAdvice.fortify (j : JinAdvice) := j.recommends fortifySpleen
def JinAdvice.supplement (j : JinAdvice) := j.recommends supplementSpleen

/-- 保留“四季”一词的适用范围，不在此规定具体历法或日期。 -/
def Exception (j : JinAdvice) := j.seasonApplies ∧ j.spleenStrong ∧ j.resistant

def JinReading (j : JinAdvice) (general : Prop) :=
  LiverCase h d t ∧ general ∧ (Exception j → ¬j.supplement)

/-- 《金匮要略》第一篇 1.1。先试将“勿補”所指的情形从一般要求中划出。 -/
def Jingui (j : JinAdvice) := JinReading h d t j (¬Exception j → j.fortify)

/-- 另一断法保留无条件的“當先實脾”，例外只否定补。 -/
def JinguiUnrestricted (j : JinAdvice) := JinReading h d t j j.fortify

/-! 分书给出见证。 -/
def well : History Bool := ⟨fun _ _ _ => False, fun _ _ _ _ => False,
  fun _ _ _ _ _ => False⟩

theorem suwen_model : Suwen well 1 (· = .whole) := by
  refine ⟨⟨.whole, rfl⟩, ?_⟩
  rintro _ rfl
  exact fun _ _ => id

def ranks : Window → Rank
  | .beforeIllness => .upper
  | .notYetStrong | .declining => .next
  | .attacking | .full | .contrary => .lower

theorem lingshu_model : Lingshu ranks ∧ UpperReading well 1 ranks .whole :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => id⟩

theorem not_yet_strong_is_not_upper {rank : Window → Rank} (book : Lingshu rank) :
    rank .notYetStrong ≠ .upper := by
  rw [book.2.1]
  intro eq
  cases eq

/-- 病种 true 在时刻 1 见于肝，预见时刻 2 可能传脾。 -/
def liverOnly : History Bool where
  ill := fun a o i => a = true ∧ o = .liver ∧ i = 1
  enters := fun a o s i => a = true ∧ o = .liver ∧ s = .onset ∧ i = 1
  expects := fun a src dst i j => a = true ∧ src = .liver ∧ dst = .spleen ∧ i = 1 ∧ j = 2

theorem liver_example : LiverCase liverOnly true 1 :=
  ⟨⟨rfl, rfl, rfl⟩, 2, by decide, rfl, rfl, rfl, rfl, rfl⟩

def nan : NanAdvice := ⟨(· = fortifySpleenQi), True⟩
def ordinary : JinAdvice := ⟨True, False, False, fun a => a = fortifySpleen ∨ a = supplementSpleen⟩
def withhold : JinAdvice := ⟨True, True, True, fun _ => False⟩
def distinguish : JinAdvice := ⟨True, True, True, (· = fortifySpleen)⟩

theorem nanjing_model : Nanjing liverOnly true 1 nan :=
  ⟨liver_example, rfl, trivial⟩

theorem jingui_model :
    (Jingui liverOnly true 1 ordinary ∧ ¬Exception ordinary ∧ ordinary.fortify) ∧
    (Jingui liverOnly true 1 withhold ∧ Exception withhold ∧ ¬withhold.supplement) :=
  ⟨⟨⟨liver_example, fun _ => .inl rfl, fun e => e.2.1.elim⟩, fun e => e.2.1, .inl rfl⟩,
   ⟨⟨liver_example, fun ne => ne ⟨trivial, trivial, trivial⟩, fun _ => id⟩,
     ⟨trivial, trivial, trivial⟩, id⟩⟩

/-! 指称实验。 -/
theorem liver_excludes_whole (lc : LiverCase h d t) : ¬Pending h t .whole :=
  fun all => all d .liver lc.1

theorem organ_implies_incoming (s : Pending h t (.organ .spleen)) :
    Pending h t (.incoming d .spleen) := s d

theorem liver_and_spared_spleen :
    LiverCase liverOnly true 1 ∧ Pending liverOnly 1 (.organ .spleen) ∧
    ¬Pending liverOnly 1 .whole := by
  refine ⟨liver_example, ?_, liver_excludes_whole _ _ _ liver_example⟩
  rintro _ _ _ ⟨_, bad, _⟩
  cases bad

/-- 肝已受病而盛期未至。到过盛期后，单凭眼下不在盛期不能叫“未至”。 -/
theorem phase_model :
    liverOnly.ill true .liver 1 ∧ Pending liverOnly 1 (.phase true .liver .peak) ∧
    ¬Pending liverOnly 1 (.phase true .liver .onset) := by
  refine ⟨liver_example.1, ?_, fun prior => prior 1 (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl⟩⟩
  rintro _ _ ⟨_, _, bad, _⟩
  cases bad

theorem past_phase_excludes_pending {i : Nat} {o : Organ} {s : Phase} (before : i ≤ t)
    (past : h.enters d o s i) : ¬Pending h t (.phase d o s) :=
  fun pending => pending i before past

/-- 其他病种已及脾时，“脾未受此病”仍可成立。 -/
def otherIllness : History Bool :=
  { liverOnly with ill := fun a o i =>
      liverOnly.ill a o i ∨ (a = false ∧ o = .spleen ∧ i = 1) }

theorem incoming_not_organ :
    Nanjing otherIllness true 1 nan ∧ Pending otherIllness 1 (.incoming true .spleen) ∧
    ¬Pending otherIllness 1 (.organ .spleen) := by
  refine ⟨⟨⟨.inl liver_example.1, liver_example.2⟩, rfl, trivial⟩, ?_,
    fun all => all false 1 (Nat.le_refl _) (.inr ⟨rfl, rfl, rfl⟩)⟩
  rintro i _ (⟨_, bad, _⟩ | ⟨bad, _⟩) <;> cases bad

/-- 使用同一个人、疾病和时点，并把本次治未病对应到全身无病。 -/
theorem nanjing_whole_conflict {n : NanAdvice} (caseN : Nanjing h d t n)
    (whole : Pending h t .whole) : False := liver_excludes_whole h d t caseN.1 whole

theorem jingui_whole_conflict {j : JinAdvice} (caseJ : Jingui h d t j)
    (whole : Pending h t .whole) : False := liver_excludes_whole h d t caseJ.1 whole

theorem suwen_nanjing_conflict {care : Target Disease → Prop} {n : NanAdvice}
    (su : Suwen h t care) (na : Nanjing h d t n) (link : care .whole) : False :=
  nanjing_whole_conflict h d t na (su.2 .whole link)

theorem lingshu_jingui_conflict {rank : Window → Rank} {j : JinAdvice}
    (li : Lingshu rank) (ji : Jingui h d t j) (link : UpperReading h t rank .whole) : False :=
  jingui_whole_conflict h d t ji (link li.1)

/-- 同一目标改指脾，四处判断可以在同一时点相容。 -/
theorem joint_organ_model :
    Suwen liverOnly 1 (· = .organ .spleen) ∧ Lingshu ranks ∧
    UpperReading liverOnly 1 ranks (.organ .spleen) ∧
    Nanjing liverOnly true 1 nan ∧ Jingui liverOnly true 1 ordinary := by
  have spare := liver_and_spared_spleen.2.1
  refine ⟨⟨⟨.organ .spleen, rfl⟩, ?_⟩, lingshu_model.1, fun _ => spare,
    nanjing_model, jingui_model.1.1⟩
  rintro _ rfl
  exact spare

/-! 操作实验。“实其脾气”对应“实脾”与“实脾”对应“补脾”分两步。 -/
variable {n : NanAdvice} {j : JinAdvice}

theorem exception_blocks_supplement (ji : Jingui h d t j) (e : Exception j) :
    ¬j.supplement := ji.2.2 e

theorem ordinary_fortify (ji : Jingui h d t j) (ne : ¬Exception j) :
    j.fortify := ji.2.1 ne

theorem linked_conflict (na : Nanjing h d t n) (ji : Jingui h d t j)
    (e : Exception j) (link : n.fortifyQi → j.fortify)
    (same : j.fortify → j.supplement) : False :=
  ji.2.2 e (same (link na.2.1))

theorem unrestricted_conflict (ji : JinguiUnrestricted h d t j)
    (e : Exception j) (same : j.fortify → j.supplement) : False :=
  ji.2.2 e (same ji.2.1)

/-- 脾旺时仍实脾，区分实与补。两种金匮读法均满足。 -/
theorem different_actions_model :
    Nanjing liverOnly true 1 nan ∧ Jingui liverOnly true 1 distinguish ∧
    JinguiUnrestricted liverOnly true 1 distinguish ∧ Exception distinguish ∧
    (nan.fortifyQi ↔ distinguish.fortify) ∧ distinguish.fortify ∧ ¬distinguish.supplement :=
  by
    have no : ¬distinguish.supplement := by
      change supplementSpleen ≠ fortifySpleen
      decide
    exact ⟨nanjing_model, ⟨liver_example, fun _ => rfl, fun _ => no⟩,
      ⟨liver_example, rfl, fun _ => no⟩, ⟨trivial, trivial, trivial⟩,
      ⟨fun _ => rfl, fun _ => rfl⟩, rfl, no⟩

/-- 只在例外之外转用难经的建议，实与补可视为同一操作。 -/
def ScopedLink (a : NanAdvice) (b : JinAdvice) :=
  ¬Exception b → (a.fortifyQi ↔ b.fortify)

theorem scoped_same_action_model :
    Nanjing liverOnly true 1 nan ∧
    (Jingui liverOnly true 1 ordinary ∧ ¬Exception ordinary ∧ ScopedLink nan ordinary ∧
      (ordinary.fortify ↔ ordinary.supplement) ∧ ordinary.supplement) ∧
    (Jingui liverOnly true 1 withhold ∧ Exception withhold ∧ ScopedLink nan withhold ∧
      (withhold.fortify ↔ withhold.supplement) ∧ ¬withhold.supplement) :=
  ⟨nanjing_model, ⟨jingui_model.1.1, jingui_model.1.2.1,
      fun _ => ⟨fun _ => .inl rfl, fun _ => rfl⟩,
      ⟨fun _ => .inr rfl, fun _ => .inl rfl⟩, .inr rfl⟩,
    ⟨jingui_model.2.1, jingui_model.2.2.1, fun ne => (ne jingui_model.2.2.1).elim,
      Iff.rfl, id⟩⟩

/-- 也可把所防的阶段具体取为该病首次及脾。 -/
theorem joint_phase_model :
    Suwen liverOnly 1 (· = .phase true .spleen .onset) ∧ Lingshu ranks ∧
    UpperReading liverOnly 1 ranks (.phase true .spleen .onset) ∧
    Nanjing liverOnly true 1 nan ∧ Jingui liverOnly true 1 ordinary := by
  have late : Pending liverOnly 1 (.phase true .spleen .onset) := by
    rintro _ _ ⟨_, bad, _⟩
    cases bad
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, lingshu_model.1, fun _ => late, nanjing_model, jingui_model.1.1⟩
  rintro _ rfl
  exact late

/-- 同一预期、同一防治目的，允许第二个时点的实际结果不同。 -/
def laterEntry : History Bool where
  ill := fun a o i => liverOnly.ill a o i ∨ (a = true ∧ o = .spleen ∧ i = 2)
  enters := fun a o s i =>
    liverOnly.enters a o s i ∨ (a = true ∧ o = .spleen ∧ s = .onset ∧ i = 2)
  expects := liverOnly.expects

theorem forecast_open :
    (Nanjing liverOnly true 1 nan ∧ Pending liverOnly 1 (.incoming true .spleen) ∧
      ¬liverOnly.ill true .spleen 2) ∧
    (Nanjing laterEntry true 1 nan ∧ Pending laterEntry 1 (.incoming true .spleen) ∧
      laterEntry.ill true .spleen 2) := by
  refine ⟨⟨nanjing_model, organ_implies_incoming _ _ _ liver_and_spared_spleen.2.1, ?_⟩,
    ⟨⟨⟨.inl liver_example.1, liver_example.2⟩, rfl, trivial⟩, ?_, .inr ⟨rfl, rfl, rfl⟩⟩⟩
  · rintro ⟨_, bad, _⟩
    cases bad
  · rintro i le (⟨_, bad, _⟩ | ⟨_, _, rfl⟩)
    · cases bad
    · exact (by decide : ¬(2 ≤ 1)) le

/-- 记录字段保留限定词和动词的差异，不给同形动作另编号。 -/
theorem instruction_fields :
    fortifySpleenQi.verb = fortifySpleen.verb ∧ fortifySpleenQi.site = fortifySpleen.site ∧
    fortifySpleenQi.qualifier ≠ fortifySpleen.qualifier ∧
    fortifySpleen.site = supplementSpleen.site ∧
    fortifySpleen.verb ≠ supplementSpleen.verb := by decide

def outsideSeason : JinAdvice :=
  { ordinary with seasonApplies := False, spleenStrong := True, resistant := True }

/-- 单独拿掉“四季”的适用条件，不能仅由脾旺和不受邪触发这条例外。 -/
theorem season_matters :
    ∃ a, Jingui liverOnly true 1 a ∧ a.spleenStrong ∧ a.resistant ∧
      ¬a.seasonApplies ∧ ¬Exception a ∧ a.supplement :=
  ⟨outsideSeason,
    ⟨liver_example, fun _ => .inl rfl, fun e => e.1.elim⟩, trivial, trivial, id,
    fun e => e.1, .inr rfl⟩

end MedicalHarness.Prevention
