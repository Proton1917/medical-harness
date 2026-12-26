import MedicalHarness.Studies.NJMore
import MedicalHarness.Studies.NJ57
import MedicalHarness.Studies.Conflict

/-! 五十八、七十五难的采用读法与原读分别求值，不把两份断句同时计入证据。 -/
namespace MedicalHarness.Studies.NJReading
open MedicalHarness.Research MedicalHarness.Export NJCore NJMore

def adoptedPulses : Table :=
  NJ57.pulses.map fun r =>
    if r.1 == ["温病","据底本断句"] then (["热病"],r.2) else r

def pulseInputs := [["湿温","正文"],["湿温","异读"],["热病"],
  ["温病","据底本断句"],["行在诸经"]]

theorem detached :
    applyTable adoptedPulses ["热病"] = ["阴阳俱浮","浮之滑","沉之散涩"] ∧
    applyTable adoptedPulses ["温病","据底本断句"] = [] ∧
    applyTable adoptedPulses ["行在诸经"] = ["随经所在而取"] ∧
    applyTable adoptedPulses ["湿温","正文"] = ["阳弱","阴小急","阳濡"] ∧
    applyTable adoptedPulses ["湿温","异读"] = ["阳弱","阴小急","阳浮"] := by decide

/-- 断句只改变一条规则。两者都缺少对应输入时，任何其他给定词都不受影响。 -/
theorem unchanged (g : Terms) (noHeat : "热病" ∉ g) (noWarm : "温病" ∉ g) :
    applyTable adoptedPulses g = applyTable NJ57.pulses g := by
  have absent : ¬ ["温病","据底本断句"] ⊆ g := fun h => noWarm (h (by simp))
  have none : ¬ ["热病"] ⊆ g := fun h => noHeat (h (by simp))
  change applyTable (NJ57.pulses.take 6 ++ [(["热病"],["浮之滑","沉之散涩"])] ++
    NJ57.pulses.drop 7) g = applyTable (NJ57.pulses.take 6 ++
    [(["温病","据底本断句"],["浮之滑","沉之散涩"])] ++ NJ57.pulses.drop 7) g
  simp only [applyTable,List.flatMap_append,List.flatMap_singleton,if_neg none,if_neg absent]

def purpose (s : String) := if s == "欲令金不得平木" then "欲令金得平木" else s

def adoptedBalance : Table := NJ75.balance.map fun r => (r.1,r.2.map purpose)

theorem map_conclusions (rows : Table) (g : Terms) :
    applyTable (rows.map (fun r => (r.1,r.2.map purpose))) g =
      (applyTable rows g).map purpose := by
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    simp only [applyTable,List.map_cons,List.flatMap_cons,List.map_append] at *
    rw [ih]
    split <;> rfl

theorem balance_tests :
    applyTable adoptedBalance ["东方实","西方虚"] =
      ["肝实","肺虚","泻南火","补北水","欲令金得平木"] ∧
    applyTable adoptedBalance ["东方虚","西方实"] = [] ∧
    applyTable adoptedBalance ["木欲实"] = ["金当平"] := by decide

/-- 以实际是否平木为独立谓词。补泻目标与应当相平都不自带实现前提。 -/
def agrees (ought aim actual : Prop) := (ought → actual) ∧ (aim → actual)

theorem realized_positive (o a : Prop) : agrees o a True := ⟨fun _ => trivial,fun _ => trivial⟩

def given := ["东方实","西方虚","木欲实"]
def states (m : String → Prop) :=
  ∀ x ∈ applyTable adoptedBalance given, m x

theorem active (m : String → Prop) (h : states m) :
    m "金当平" ∧ m "欲令金得平木" :=
  ⟨h _ (by decide),h _ (by decide)⟩

theorem no_outcome :
    ∃ m n, states m ∧ states n ∧ m "已平木" ∧ ¬n "已平木" ∧
      ∀ x, x ≠ "已平木" → (m x ↔ n x) := by
  have gap : "已平木" ∉ applyTable adoptedBalance given := by decide
  refine ⟨fun x => x ∈ applyTable adoptedBalance given ∨ x = "已平木",
    fun x => x ∈ applyTable adoptedBalance given,fun _ h => .inl h,fun _ h => h,
    .inr rfl,gap,fun x ne => ?_⟩
  simp [ne]

/-- 同时实现的冲突属于原读的一种解释，保留“不”也可只限制直接手段。 -/
def indirect (direct ends : Prop) := ¬direct ∧ ends

theorem indirect_model : indirect False True ∧ agrees True True True :=
  ⟨⟨id,trivial⟩,realized_positive _ _⟩

inductive Extra | link | norm | goal deriving DecidableEq
def base (x : BalanceCase) := Norms x ∧ SameExample x
def assumptions (x : BalanceCase) : Extra → Prop
  | .link => LinkWood x
  | .norm => OughtRealized x 0
  | .goal => AimRealized x 0

theorem minimal : Conflict.Minimal base assumptions := by
  refine ⟨fun x h a => simultaneous x 0 h.1 h.2 (a .link) (a .norm) (a .goal),?_⟩
  intro i
  cases i with
  | link =>
    refine ⟨⟨True,True,False,False,True,True,True,fun _ => False⟩,
      ⟨⟨id,fun _ => ⟨trivial,trivial,trivial⟩⟩,trivial,trivial⟩,?_⟩
    intro k hk
    cases k <;> simp_all [assumptions,OughtRealized,AimRealized]
  | norm =>
    obtain ⟨n,s,l⟩ := flexible (fun _ => False)
    refine ⟨_,⟨n,s⟩,?_⟩
    intro k hk
    cases k with
    | link => exact l
    | norm => contradiction
    | goal => exact fun _ => id
  | goal =>
    obtain ⟨n,s,l⟩ := flexible (fun _ => True)
    refine ⟨_,⟨n,s⟩,?_⟩
    intro k hk
    cases k with
    | link => exact l
    | norm => exact fun _ => trivial
    | goal => contradiction

def extras : List Extra := [.link,.norm,.goal]

theorem verdict (keep : Extra → Bool) :
    Conflict.conflict extras keep = true ↔ ¬Conflict.feasible base assumptions (fun i => keep i = true) :=
  Conflict.check_iff minimal extras (by intro i; cases i <;> decide) keep

def examples := [["木欲实"],["东方实","西方虚"],["东方虚","西方实"],
  ["东方实","西方虚","木欲实"]]

def findings : List Finding := [
  ⟨"NJ57.attachment","五十八难改从《难经本义》断句，哪些脉候易主？",
   [⟨"NJ57",336,"濕溫之脈，陽濡（或作「浮」。）而弱，陰小而急。"⟩,
    ⟨"NJ57",336,"熱病之脈，陰陽俱浮。浮之而滑，沉之而（或無「而」字。）散濇，溫病之脈。"⟩,
    ⟨"NJ57",336,"行在諸經，不知何經之動也，各隨其經所在而取之"⟩],
   ["湿温阳部取濡，浮为异读。另一处断句让浮取滑、沉取散涩接热病。行在诸经仍须另有文字依据。",
    "分别检验正文与异读。比较两张表时不合并它们的输出。"],
   "两项取脉判断改属热病。温病不再由本表推出这两项，也没有推出其否定。两种湿温读法均不受断句影响。",
   .proved,[``compatible_table,``NJ57.pulses_cases,``detached,``unchanged,``exact_inputs],
   .obj [("原读",tableData NJ57.pulses pulseInputs),("校读",tableData adoptedPulses pulseInputs)]⟩,
  ⟨"NJ75.adopted","七十五难按滑寿疑衍说读，原有矛盾还成立吗？",
   [q413,q414,⟨"NJ78",438,"假令肝實而肺虛，肝者木也，肺者金也，金木當更相平，當知金平木"⟩],
   ["目的读作使金得平木。八十一难只用作篇内互证。另检验保留不字而只排除直接手段的读法。",
    "应当、目的和实际发生分别取值。若额外要求同一时点都实现，按同一正向结果检查。"],
   "校读只改目的项。两项都实现有相容模型。保留不字而限于手段时，未直接用金与终能平木也可并存。",
   .proved,[``compatible_table,``map_conclusions,``balance_tests,``realized_positive,``indirect_model],
   .obj [("原读",tableData NJ75.balance examples),("校读",tableData adoptedBalance examples)]⟩,
  ⟨"NJ75.outcome","采用金得平木后，能从目的与应当推出已经平木吗？",
   [q413,q414],
   ["同取东方实、西方虚和木欲实。模型满足校读表的全部正向判断，不加实现条件。"],
   "两模型都承认应当平木和使金得平木的目的。只改变是否已经平木，仍满足表中全部判断。",
   .insufficient,[``active,``no_outcome],tableData adoptedBalance [given]⟩,
  ⟨"NJ75.minimum","若把不字读作阻止金平木，推出矛盾最少还需哪些条件？",
   [q413,q414],
   ["固定东方实、西方虚和底本的否定目的读法。把比较的同一时点记作零。",
    "另试东方实推出木欲实、应当平木必实现、否定目的必实现。"],
   "三个条件同时启用才矛盾。去掉对应、应当实现或目的实现中任意一项，都可满足其余前提。这个结果只针对原读的强解释。",
   .proved,[``flexible,``simultaneous,``minimal,``verdict,``Conflict.proper_iff,``Conflict.subsets_cover],
   Conflict.encode extras (fun
     | .link => "东方实推出木欲实"
     | .norm => "应当平木必实现"
     | .goal => "不平木目的必实现")⟩]

end MedicalHarness.Studies.NJReading
