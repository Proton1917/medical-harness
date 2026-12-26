import MedicalHarness.Studies.JG16
import MedicalHarness.Studies.SH06B
import MedicalHarness.Global.Books.SH
import MedicalHarness.Studies.JG10
import MedicalHarness.Global.Semantics.Judgment
import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Studies.JG12B
import MedicalHarness.Studies.JG17A
import MedicalHarness.Studies.JG17B
import MedicalHarness.Studies.JGMoreNotes
import MedicalHarness.Studies.Conflict

namespace MedicalHarness.Global.Books.JG
open MedicalHarness.Studies MedicalHarness.Prevention

/-- 第12.41、17.2条。渴呕按事件给出，比较的是指定两次。每条判断也指向该对事件。
    水停、饮家、主方和欲解分列。欲解只表示预期。 -/
structure CourseModel where
  time : Event → Nat
  thirsty : Event → Prop
  vomits : Event → Prop
  water : Event → Event → Prop
  drink : Event → Event → Prop
  indicated : Event → Event → Prop
  easing : Event → Event → Prop

def forward (m : CourseModel) (t v : Event) :=
  m.thirsty t ∧ m.vomits v ∧ Event.Before m.time t v

def reverseOrder (m : CourseModel) (t v : Event) :=
  m.thirsty t ∧ m.vomits v ∧ Event.Before m.time v t

def clauses (m : CourseModel) :=
  ∀ t v, (forward m t v → m.water t v ∧ m.drink t v ∧ m.indicated t v) ∧
    (reverseOrder m t v → m.easing t v)

/-- 任意输入都有补全，固定同一套释义，不能按病例切换时间方向。 -/
def extend (time : Event → Nat) (thirst vomit : Event → Prop) : CourseModel :=
  let f := fun t v => thirst t ∧ vomit v ∧ Event.Before time t v
  ⟨time, thirst, vomit, f, f, f, fun t v => thirst t ∧ vomit v ∧ Event.Before time v t⟩

theorem extension (time : Event → Nat) (thirst vomit : Event → Prop) :
    clauses (extend time thirst vomit) :=
  fun _ _ => ⟨fun h => ⟨h,h,h⟩,id⟩

theorem legacy (m : CourseModel) (t v : Event) (a : m.thirsty t)
    (b : m.vomits v) (c : t.episode = v.episode) :
    forward m t v ↔ JG12B.after (m.time t) (m.time v) :=
  ⟨fun h => h.2.2.2, fun h => ⟨a,b,c,h⟩⟩

theorem matched {m : CourseModel} (h : clauses m) {t v : Event} (f : forward m t v) :
    m.water t v ∧ m.drink t v ∧ m.indicated t v ∧ ¬reverseOrder m t v := by
  obtain ⟨w,d,p⟩ := (h t v).1 f
  exact ⟨w,d,p,fun r => (Event.before_scope f.2.2).2.2.2 r.2.2⟩

theorem cross_episode (m : CourseModel) (t v : Event) (diff : t.episode ≠ v.episode) :
    ¬forward m t v ∧ ¬reverseOrder m t v :=
  ⟨fun h => diff h.2.2.1, fun h => diff h.2.2.1.symm⟩

/-- 若两次症状已知而时标未给，同一对不同事件可以作相反的补全。
    反序不推出无水停，正序也不把预期当成实际好转。 -/
theorem open_time (t v : Event) (same : t.episode = v.episode) (ne : t ≠ v) :
    ∃ a b c, clauses a ∧ clauses b ∧ clauses c ∧
      a.thirsty = b.thirsty ∧ a.vomits = b.vomits ∧
      forward a t v ∧ reverseOrder b t v ∧ ¬b.water t v ∧
      reverseOrder c t v ∧ c.water t v ∧ b.time = c.time ∧
      b.thirsty = c.thirsty ∧ b.vomits = c.vomits := by
  let a := extend (fun e => if e = t then 0 else 1) (· = t) (· = v)
  let b := extend (fun e => if e = v then 0 else 1) (· = t) (· = v)
  let c := { b with water := fun i j => b.water i j ∨ (i = t ∧ j = v) }
  have hb : clauses b := extension _ _ _
  have hc : clauses c := by
    intro i j
    exact ⟨fun h => ⟨Or.inl ((hb i j).1 h).1, ((hb i j).1 h).2⟩, (hb i j).2⟩
  have f : forward a t v := ⟨rfl,rfl,same, by simp [a,extend,Ne.symm ne]⟩
  have r : reverseOrder b t v := ⟨rfl,rfl,same.symm, by simp [b,extend,ne]⟩
  exact ⟨a,b,c,extension _ _ _,hb,hc,rfl,rfl,f,r,fun w =>
    (Event.before_scope r.2.2).2.2.2 w.2.2, r, Or.inr ⟨rfl,rfl⟩,rfl,rfl,rfl⟩

/-- 同次发作渴、呕、再渴，第一次渴不能替代第二次。 -/
theorem relapse (e : Episode) :
    ∃ m, clauses m ∧ forward m ⟨e,0⟩ ⟨e,1⟩ ∧ reverseOrder m ⟨e,2⟩ ⟨e,1⟩ ∧
      ¬forward m ⟨e,2⟩ ⟨e,1⟩ := by
  let m := extend Event.occurrence (fun i => i = ⟨e,0⟩ ∨ i = ⟨e,2⟩) (· = ⟨e,1⟩)
  exact ⟨m,extension _ _ _,⟨Or.inl rfl,rfl,rfl,Nat.zero_lt_succ _⟩,
    ⟨Or.inr rfl,rfl,rfl,Nat.lt_succ_self _⟩, fun h => (by decide : ¬2 < 1) h.2.2.2⟩

/-- 固定同一肝病及预见。《金匮》第一篇的三项例外证据只有全真才足以触发勿补。
    任一项明确为假才能排除例外。两种结果都未定时，要求可分别补全。 -/
def fits (s p r : Option Bool) (j : JinAdvice) :=
  Conflict.context j ∧
  (∀ b, s = some b → (j.seasonApplies ↔ b = true)) ∧
  (∀ b, p = some b → (j.spleenStrong ↔ b = true)) ∧
  (∀ b, r = some b → (j.resistant ↔ b = true))

theorem exception_rules {s p r : Option Bool} {j : JinAdvice} (h : fits s p r j) :
    (s = some true → p = some true → r = some true → ¬j.supplement) ∧
    (s = some false ∨ p = some false ∨ r = some false → j.fortify) := by
  obtain ⟨base, a, b, c⟩ := h
  refine ⟨fun x y z => base.2.2 ⟨(a _ x).mpr rfl, (b _ y).mpr rfl, (c _ z).mpr rfl⟩, ?_⟩
  intro outside
  apply base.2.1
  rintro ⟨u,v,w⟩
  rcases outside with x|y|z
  · exact Bool.false_ne_true ((a _ x).mp u)
  · exact Bool.false_ne_true ((b _ y).mp v)
  · exact Bool.false_ne_true ((c _ z).mp w)

theorem exception_open :
    (∃ j, fits none true true j ∧ MedicalHarness.Prevention.Exception j ∧ ¬j.supplement) ∧
    (∃ j, fits none true true j ∧ ¬MedicalHarness.Prevention.Exception j ∧
      j.fortify ∧ j.supplement) := by
  refine ⟨⟨withhold,⟨jingui_model.2.1,?_⟩,jingui_model.2.2⟩,
    ⟨Conflict.relaxed False True True,⟨Conflict.notExcept _ _ _ (by simp),?_⟩,?_,?_,?_⟩⟩
  all_goals simp [Conflict.relaxed, ordinary, withhold, MedicalHarness.Prevention.Exception,
    JinAdvice.fortify, JinAdvice.supplement]

/-- 版本 3 分项 JG17B.17@18 将生姜半夏汤条件错接到桂枝汤。
    对读两方的原分支与方后表，保留各自的“停後服”。 -/
def ginger := JG17A.branches[38]
def cinnamon := JG17B.branches[24]

theorem stop_sources :
    ginger.source = JG17A.q2661 ∧ cinnamon.source = JG17B.q2701 ∧
    ginger.needs = ["生姜半夏汤","呕止"] ∧
    cinnamon.needs = ["桂枝汤","一服汗出","病瘥"] ∧
    ginger.conclusion = "停后服" ∧ cinnamon.conclusion = "停后服" ∧
    JGMore.branchesJG17A.getLast?.map (·.needs) = some ["方题行2659","呕止"] ∧
    JGMore.branchesJG17B[0].needs = ["方题行2699","一服汗出","病瘥"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stop_iff (facts : JGCore.Context) :
    (JGCore.Applies ginger facts ↔ "生姜半夏汤" ∈ facts ∧ "呕止" ∈ facts) ∧
    (JGCore.Applies cinnamon facts ↔
      "桂枝汤" ∈ facts ∧ "一服汗出" ∈ facts ∧ "病瘥" ∈ facts) := by
  simp [JGCore.Applies, stop_sources.2.2.1, stop_sources.2.2.2.1]

theorem misplaced :
    JGCore.check cinnamon ["桂枝汤","呕止"] = false ∧
    JGCore.check cinnamon ["桂枝汤","一服汗出","病瘥"] = true ∧
    JGCore.check ginger ["生姜半夏汤","呕止"] = true ∧
    JGCore.check ginger ["生姜半夏汤","一服汗出","病瘥"] = false := by decide

/-- 两书既有前提矛盾的联合试验。固定肝实无例外、微弦不满的旧例。
    跨书共用“预期一律兑现”这个额外假设，避免为各病例分别改变解释。 -/
def oldCases (c : SH.Choice) (far : Bool) :=
  SH.alignments c ∧
  (∃ j m, JG01A.Reading far false liverOnly j m ∧ ¬MedicalHarness.Prevention.Exception j) ∧
  (∃ e d, JG10.Pattern True e False d ∧ (c.realize → e → False))

theorem joint_choices (c : SH.Choice) (far : Bool) :
    oldCases c far ↔ SH.alignments c ∧ far = false := by
  constructor
  · rintro ⟨s,⟨_,_,r,ne⟩,_⟩
    refine ⟨s,Bool.eq_false_iff.mpr ?_⟩
    rintro rfl
    exact JG01A.scope_conflict r ne
  · rintro ⟨s,rfl⟩
    have no := ((SH.old_choices c).mp s).2.2.2.2.1
    exact ⟨s,⟨_,_,JG01A.narrow_preserves.1,JG01A.narrow_preserves.2.1⟩,
      ⟨_,_,JG10.possible.1,fun k => (no k).elim⟩⟩

/-- 固定方剂及一次观察的输入，模型只承诺已触发的禁令，其他判断保持开放。
    兼容的总理论在含有此规则时继承正向结论，不可把缺证当反证。 -/
def repeatRule (rule : JGCore.Branch) (facts : JGCore.Context) : Theory Prop :=
  fun ban => JGCore.Applies rule facts → ban

theorem stop_query (rule : JGCore.Branch) (facts : JGCore.Context) :
    (Forced (repeatRule rule facts) id ↔ JGCore.Applies rule facts) ∧
    (Underdetermined (repeatRule rule facts) id ↔ ¬JGCore.Applies rule facts) := by
  have ok : repeatRule rule facts True := fun _ => trivial
  constructor
  · exact ⟨fun h => h.2 _ (id : repeatRule rule facts (JGCore.Applies rule facts)),
      fun a => ⟨⟨True,ok⟩,fun _ m => m a⟩⟩
  · constructor
    · rintro ⟨_,⟨_,valid,denied⟩⟩ yes
      exact denied (valid yes)
    · exact fun missing => ⟨⟨True,ok,trivial⟩,⟨False,missing,id⟩⟩

theorem stop_in_corpus {R P M : Type} (theory : CorpusTheory R P M) (p : P) (r : R)
    (modeled : Possible (theory.Models p)) (on : theory.accept p r)
    (rule : JGCore.Branch) (facts : JGCore.Context) (ban : M → Prop)
    (faithful : ∀ m, theory.meaning p r m → repeatRule rule facts (ban m))
    (trigger : JGCore.Applies rule facts) : Forced (theory.Models p) ban :=
  ⟨modeled, fun m h => faithful m (h r on) trigger⟩

/-- 仅在杏子汤三种具名候选的主列范围比较。两张方表取底本药名，三味说据《辑义》。
    三案交集并非失载的原方，尤其不能把药量或方后视为同一。 -/
def apricotLists := [X20.names SH06B.formulas[2].drugs, ["麻黃","甘草","杏仁"],
  X20.names JGMore.formsJG02B[1].drugs]

theorem candidate_intersection (x : String) :
    (∀ proposed ∈ apricotLists, x ∈ proposed) ↔ x ∈ ["麻黃","甘草","杏仁"] := by
  constructor
  · exact fun h => h _ (by decide)
  · intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      simp only [apricotLists,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] <;>
      decide

/-- 胶姜汤两种二味说只共用阿胶。以胶艾汤为基础的另外两说，
    即使不知道基础方的药列，另加干姜与不加也不能保持同一多重集。 -/
theorem ginger_variants (base : List String) :
    ¬(base ++ ["乾薑"]).Perm base ∧
    ¬(["乾薑","阿膠"] : List String).Perm ["生薑","阿膠"] ∧
    "阿膠" ∈ ["乾薑","阿膠"] ∧ "阿膠" ∈ ["生薑","阿膠"] := by
  refine ⟨fun h => ?_,fun h => ?_,by decide,by decide⟩
  · simpa using h.length_eq
  · exact (by decide : "乾薑" ∉ ["生薑","阿膠"]) (h.subset (by decide))

/-- 第十六篇两条共用一对事件；时间未知和同刻均不足以从这两条定远近。 -/
theorem blood_order (time : Event → Nat) (stool blood : Event) :
    JG16.branches[24].needs = ["下血","先便后血"] ∧
    JG16.branches[27].needs = ["下血","先血后便"] ∧
    ¬(Event.Before time stool blood ∧ Event.Before time blood stool) ∧
    (Event.Simultaneous time stool blood →
      ¬Event.Before time stool blood ∧ ¬Event.Before time blood stool) := by
  refine ⟨rfl,rfl,fun h => (Event.before_scope h.1).2.2.2 h.2,?_⟩
  intro h
  simp [Event.Before,h.2]

/-- 同一思水例中，金鉴补出的给水后仍呕、有饮只进入采用分支。
    两项缺一均不能按采用分支援用后句，不由此推出本方禁用。 -/
theorem water_readings (desire stillVomits retained : Prop) :
    ((desire ∧ stillVomits ∧ retained) → desire) ∧
    (desire → (¬(desire ∧ stillVomits ∧ retained) ↔ ¬stillVomits ∨ ¬retained)) := by
  exact ⟨And.left,fun _ => by grind⟩

/-- 第1.13条，“咽”在师答所列九项中的位置独立于哽塞或咽痛的释义。 -/
def yinSigns (sense : String) :=
  ["咳","上氣","喘","噦",sense,"腸鳴","脹滿","心痛","拘急"]

theorem yin_fifth (sense : String) :
    (yinSigns sense).length = 9 ∧ (yinSigns sense)[4]? = some sense ∧
    (yinSigns sense).eraseIdx 4 = (yinSigns "咽").eraseIdx 4 :=
  ⟨rfl,rfl,rfl⟩

theorem yin_not_identified :
    (yinSigns "咽痛")[4]? ≠ (yinSigns "咽中哽塞")[4]? ∧
    (yinSigns "咽痛").length = (yinSigns "咽中哽塞").length := by decide

/-- 第20.1条。只接受逆治及复加吐下这段前件、而未定“之”的所指，
    同一停止要求容许两种不同的宾语。不能把注家的选择直接归给底本。 -/
theorem missing_object {α : Type} (x y : α) (ne : x ≠ y) :
    ∃ a b : α → Prop, a x ∧ ¬a y ∧ b y ∧ ¬b x ∧ (∃ z, a z) ∧ (∃ z, b z) :=
  ⟨(· = x),(· = y),rfl,Ne.symm ne,rfl,ne,⟨x,rfl⟩,⟨y,rfl⟩⟩

end MedicalHarness.Global.Books.JG
