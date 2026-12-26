import MedicalHarness.Studies.WB06C
import MedicalHarness.Global.Semantics.Judgment
import MedicalHarness.Studies.X16
import MedicalHarness.Studies.WBMoreMechanisms
import MedicalHarness.Studies.WBPassagesMiddle
import MedicalHarness.Studies.WBPassagesLower
import MedicalHarness.Studies.VariantChecks

/-! 《温病条辨》。病例归类沿用 X04，证候及“主之”的许可读法沿用 Exceptions。
    第四条两支都核对本次观察是否落在明列例外，允许同一病例有多个归类。 -/
namespace MedicalHarness.Global.Books.WB
open MedicalHarness.Exceptions MedicalHarness.Studies
open Conflict WBCore

def eligible (w : X04.Cases) (i : Nat) (k : Kind) :=
  w k i ∧ ∀ j, text j = .excluded → ¬w j i

def applies (w : X04.Cases) (i : Nat) (k : Kind) (m : Timing) (s : Signs) (f : Exceptions.Formula) :=
  eligible w i k ∧ ByFourth (extend .silent) m k s f

theorem projection {w i k m s f} (ok : eligible w i k) :
    applies w i k m s f ↔ ByFourth (extend .silent) m k s f :=
  ⟨And.right, fun h => ⟨ok,h⟩⟩

theorem overlap_guard {w i} (damp : w Kind.dampWarmth i) (k m s f) :
    ¬applies w i k m s f :=
  fun h => h.1.2 .dampWarmth rfl damp

/-- 旧例 allAt 虽使九类非空，却不能作为两方均可达的证据。 -/
theorem overlap_control (m : Timing) :
    ByFourth (extend .silent) m .windWarmth earlyCold .guizhi ∧
    ¬applies (X04.allAt 1) 1 .windWarmth m earlyCold .guizhi :=
  ⟨(branch_examples (k := .windWarmth) WB01A.compatible.1 rfl).1,
    overlap_guard (w := X04.allAt 1) rfl _ _ _ _⟩

def reachable (w : X04.Cases) :=
  ∀ k, text k = .included → ∃ i, ∀ m,
    applies w i k m earlyCold .guizhi ∧ applies w i k m earlyHeat .yinqiao

/-- 九种证候归属共用一张表。编号是见证的索引，不给类属增加排他性公理。 -/
def casesTable : X04.Cases := fun k i => i = k.ctorIdx

theorem cases_live : X04.filled casesTable ∧ reachable casesTable := by
  refine ⟨fun _ _ => ⟨_,rfl⟩, ?_⟩
  intro k hk
  have ok : eligible casesTable k.ctorIdx k := by
    refine ⟨rfl, ?_⟩
    intro j hj eq
    have same : k = j := by
      change k.ctorIdx = j.ctorIdx at eq
      cases k <;> cases j <;> first | rfl | exact False.elim ((by decide : ¬_) eq)
    exact (by decide : Mention.included ≠ .excluded) (hk.symm.trans (same ▸ hj))
  refine ⟨k.ctorIdx, fun m => ?_⟩
  obtain ⟨a,b⟩ := branch_examples (timing := m) WB01A.compatible.1 hk
  exact ⟨⟨ok,a⟩,⟨ok,b⟩⟩

/-- 试撤三项之一。9 号为另设《难经》湿温例，10 号为其余各类的非空见证。 -/
def earlierTable (drop : Membership) (name : String) (i : Nat) : Prop :=
  if name = "湿温" then i = (if drop = .damp then 9 else Kind.dampWarmth.ctorIdx)
  else i = 10 ∨ (name = "温病" ∧ drop ≠ .level ∧ X04.named casesTable i)

def liveTables (t : Taxonomy) := inhabitedTables t ∧ reachable t.2

theorem release (d : Membership) :
    liveTables (earlierTable d, casesTable) ∧
    ∀ j, j ≠ d → correspondence (earlierTable d, casesTable) j := by
  refine ⟨⟨⟨?_,cases_live.1⟩,cases_live.2⟩, ?_⟩
  · intro k _
    change ∃ i, earlierTable d k i
    unfold earlierTable
    by_cases h : k = "湿温"
    · exact ⟨if d = .damp then 9 else Kind.dampWarmth.ctorIdx, by simp [h]⟩
    · exact ⟨10, by rw [if_neg h]; exact Or.inl rfl⟩
  intro j h
  cases j with
  | damp =>
    intro i e
    simpa [earlierTable,Ne.symm h] using e
  | level =>
    intro i e
    exact Or.inr ⟨rfl,Ne.symm h,e⟩
  | exclusive =>
    rintro ⟨i,hi,hw⟩
    cases d with
    | exclusive => exact h rfl
    | level => simp [earlierTable] at hi hw; exact (by decide : Kind.dampWarmth.ctorIdx ≠ 10) (hi.symm.trans hw)
    | damp =>
      simp [earlierTable] at hi hw
      rcases hw with e | ⟨k,_,e⟩
      · omega
      · rw [hi] at e
        change 9 = k.ctorIdx at e
        cases k <;> exact (by decide : ¬_) e

theorem simultaneous : Minimal liveTables correspondence :=
  ⟨fun t h => taxonomy_core.impossible t h.1, fun d => ⟨_,release d⟩⟩

theorem selection (keep : Membership → Bool) :
    conflict membershipList keep = true ↔ ¬feasible liveTables correspondence (fun i => keep i = true) :=
  check_iff simultaneous membershipList (by intro i; cases i <;> decide) keep

/-- 第五禁刺。读法同时控制同一输入上的条件。缺少汗证不能补成无汗。 -/
def fifth (adopt : Bool) := if adopt then X16.corrected else X16.original

theorem fifth_exact (a : Bool) (g : List String) :
    "不可刺" ∈ answers (fifth a) g ↔
    "热病" ∈ g ∧ (if a then "汗不出" else "汗大出") ∈ g ∧ "呕" ∈ g ∧ "下血" ∈ g := by
  cases a <;> simp [fifth,answers_iff,X16.original,X16.corrected]

theorem fifth_live (a : Bool) :
    answers (fifth a) (fifth a).needs = ["不可刺"] ∧
    answers (fifth a) ["热病","呕","下血"] = [] ∧
    answers (fifth a) (fifth (!a)).needs = [] := by
  cases a <;> decide


/-! 同一条给定证据可供多条原判断使用。只把主体、关系、对象、时段、
    发言者及规范或描述的区别放入键中。不能据此认定各处同形词确实同义。
    正文与注文共用模型。署名者的论述保留在报告关系内，不据转引转成吴氏主张。 -/
open MedicalHarness.Semantics

abbrev Target := String × String × String × String × String × Bool

def target (i : Item) : Target :=
  (i.frame.speaker,i.frame.subject,i.frame.time,i.claim.relation,i.claim.value,
   i.claim.mode == .advised || i.claim.mode == .permitted || i.claim.mode == .forbidden)

def supports (i : Item) := i.claim.mode = .stated ∨ i.claim.mode = .advised ∨ i.claim.mode = .permitted
def opposes (i : Item) := i.claim.mode = .denied ∨ i.claim.mode = .forbidden

/-- 在这个一致性试验中，宜蕴含可，禁排斥可。前件只读外给证据，不做闭包。 -/
def respects (rows : List Item) (e : Semantics.Evidence) (p : Target → Prop) :=
  ∀ i ∈ rows, e.Extends i.guard →
    (supports i → p (target i)) ∧ (opposes i → ¬p (target i))

def positiveSupport (rows : List Item) (e : Semantics.Evidence) (t : Target) :=
  ∃ i ∈ rows, supports i ∧ target i = t ∧ e.Extends i.guard

theorem rule_projection {i : Item} {e : Semantics.Evidence} (ok : e.Consistent)
    (valid : i.guard.Consistent) (h : supports i ∨ opposes i) :
    evaluate i i.frame e = .supported ↔ e.Extends i.guard := by
  have m : i.claim.mode.assertive = true := by
    rcases h with (h|h|h)|(h|h) <;> rw [h] <;> rfl
  rw [applies_iff, ← extends_iff_all ok]
  exact ⟨fun q => q.2.2.2.2, fun q => ⟨rfl,m,ok,valid,q⟩⟩

/-- 任意允许输入族上，统一解释存在当且仅当没有相反两项在同一输入可达。
    这只覆盖直接判断，不将未见支持解释为已获否定证据。 -/
theorem uniform_iff (rows : List Item) (allowed : Semantics.Evidence → Prop) :
    (∃ p : Semantics.Evidence → Target → Prop, ∀ e, allowed e → respects rows e (p e)) ↔
    ∀ a ∈ rows, ∀ b ∈ rows, supports a → opposes b → target a = target b →
      ∀ e, allowed e → e.Extends a.guard → e.Extends b.guard → False := by
  constructor
  · rintro ⟨p,h⟩ a ha b hb pos neg eq e ok left right
    exact (h e ok b hb right).2 neg (eq ▸ (h e ok a ha left).1 pos)
  · intro no
    refine ⟨positiveSupport rows, fun e ok b hb right => ⟨fun pos => ⟨b,hb,pos,rfl,right⟩, ?_⟩⟩
    rintro neg ⟨a,ha,pos,eq,left⟩
    exact no a ha b hb pos neg eq e ok left right

theorem overlap_iff {a b : Semantics.Evidence} (x : a.Consistent) (y : b.Consistent) :
    (∃ e : Semantics.Evidence, e.Consistent ∧ e.Extends a ∧ e.Extends b) ↔ a.agrees b = true := by
  rw [agrees_iff_possible x y]
  constructor
  · rintro ⟨e,ok,left,right⟩
    obtain ⟨w,h⟩ := (has_world e).mpr ok
    exact ⟨w,(extends_iff_all ok _).mp left w h,(extends_iff_all ok _).mp right w h⟩
  · rintro ⟨w,ha,hb⟩
    refine ⟨⟨a.present ++ b.present,a.absent ++ b.absent⟩,
      (has_world _).mp ⟨w,?_,?_⟩,?_,?_⟩
    · intro t h
      exact (List.mem_append.mp h).elim (ha.1 t) (hb.1 t)
    · intro t h
      exact (List.mem_append.mp h).elim (ha.2 t) (hb.2 t)
    · exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h⟩
    · exact ⟨fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h⟩

/-- 第 718 行。中阳本虚、误伤于药任一项即可导出内陷，不能漏掉前一项。 -/
theorem sinking_iff (before after injury : Prop) :
    (∃ enters, WBPassagesMiddle.Sink before after injury enters) ↔
    ((before ∨ injury) → after) := by
  constructor
  · rintro ⟨_,h⟩ trigger
    exact Classical.byContradiction fun no => h.1 no (trigger.elim h.2.1 h.2.2)
  · intro ok
    exact ⟨before ∨ injury,fun no h => no (ok h),Or.inl,Or.inr⟩

/-- 支饮按语仅否定十枣峻攻的必要性。独立改变禁止与次日条件并不改动两句。 -/
def tenDates (fresh weak prolonged risk necessary forbidden repeatNext : Prop) :=
  (fresh → weak → ¬necessary) ∧ (prolonged → risk → ¬necessary) ∧
  (necessary → ¬forbidden) ∧ (repeatNext → ¬forbidden)

theorem necessity_open (fresh weak prolonged risk : Prop) :
    tenDates fresh weak prolonged risk False True False ∧
    tenDates fresh weak prolonged risk False False True ∧
    tenDates fresh weak prolonged risk False False False := by
  simp [tenDates]


/-- 上焦篇第七、九条。输入限定为同一人的同一次太阴温病判断。
    脉候的部位与诊次是否能合并另外判断。 -/
def whitePositive (g : List String) :=
  ∀ a ∈ ["脉浮洪","舌黄","渴甚","大汗","面赤","恶热"], a ∈ g

def whiteNegative (g : List String) :=
  ∃ a ∈ ["脉浮弦而细","脉沉","不渴","汗不出"], a ∈ g

def permits (yes no license : Prop) := (yes → license) ∧ (no → ¬license)

theorem permission_iff (yes no : Prop) :
    (∃ p : Prop, permits yes no p) ↔ ¬(yes ∧ no) :=
  ⟨fun ⟨_,h⟩ ⟨y,n⟩ => h.2 n (h.1 y), fun h => ⟨yes,id,fun n y => h ⟨y,n⟩⟩⟩

theorem white_iff (g : List String) :
    (∃ p : Prop, permits (whitePositive g) (whiteNegative g) p) ↔
    (whitePositive g → ∀ a ∈ ["脉浮弦而细","脉沉","不渴","汗不出"], a ∉ g) := by
  rw [permission_iff]
  exact ⟨fun h y a listed present => h ⟨y,a,listed,present⟩,
    fun h ⟨y,a,listed,present⟩ => h y a listed present⟩

/-- 卷一第二十五条注与卷四《汗论》的通常论述共同支持当汗。
    试把通常论述扩至卷六兼风自汗这一支时，与该支禁汗相冲。 -/
def coldPolicy (broad wind spontaneous p : Prop) :=
  permits (broad ∨ ¬(wind ∧ spontaneous)) (wind ∧ spontaneous) p

theorem cold_iff (broad wind spontaneous : Prop) :
    (∃ p : Prop, coldPolicy broad wind spontaneous p) ↔ ¬(broad ∧ wind ∧ spontaneous) := by
  unfold coldPolicy
  rw [permission_iff]
  exact ⟨fun h ⟨b,z⟩ => h ⟨.inl b,z⟩,fun h ⟨b,z⟩ => b.elim (fun y => h ⟨y,z⟩) (fun n => n z)⟩

/-- 一套固定解释容纳通常支和禁例。全域以已确定这两项取值的观察为限。 -/
theorem cold_joint :
    ∃ p : Prop → Prop → Prop, (∀ w s, coldPolicy False w s (p w s)) ∧
      p False False ∧ ¬p True True :=
  ⟨fun w s => ¬(w ∧ s),fun _ _ => ⟨fun h => h.elim False.elim id,fun z n => n z⟩,
   fun h => h.1, fun n => n ⟨trivial,trivial⟩⟩

/-- 卷一暑温第二十四条注论“湿温不忌辛温”。只试验是否把总名下的“忌辛温”
    无例外传递给全部九类。另要求通常支至少一例，不能靠全域均不忌获得相容。 -/
def avoidRule (w : X04.Cases) (transfer : Prop) (avoids : Nat → Prop) :=
  (∀ i, w .dampWarmth i → ¬avoids i) ∧
  (transfer → ∀ i, X04.named w i → avoids i) ∧
  (∃ i, X04.named w i ∧ avoids i)

theorem avoid_iff {w : X04.Cases} (pop : X04.filled w) (live : reachable w) (transfer : Prop) :
    (∃ p, avoidRule w transfer p) ↔ ¬transfer := by
  obtain ⟨i,h⟩ := pop .dampWarmth (by decide)
  obtain ⟨j,jh⟩ := live .windWarmth rfl
  have ok := (jh .both).1.1
  have named : X04.named w j := ⟨.windWarmth,by decide,ok.1⟩
  exact ⟨fun ⟨_,n,y,_⟩ t => n i h (y t i ⟨.dampWarmth,by decide,h⟩),
    fun n => ⟨fun j => X04.named w j ∧ ¬w .dampWarmth j ∧ ¬w .summerHeat j,
      fun _ a b => b.2.1 a,fun t => False.elim (n t),
      ⟨j,named,named,ok.2 _ rfl,ok.2 _ rfl⟩⟩⟩

/-- 归类的两个跨书开关及互斥开关与无例外下传共同试验。一个模型同时要求
    第四条两支可达、湿温不忌辛温成立，不能逐项更换病例表。 -/
theorem joined_iff (keep : Membership → Bool) (transfer : Prop) :
    (∃ t : Taxonomy, liveTables t ∧ (∀ k, keep k = true → correspondence t k) ∧
      ∃ p, avoidRule t.2 transfer p) ↔
      (∃ k, keep k ≠ true) ∧ ¬transfer := by
  constructor
  · rintro ⟨t,h,k,p⟩
    exact ⟨(proper_iff simultaneous (fun i => keep i = true)).mp ⟨t,h,k⟩,
      (avoid_iff h.1.2 h.2 transfer).mp p⟩
  · rintro ⟨missing,no⟩
    obtain ⟨t,h,k⟩ := (proper_iff simultaneous (fun i => keep i = true)).mpr missing
    exact ⟨t,h,k,(avoid_iff h.1.2 h.2 transfer).mpr no⟩


/-- 原病篇的引文和吴氏合读分开。未采用例外读法时保留“必”。 -/
def springRule (except winter stores result : Prop) :=
  (except → WB00B.ExceptionReading winter stores result) ∧
  (¬except → WB00B.Literal winter stores result)

theorem spring_iff (except winter stores : Prop) :
    (∃ result, springRule except winter stores result) ↔ (winter → stores → except) := by
  constructor
  · rintro ⟨_,_,raw⟩ w s
    exact Classical.byContradiction fun h => WB00B.conflict (raw h) w s
  · intro ok
    exact ⟨winter ∧ ¬stores,fun _ => ⟨And.intro,fun s h => h.2 s⟩,
      fun no => ⟨fun w => ⟨w,fun s => no (ok w s)⟩,fun s h => h.2 s⟩⟩

theorem summer_iff (carry : Prop) :
    (∃ s : WBMoreMechanisms.Summer, WBMoreMechanisms.Read s ∧ s.summer ∧ s.cough ∧
       (carry → s.dampOrigin → s.dampInCough)) ↔ ¬carry :=
  ⟨fun ⟨_,h,u,c,k⟩ yes => WBMoreMechanisms.merge_conflict h u c (k yes),
   fun no => ⟨_,WBMoreMechanisms.distinct.1,WBMoreMechanisms.distinct.2.1,
     WBMoreMechanisms.distinct.2.2,fun yes => False.elim (no yes)⟩⟩

/-- 以旧表三项为背景。并名和强求一名一性味是独立开关。 -/
def tasteRule (merge unique : Prop) (taste : String → String → Prop) :=
  (∀ pair ∈ WBPassagesLower.traditional, taste pair.1 pair.2) ∧
  (merge → ∀ v, taste "生地" v ↔ taste "干地黄" v) ∧
  (unique → ∀ k a b, taste k a → taste k b → a = b)

theorem taste_iff (merge unique : Prop) :
    (∃ t, tasteRule merge unique t) ↔ ¬(merge ∧ unique) := by
  constructor
  · rintro ⟨_,h,m,u⟩ ⟨same,one⟩
    exact (by decide : "甘凉" ≠ "甘平")
      (u one "生地" _ _ (h ("生地","甘凉") (by decide))
        ((m same _).mpr (h ("干地黄","甘平") (by decide))))
  · intro no
    by_cases same : merge
    · refine ⟨fun k v => (k,v) ∈ WBPassagesLower.traditional ∨
        (k = "生地" ∧ v = "甘平") ∨ (k = "干地黄" ∧ v = "甘凉"),
        fun _ h => Or.inl h, ?_, fun u => False.elim (no ⟨same,u⟩)⟩
      intro _ v
      simp [WBPassagesLower.traditional, or_comm]
    · refine ⟨fun k v => (k,v) ∈ WBPassagesLower.traditional,
        fun _ h => h,fun m => False.elim (same m),?_⟩
      intro _ k a b h g
      simp [WBPassagesLower.traditional] at h g
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

/-- 四项旧题的条件合取。主体与状态完全按题给定，不从相容性倒推允许输入。
    无跨题等同前提，输出同时给出春病、湿因、内陷及药名性味关系。 -/
theorem four_iff (except winter stores carry before after injury merge unique : Prop) :
    (∃ result s enters t, springRule except winter stores result ∧
      WBMoreMechanisms.Read s ∧ s.summer ∧ s.cough ∧ (carry → s.dampOrigin → s.dampInCough) ∧
      WBPassagesMiddle.Sink before after injury enters ∧ tasteRule merge unique t) ↔
    (winter → stores → except) ∧ ¬carry ∧ ((before ∨ injury) → after) ∧ ¬(merge ∧ unique) := by
  rw [← spring_iff, ← summer_iff, ← sinking_iff, ← taste_iff]
  constructor
  · rintro ⟨r,s,e,t,hr,hs,a,b,c,he,ht⟩
    exact ⟨⟨r,hr⟩,⟨s,hs,a,b,c⟩,⟨e,he⟩,⟨t,ht⟩⟩
  · rintro ⟨⟨r,hr⟩,⟨s,hs,a,b,c⟩,⟨e,he⟩,⟨t,ht⟩⟩
    exact ⟨r,s,e,t,hr,hs,a,b,c,he,ht⟩


/-- “宜”与“可”保留各自的语气。只对可满足性作正反归并，不能据此互换结论。 -/
def active (rows : List Item) (e : Semantics.Evidence) (m : Mode) (a : Target) :=
  m.assertive = true ∧ ∃ i ∈ rows, e.Extends i.guard ∧ i.claim.mode = m ∧ target i = a

theorem modal_iff (rows : List Item) (e : Semantics.Evidence) :
    Possible (DirectModel (active rows e)) ↔ ∃ p, respects rows e p := by
  rw [direct_iff]
  constructor
  · rintro ⟨_,raw,norm⟩
    refine ⟨positiveSupport rows e, fun b hb eb => ⟨fun h => ⟨b,hb,h,rfl,eb⟩,?_⟩⟩
    rintro neg ⟨a,ha,pos,eq,ea⟩
    rcases pos with h|h|h <;> rcases neg with k|k
    · exact raw _ ⟨rfl,a,ha,ea,h,eq⟩ ⟨rfl,b,hb,eb,k,rfl⟩
    · simp [target,h,k] at eq
      exact (by decide : ¬_) eq.2.2.2.2.2
    · simp [target,h,k] at eq
      exact (by decide : ¬_) eq.2.2.2.2.2
    · exact (norm _ ⟨rfl,b,hb,eb,k,rfl⟩).1 ⟨rfl,a,ha,ea,h,eq⟩
    · simp [target,h,k] at eq
      exact (by decide : ¬_) eq.2.2.2.2.2
    · exact (norm _ ⟨rfl,b,hb,eb,k,rfl⟩).2 ⟨rfl,a,ha,ea,h,eq⟩
  · rintro ⟨p,ok⟩
    refine ⟨fun _ _ h => h.1,?_,?_⟩
    · rintro _ ⟨_,a,ha,ea,u,rfl⟩ ⟨_,b,hb,eb,v,eq⟩
      exact (ok b hb eb).2 (.inl v) (eq.symm ▸ (ok a ha ea).1 (.inl u))
    · rintro _ ⟨_,b,hb,eb,v,rfl⟩
      have no := (ok b hb eb).2 (.inr v)
      constructor
      · rintro ⟨_,a,ha,ea,u,eq⟩
        exact no (eq ▸ (ok a ha ea).1 (.inr (.inl u)))
      · rintro ⟨_,a,ha,ea,u,eq⟩
        exact no (eq ▸ (ok a ha ea).1 (.inr (.inr u)))


/-- 卷六《六气当汗不当汗论》“濕門亦有發汗之條，兼寒者也”。
    以适用情形为域，要求至少有一条，且所说的发汗条均限兼寒。
    所列是条文存在，不能由此推出真有患者接受过处置。 -/
def dampClause {α : Type} (indicated cold : α → Prop) :=
  (∃ x, indicated x) ∧ ∀ x, indicated x → cold x

theorem damp_nonempty {α : Type} {indicated cold : α → Prop}
    (h : dampClause indicated cold) :
    (∃ x, indicated x ∧ cold x) ∧ ¬(∀ x, ¬indicated x) := by
  obtain ⟨x,hx⟩ := h.1
  exact ⟨⟨x,hx,h.2 x hx⟩,fun no => no x hx⟩

/-- 两例都兼寒，仅一例落入发汗条。不得把必要性倒转成充分性。 -/
theorem damp_converse_open :
    ∃ indicate cold : Bool → Prop, dampClause indicate cold ∧
      (∃ x, cold x ∧ ¬indicate x) ∧ (∃ y, indicate y ∧ cold y) :=
  ⟨(· = true), fun _ => True, ⟨⟨true,rfl⟩,fun _ _ => trivial⟩,
    ⟨false,trivial,by decide⟩,⟨true,rfl,trivial⟩⟩

/-- 旧表给出有条件的引文定位，返回词是“有发汗之条”，不是“本例宜发汗”。 -/
theorem damp_reference (g : List String) :
    ("有发汗之条" ∈ answers WB06C.paths[12] g ↔ "湿门" ∈ g ∧ "兼寒" ∈ g) ∧
    "宜发汗" ∉ answers WB06C.paths[12] g := by
  change ("有发汗之条" ∈ answers ⟨1580,["湿门","兼寒"],["有发汗之条"]⟩ g ↔ _) ∧
    "宜发汗" ∉ answers ⟨1580,["湿门","兼寒"],["有发汗之条"]⟩ g
  simp [answers_iff]

end MedicalHarness.Global.Books.WB
