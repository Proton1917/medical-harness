import MedicalHarness.Global.Books.BC
import MedicalHarness.Global.Books.JG
import MedicalHarness.Studies.SH11B

/-! 在固定方本和施用事件上比较方药规则。主列、制法、剂次、反应、建议分开解释。 -/
namespace MedicalHarness.Unified.Medication
open MedicalHarness.Global MedicalHarness.Global.Books MedicalHarness.Studies

section Replace
variable {Item Context Answer : Type}

/-- 允许的查询和使用情境都由 c 指定。Answer 可取适用性与全部可能答案的有序对。 -/
def Interchange (q : Context → List Item → Answer) (a b : Item) :=
  ∀ c l r, q c (l ++ a :: r) = q c (l ++ b :: r)

/-- 逐处可换恰好保证任意多个位置一起换也可接受。每一步保留已有替换。 -/
theorem substitute_iff (q : Context → List Item → Answer) (R : Item → Item → Prop) :
    (∀ a b, R a b → Interchange q a b) ↔
    ∀ ps : List (Item × Item), (∀ p ∈ ps, R p.1 p.2) →
      ∀ c l r, q c (l ++ ps.map Prod.fst ++ r) = q c (l ++ ps.map Prod.snd ++ r) := by
  constructor
  · intro h ps
    induction ps with
    | nil => intros; rfl
    | cons p ps ih =>
      intro ok c l r
      have first := h p.1 p.2 (ok p (by simp)) c l (ps.map Prod.fst ++ r)
      have rest := ih (fun w hw => ok w (by simp [hw])) c (l ++ [p.2]) r
      simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] at rest ⊢
      exact first.trans rest
  · intro h a b hab c l r
    simpa using h [(a,b)] (by simp [hab]) c l r

/-- 若前后配伍也在查询范围内，就不能只查单味。两个药位的记录完全相同，
    加入同一配伍后可以分别满足与不满足指定的组合条件。 -/
theorem alone_insufficient :
    ∃ q : Unit → List Bool → Bool, q () [true] = q () [false] ∧
      ¬Interchange q true false := by
  let q := fun (_ : Unit) (ls : List Bool) => ls.contains true && ls.contains false
  exact ⟨q, rfl, fun h => (by decide : true ≠ false) (h () [] [false])⟩
end Replace

open BCCore

/-- 保留整个本草主表。任何把同一条的部位抹平的编码，均不能在
    全部相容模型内恢复利小便判断，甚至允许解码器知道完整模型。 -/
theorem root_required {K : Type} (key : Claim → K)
    (merged : key ⟨53,.part,"其根",.effect,"","利","小便"⟩ = key (BC.benefit 53 "旋花")) :
    ∃ m, Fits BC346.allRows m ∧ ¬∃ f : K → Prop, ∀ x, f (key x) ↔ m x := by
  obtain ⟨m,hm,r,_,_,w,_⟩ := BC.role_models False False
  refine ⟨m,hm,?_⟩
  rintro ⟨f,ok⟩
  exact w.mp ((ok _).mp (merged ▸ (ok _).mpr r))

/-- 固定同一对相畏或相杀材料。两项仅给一项时，另一项正反均可。
    此处的反面是序录“不尔”读作明禁的范围。 -/
theorem two_requirements (a b : Option Bool) :
    (∀ x y, Completes a x → Completes b y → BC000.allowed x y = true) ↔
    a = some true ∧ b = some true := by
  simp only [BC000.guarded_permission]
  exact (SH.both a b).symm

/-- 试设相畏或相杀，且毒性证据能从条目转到这次配合。
    保留全部单味记录，连同固定的药对、受药者等资料均可供解码。
    唯一未给的是配合语境中的“宜制”。 -/
theorem no_unary_decoder {U : Type} (extra : U) (d : Drug) (hd : d ∈ BC.trio) :
    (∃ m, Fits BC346.allRows m) ∧
    ¬∃ f : (Claim → Prop) → U → Bool, ∀ m, Fits BC346.allRows m →
      ∀ t, d.main.tox.assertion = some t → ∀ needs, f m extra = BC000.allowed t needs := by
  obtain ⟨m,hm,_⟩ := BC.role_models True False
  refine ⟨⟨m,hm⟩,?_⟩
  rintro ⟨f,h⟩
  have v := h m hm true (BC.column_limit.2.1 d hd).1
  exact (by decide : true ≠ false) ((v true).symm.trans (v false))

/-- 三味等分作为复方查询。任意逐味的整数评分相加后作一次阈值比较，
    均不能在此四个正份数输入上如实判断。 -/
theorem no_additive_threshold (f g h : Nat → Int) (k : Int) :
    ¬∀ x y z : Nat, 0 < x → 0 < y → 0 < z →
      (k ≤ f x + g y + h z ↔ x = y ∧ y = z) := by
  intro ok
  have a := (ok 1 1 1 (by decide) (by decide) (by decide)).mpr ⟨rfl,rfl⟩
  have b := (ok 2 2 2 (by decide) (by decide) (by decide)).mpr ⟨rfl,rfl⟩
  have c := mt (ok 1 2 2 (by decide) (by decide) (by decide)).mp (by decide)
  have d := mt (ok 2 1 1 (by decide) (by decide) (by decide)).mp (by decide)
  omega

/-- 在同量纲、同单位且各味正量下，比例和一味绝对量共同恢复全部用量。 -/
theorem scale_anchor {I : Type} (a b : I → Nat) (i : I) (positive : 0 < a i) :
    a = b ↔ a i = b i ∧ ∀ j, a i * b j = b i * a j := by
  constructor
  · rintro rfl
    exact ⟨rfl,fun _ => rfl⟩
  · rintro ⟨same,ratio⟩
    funext j
    exact Nat.eq_of_mul_eq_mul_left positive (by rw [ratio j, same])

theorem ratio_only :
    ∃ a b : Bool → Nat, (∀ j, a j > 0 ∧ b j > 0 ∧ a true * b j = b true * a j) ∧ a ≠ b :=
  ⟨fun _ => 1,fun _ => 2,fun _ => by simp,fun e => (by decide : (1:Nat) ≠ 2) (congrFun e true)⟩

/-- 比较药列可保留的信息。仅比较表内的药名、制字和剂量记法。 -/
theorem preparations :
    (SH05B.formulas[2].drugs[5].raw = SH05B.formulas[13].drugs[2].raw ∧
      SH05B.formulas[2].drugs[5].wording = "附子（一枚，炮，去皮，破八片）" ∧
      SH05B.formulas[13].drugs[2].wording = "附子（一枚，生用，去皮，破八片）") ∧
    (X20.names SH05B.formulas[0].drugs = X20.names JGMore.formsJG17B[0].drugs ∧
      SH05B.formulas[0].drugs[3].wording = "生薑（三兩，切）" ∧
      JGMore.formsJG17B[0].drugs[3].wording = "生薑（三兩）") ∧
    ((SH05B.drugsAt 5).Perm (SH05B.drugsAt 6) ∧
      SH05B.formulas[5].drugs[0].wording = "桂枝（一兩十六銖，去皮）" ∧
      SH05B.formulas[6].drugs[0].wording = "桂枝（一兩十七銖，去皮）") := by
  refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,?_,rfl,rfl⟩
  decide

/-- 加减按对某味最后写入的量解释，none 表示明确去掉。不是对未列项的判定。 -/
def change (k : String) (v : Option Nat) (s : String → Option Nat) :=
  fun j => if j = k then v else s j

theorem edit_order (a b : String) (x y : Option Nat) (s : String → Option Nat) :
    change a x (change b y s) = change b y (change a x s) ↔ a ≠ b ∨ x = y := by
  constructor
  · intro e
    by_cases h : a = b
    · subst b
      exact .inr (by simpa [change] using congrFun e a)
    · exact .inl h
  · rintro (h|rfl) <;> funext j <;> unfold change <;> split <;> split <;> simp_all

theorem onion_order (s : String → Option Nat) :
    change "蔥" none (change "蔥" (some 9) s) ≠
    change "蔥" (some 9) (change "蔥" none s) := by
  rw [Ne, edit_order]
  simp

section NextDay
/-- 以同人、同一既施方及同一反应窗口为前提，两个读数始终来自一个补全。 -/
def Triggers (e p : Option Bool) (s j : Prop) :=
  ∃ x y, Completes e x ∧ Completes p y ∧
    (s ↔ X20.nextSong (x = true) (y = true)) ∧ (j ↔ X20.nextJin (x = true))

/-- 双向刻画全部部分记录。第二项未记在未下支上无碍。 -/
theorem triggers_iff (e p : Option Bool) (s j : Prop) :
    Triggers e p s j ↔
      (Completes e true ∧ Completes p true ∧ s ∧ ¬j) ∨
      (Completes e false ∧ ¬s ∧ j) ∨
      (Completes e true ∧ Completes p false ∧ ¬s ∧ ¬j) := by
  obtain ⟨y,hy⟩ := SH.extensible p
  constructor
  · rintro ⟨x,z,hx,hz,hs,hj⟩
    cases x <;> cases z <;> simp [X20.nextSong,X20.nextJin] at hs hj <;> grind
  · rintro (⟨he,hp,hs,hj⟩|⟨he,hs,hj⟩|⟨he,hp,hs,hj⟩)
    · exact ⟨true,true,he,hp,by simp [X20.nextSong,hs],by simp [X20.nextJin,hj]⟩
    · exact ⟨false,y,he,hy,by simp [X20.nextSong,hs],by simp [X20.nextJin,hj]⟩
    · exact ⟨true,false,he,hp,by simp [X20.nextSong,hs],by simp [X20.nextJin,hj]⟩

theorem four_records :
    (∀ s j, Triggers (some true) (some true) s j ↔ s ∧ ¬j) ∧
    (∀ p s j, Triggers (some false) p s j ↔ ¬s ∧ j) ∧
    (∀ s j, Triggers (some true) (some false) s j ↔ ¬s ∧ ¬j) ∧
    (∀ s j, Triggers none none s j ↔ ¬(s ∧ j)) := by
  simp only [triggers_iff, completes_iff]
  grind

/-- 未记下否时，填成“未下”恰好把《金匮》分支从可触发改成必触发，
    并删掉至少一个可能的联合答案。 -/
theorem silence_control (p : Option Bool) :
    Triggers none p False True ∧
    (∃ s, Triggers none p s False ∧ ¬Triggers (some false) p s False) ∧
    ¬SH.jin none ∧ SH.jin (some false) := by
  obtain ⟨v,hv⟩ := SH.extensible p
  refine ⟨(triggers_iff _ _ _ _).mpr (.inr (.inl ⟨by simp [Completes],id,trivial⟩)),
    ⟨v = true,⟨true,v,by simp [Completes],hv,by simp [X20.nextSong],by simp [X20.nextJin]⟩,
      by simp [four_records.2.1]⟩,by simp [SH.jin],rfl⟩

/-- 两个量的文字全相同也不能把次日分支互换。 -/
theorem collation_boundary (l m : Bool) :
    (X20.collation l m = X20.transmitted ↔ l ∧ m) ∧
    ¬(∀ x y : Prop, X20.nextSong x y ↔ X20.nextJin x) :=
  ⟨X20.compare_iff l m,BC.column_limit.2.2⟩

/-- exactOnly 是额外的必要条件读法。q 表示对同一个次日动作的要求。 -/
def Rule (trigger exactOnly q : Prop) :=
  (trigger → q) ∧ (exactOnly → q → trigger)

def Joint (s j exactS exactJ same : Prop) :=
  ∃ q r : Prop, Rule s exactS q ∧ Rule j exactJ r ∧ (same → (q ↔ r))

/-- 不合并两项要求时，两个触发条件本身给出一个共同见证。合并时恰有两类障碍。 -/
theorem joint_iff (s j exactS exactJ same : Prop) :
    Joint s j exactS exactJ same ↔
    ¬(same ∧ j ∧ exactS ∧ ¬s) ∧ ¬(same ∧ s ∧ exactJ ∧ ¬j) := by
  constructor
  · rintro ⟨q,r,⟨sq,qs⟩,⟨jr,rj⟩,eq⟩
    exact ⟨fun ⟨h,hj,x,n⟩ => n (qs x ((eq h).mpr (jr hj))),
      fun ⟨h,hs,x,n⟩ => n (rj x ((eq h).mp (sq hs)))⟩
  · rintro ⟨a,b⟩
    refine ⟨s ∨ (same ∧ j), j ∨ (same ∧ s), ⟨Or.inl,?_⟩,⟨Or.inl,?_⟩,?_⟩ <;> grind

/-- 无论模型怎样内部表示，所有允许输入都有共同要求的最大域。 -/
theorem largest_domain (D : Prop → Prop → Prop) (exactS exactJ : Prop) :
    (∀ x y, D x y → Joint (X20.nextSong x y) (X20.nextJin x) exactS exactJ True) ↔
    ∀ x y, D x y → (exactS → x) ∧ (exactJ → ¬(x ∧ y)) := by
  simp only [joint_iff,X20.nextSong,X20.nextJin]
  grind

theorem universal_iff (exactS exactJ : Prop) :
    (∀ x y, Joint (X20.nextSong x y) (X20.nextJin x) exactS exactJ True) ↔
    ¬exactS ∧ ¬exactJ := by
  constructor
  · intro h
    have t := (largest_domain (fun _ _ => True) exactS exactJ).mp (fun x y _ => h x y)
    exact ⟨fun e => (t False False trivial).1 e,fun e => (t True True trivial).2 e ⟨trivial,trivial⟩⟩
  · intro h x y
    simp [joint_iff,h.1,h.2]

/-- 共同读法、共同动作，不要求未触发的一方必作反向断言。 -/
def Answer (e p : Option Bool) (exactS exactJ q : Prop) :=
  ∃ s j, Triggers e p s j ∧ Rule s exactS q ∧ Rule j exactJ q

/-- 对两种读法开关及一切部分输入列全要求 q 的肯否模型。
    已下已除时，若两方都只给充分条件，则肯否均可。 -/
theorem answer_iff (e p : Option Bool) (exactS exactJ : Prop) :
    (Answer e p exactS exactJ True ↔
      (Completes e true ∧ Completes p true ∧ ¬exactJ) ∨
      (Completes e false ∧ ¬exactS) ∨
      (Completes e true ∧ Completes p false ∧ ¬exactS ∧ ¬exactJ)) ∧
    (Answer e p exactS exactJ False ↔ Completes e true ∧ Completes p false) := by
  constructor
  · constructor
    · rintro ⟨s,j,tr,hs,hj⟩
      rw [triggers_iff] at tr
      unfold Rule at hs hj
      grind
    · rintro (⟨a,b,c⟩|⟨a,c⟩|⟨a,b,c,d⟩)
      · exact ⟨True,False,(triggers_iff _ _ _ _).mpr (.inl ⟨a,b,trivial,id⟩),
          by simp [Rule],by simp [Rule,c]⟩
      · exact ⟨False,True,(triggers_iff _ _ _ _).mpr (.inr (.inl ⟨a,id,trivial⟩)),
          by simp [Rule,c],by simp [Rule]⟩
      · exact ⟨False,False,(triggers_iff _ _ _ _).mpr (.inr (.inr ⟨a,b,id,id⟩)),
          by simp [Rule,c],by simp [Rule,d]⟩
  · constructor
    · rintro ⟨s,j,tr,hs,hj⟩
      rw [triggers_iff] at tr
      unfold Rule at hs hj
      grind
    · rintro ⟨a,b⟩
      exact ⟨False,False,(triggers_iff _ _ _ _).mpr (.inr (.inr ⟨a,b,id,id⟩)),
        by simp [Rule],by simp [Rule]⟩
end NextDay

/-- 两书同指一次给药的“下”、同指次日要求，且能独立判断病仍在。
    对五项证据逐一设开关。撤去对齐时，两书才可以各取不同的反应。 -/
def Transfer (aligned action sh jg persists q : Prop) :=
  ∃ x y p r : Prop, (aligned → (x ↔ y)) ∧ (action → (q ↔ r)) ∧
    (sh → X20.nextSong x p → q) ∧ (jg → X20.nextJin y → r) ∧ (persists → p)

theorem transfer_iff (aligned action sh jg persists : Prop) :
    Transfer aligned action sh jg persists True ∧
    (Transfer aligned action sh jg persists False ↔
      ¬(aligned ∧ action ∧ sh ∧ jg ∧ persists)) := by
  refine ⟨⟨True,True,True,True,by simp⟩,?_⟩
  constructor
  · rintro ⟨x,y,p,r,h⟩
    simp only [X20.nextSong, X20.nextJin] at h
    grind
  · intro missing
    refine ⟨aligned ∧ action ∧ jg,action ∧ jg,persists,¬action,?_⟩
    simp only [X20.nextSong, X20.nextJin]
    grind

/-- 任一方向的障碍按正向规则、动作同指、反向规则和两项反应证据分解。
    第一式取《伤寒论》正向、《金匮》反向。第二式对调，病是否仍在不再需要。 -/
theorem minimal_obstructions (forward same converse down persists : Prop) :
    ((∃ x y q r : Prop, (down → x) ∧ (persists → y) ∧
       (forward → X20.nextSong x y → q) ∧ (same → (q ↔ r)) ∧
       (converse → r → X20.nextJin x)) ↔
      ¬(down ∧ persists ∧ forward ∧ same ∧ converse)) ∧
    ((∃ x y q r : Prop, (down → ¬x) ∧
       (forward → X20.nextJin x → q) ∧ (same → (q ↔ r)) ∧
       (converse → r → X20.nextSong x y)) ↔
      ¬(down ∧ forward ∧ same ∧ converse)) := by
  simp only [X20.nextSong,X20.nextJin]
  constructor
  · constructor
    · rintro ⟨x,y,q,r,h⟩
      grind
    · intro h
      exact ⟨down,persists,forward ∧ down ∧ persists,
        same ∧ forward ∧ down ∧ persists,by grind⟩
  · constructor
    · rintro ⟨x,y,q,r,h⟩
      grind
    · intro h
      exact ⟨¬down,True,forward ∧ down,same ∧ forward ∧ down,by grind⟩

/-- 同一方本，对强人与羸人的剂量记载可分。底本与两种校读下均成立。
    仅为原词，强、羸不据缺记互补。 -/
theorem recipient (l m : Bool) :
    SHMoreSteps.notes07B[0].requires = ["强人"] ∧
    SHMoreSteps.notes07B[1].requires = ["羸人"] ∧
    SHMoreSteps.notes07B[0].thenText = "一钱匕" ∧
    SHMoreSteps.notes07B[1].thenText = "半钱" ∧
    (X20.collation l m).2 ≠ "半錢" ∧
    SH11B.formulas[13].drugs[2].wording = "乾薑（三兩，強人可四兩）" := by
  cases l <;> cases m <;> decide

/-- 只对已记录的施用事件提问。制本号指同一病程中的制备记录，序数从一开始。 -/
structure Dose where
  event : Event
  administrator : Nat
  preparation : Nat
  ordinal : Nat
  name : String
  deriving DecidableEq

/-- 反应按受药者及剂次记。呕止与病瘥、汗出分别可未知。 -/
structure Response where
  vomitStopped : Option Bool
  sweat : Option Bool
  recovered : Option Bool

def facts (d : Dose) (v : Response) : JGCore.Context :=
  [d.name] ++ (if v.vomitStopped = some true then ["呕止"] else []) ++
    (if d.ordinal = 1 ∧ v.sweat = some true then ["一服汗出"] else []) ++
    (if v.recovered = some true then ["病瘥"] else [])

def Stop (d : Dose) (v : Response) :=
  JGCore.Applies JG.ginger (facts d v) ∨ JGCore.Applies JG.cinnamon (facts d v)

/-- 输入方名限这两方，反应资料不能伪装成方名。两方共用既有《金匮》分支，
    桂枝汤又与《伤寒论》初服停止判据相接。 -/
theorem stop_projection (d : Dose) (v : Response)
    (scope : d.name = "生姜半夏汤" ∨ d.name = "桂枝汤") :
    Stop d v ↔
      (d.name = "生姜半夏汤" ∧ v.vomitStopped = some true) ∨
      (d.name = "桂枝汤" ∧ d.ordinal = 1 ∧ SH.stop v.sweat v.recovered) := by
  unfold Stop
  rw [(JG.stop_iff _).1,(JG.stop_iff _).2]
  rcases scope with h|h <;> simp only [facts,h,SH.stop] <;> split <;> split <;> split <;> simp_all <;> grind

/-- 给定同一次初服桂枝汤汗出、病瘥的独立读法对齐，即使完全改变呕止记录，
    两处停止条件仍相同。 -/
theorem cinnamon_agreement (d : Dose) (name : d.name = "桂枝汤") (n : d.ordinal = 1)
    (v : Response) (w r : Option Bool) (sweat : v.sweat = w) (recovery : v.recovered = r) :
    Stop d v ↔ SH.stop w r := by
  rw [stop_projection d v (.inr name)]
  simp [name,n,sweat,recovery]

/-- 两剂共用任何编码，若要恢复所有给证下的两条停止判断，
    对适用的施用事件必须单射。逆向构造只在编码的像上读取。 -/
def InScope (d : Dose) := 0 < d.ordinal ∧
  (d.name = "生姜半夏汤" ∨ (d.name = "桂枝汤" ∧ d.ordinal = 1))

theorem dose_key_iff {K : Type} (key : Dose → K) (records : Dose → Prop)
    (valid : ∀ d, records d → InScope d) :
    (∀ history : Dose → Response, ∃ f : K → Prop,
     ∀ d, records d → (f (key d) ↔ Stop d (history d))) ↔
    ∀ a b, records a → records b → key a = key b → a = b := by
  constructor
  · intro recover a b ha hb eq
    apply Classical.byContradiction
    intro diff
    let history := fun d => if d = a then Response.mk true true true else ⟨none,none,none⟩
    obtain ⟨f,h⟩ := recover history
    have yes : Stop a (history a) := by
      rcases (valid a ha).2 with g | ⟨c,n⟩
      · simp [stop_projection a _ (.inl g),g,history]
      · simp [stop_projection a _ (.inr c),c,n,history,SH.stop]
    have no : ¬Stop b (history b) := by
      have scope := (valid b hb).2.imp_right And.left
      simp [stop_projection b _ scope,history,Ne.symm diff,SH.stop]
    exact no ((h b hb).mp (eq ▸ (h a ha).mpr yes))
  · intro inj history
    refine ⟨fun k => ∃ d, records d ∧ key d = k ∧ Stop d (history d),fun d hd => ?_⟩
    exact ⟨fun ⟨b,hb,e,h⟩ => inj b d hb hd e ▸ h,fun h => ⟨d,hd,rfl,h⟩⟩

/-- 同一病程、同一方本但给药事件不同，消去事件与序数的键已经不足。 -/
theorem two_doses :
    ∃ a b, InScope a ∧ InScope b ∧ a.event.episode = b.event.episode ∧
      a.name = b.name ∧ a.preparation = b.preparation ∧ a.administrator = b.administrator ∧
      a.ordinal ≠ b.ordinal ∧ a.event ≠ b.event ∧
      a.event.Before Event.occurrence b.event ∧ a.event.DayGap (fun _ => 0) b.event 0 := by
  refine ⟨⟨⟨⟨⟨0,0⟩,0⟩,0⟩,0,0,1,"生姜半夏汤"⟩,
    ⟨⟨⟨⟨0,0⟩,0⟩,1⟩,0,0,2,"生姜半夏汤"⟩,?_⟩
  simp [InScope,Event.DayGap,Event.Before]

/-- 目标是同一发作的次日候选决策时点。允许已经有决策记录但未实施。 -/
def AtDay (day : Event → Nat) (first : Dose) (review : Event)
    (down persists : Dose → Option Bool) (s j q : Prop) :=
  first.event.DayGap day review 1 ∧ Answer (down first) (persists first) s j q

theorem window (day : Event → Nat) (first : Dose) (review : Event)
    (down persists : Dose → Option Bool) (s j q : Prop)
    (h : AtDay day first review down persists s j q) :
    first.event.episode = review.episode ∧ first.event.Before day review ∧
    first.event ≠ review ∧ day review = day first.event + 1 := by
  have before := Event.gap_positive h.1 (by decide)
  exact ⟨h.1.1,before,(Event.before_scope before).2.2.1,h.1.2.symm⟩

/-- 两次同名同方给药，第一剂已下未除、另一剂未下。把后者覆入前者的
    反应位置，将改变对同一目标日是否有模型的结论。 -/
theorem swapped_response :
    ∃ day first later review down persists,
      first.name = "十枣汤" ∧ later.name = first.name ∧
      first.preparation = later.preparation ∧ first.event.episode = later.event.episode ∧
      first.event.Before day later.event ∧
      AtDay day first review down persists True False True ∧
      ¬AtDay day first review (fun _ => down later) persists True False True := by
  let first : Dose := ⟨⟨⟨⟨0,0⟩,0⟩,0⟩,0,0,1,"十枣汤"⟩
  let later := {first with event := {first.event with occurrence := 2},ordinal := 2}
  let review := {first.event with occurrence := 1}
  refine ⟨Event.occurrence,first,later,review,fun d => some (decide (d = first)),
    fun _ => some true,?_⟩
  simp [first,later,review,AtDay,Event.Before,Event.DayGap,(answer_iff _ _ _ _).1,
    completes_iff]

/-- 另本“下少”要求已下并且量少。量少蕴含已下；量少未记不作未下。
    narrow 为固定读法，不能按患者另取。 -/
def Variant (e p little : Option Bool) (narrow s j : Prop) :=
  ∃ x y z, Completes e x ∧ Completes p y ∧ Completes little z ∧
    (z = true → x = true) ∧
    (s ↔ X20.nextSong (x = true) (y = true ∧ (narrow → z = true))) ∧
    (j ↔ X20.nextJin (x = true))

/-- 三个可缺测坐标的全部联合答案。未下且明载量少的输入没有补全。 -/
theorem variant_iff (e p l : Option Bool) (narrow s j : Prop) :
    Variant e p l narrow s j ↔
      (Completes e false ∧ Completes l false ∧ ¬s ∧ j) ∨
      (Completes e true ∧ Completes p false ∧ ¬s ∧ ¬j) ∨
      (Completes e true ∧ Completes p true ∧ Completes l true ∧ s ∧ ¬j) ∨
      (Completes e true ∧ Completes p true ∧ Completes l false ∧ (s ↔ ¬narrow) ∧ ¬j) := by
  obtain ⟨w,hw⟩ := SH.extensible p
  obtain ⟨u,hu⟩ := SH.extensible l
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h,hs,hj⟩
    cases x <;> cases y <;> cases z <;>
      simp [X20.nextSong,X20.nextJin] at h hs hj <;> grind
  · rintro (⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d,f⟩|⟨a,b,c,d,f⟩)
    · exact ⟨false,w,false,a,hw,b,by simp [X20.nextSong,X20.nextJin,c,d]⟩
    · exact ⟨true,false,u,a,b,hu,by simp [X20.nextSong,X20.nextJin,c,d]⟩
    · exact ⟨true,true,true,a,b,c,by simp [X20.nextSong,X20.nextJin,d,f]⟩
    · exact ⟨true,true,false,a,b,c,by simp [X20.nextSong,X20.nextJin,d,f]⟩

theorem variant_projection (e p : Option Bool) (s j : Prop) :
    Variant e p none False s j ↔ Triggers e p s j := by
  rw [variant_iff,triggers_iff]
  simp only [completes_iff]
  grind

theorem variant_domain (x y z narrow exactS exactJ : Prop) :
    Joint (X20.nextSong x (y ∧ (narrow → z))) (X20.nextJin x) exactS exactJ True ↔
      (exactS → x) ∧ (exactJ → ¬(x ∧ y ∧ (narrow → z))) := by
  simp only [joint_iff,X20.nextSong,X20.nextJin]
  grind

/-- 临床反应未知时的并用结论依赖“下后”读法。
    即使已知病仍在，按“下少”读也允许已下但不属少，两支均不触发。 -/
theorem variant_separates :
    Variant (some true) (some true) none True True False ∧
    Variant (some true) (some true) none True False False ∧
    Variant none (some true) none True False False ∧
    ¬Variant none (some true) none False False False ∧
    (∀ n s j, ¬Variant (some false) none (some true) n s j) := by
  simp [variant_iff,completes_iff]

end MedicalHarness.Unified.Medication
