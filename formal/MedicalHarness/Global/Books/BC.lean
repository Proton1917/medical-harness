import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Studies.BCMore
import MedicalHarness.Studies.ReadingConsequences
import MedicalHarness.Studies.X20

/-! 《本草》序录、主条和方文的联合边界。毒性只取经文肯否，未记留作待补。
跨条同名试验另外启用，原名相同仅提供回查，不能转用任何药性。 -/
namespace MedicalHarness.Global.Books.BC
open MedicalHarness.Studies MedicalHarness.Studies.BCCore
open MedicalHarness.Studies.ReadingConsequences

/-- 同一配合关系的两项证据须同时满足。未知可以补全为真或假。 -/
def Accepts (e : Option Bool) (v : Bool) := e = none ∨ e = some v

theorem pairing_iff (a b : Option Bool) :
    (permits a b = true ↔ ∀ x y, Accepts a x → Accepts b y → BC000.allowed x y = true) ∧
    (refuses a b = true ↔ ∀ x y, Accepts a x → Accepts b y → BC000.allowed x y = false) := by
  cases a <;> cases b <;>
    simp [Accepts, permits, refuses, BC000.allowed, Bool.forall_bool] <;>
    grind

def combinations := stated.flatMap fun a => stated.map fun b => (permits a b, refuses a b)

theorem pairing_counts :
    combinations.length = 9 ∧ combinations.count (true,false) = 1 ∧
    combinations.count (false,true) = 5 ∧ combinations.count (false,false) = 3 := by decide

/-- 在同一个模型内同时检验根与全株、主治与功效。四种补全均保留全部本批记录。 -/
def benefit (n : Nat) (s : String) : Claim := ⟨n,.main,s,.effect,"","利","小便"⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem role_models (whole effect : Prop) :
    ∃ m, Fits BC346.allRows m ∧
      m ⟨53,.part,"其根",.effect,"","利","小便"⟩ ∧
      m ⟨61,.main,"石龍蒭",.indication,"","","小便不利"⟩ ∧
      m (benefit 56 "地膚子") ∧ (m (benefit 53 "旋花") ↔ whole) ∧
      (m (benefit 61 "石龍蒭") ↔ effect) := by
  let m := fun q => Records BC346.allRows q ∨ (q = benefit 53 "旋花" ∧ whole) ∨
    (q = benefit 61 "石龍蒭" ∧ effect)
  have fit : Fits BC346.allRows m := fun _ h => .inl h
  have miss53 : has BC346.allRows (benefit 53 "旋花") = false := by decide
  have miss61 : has BC346.allRows (benefit 61 "石龍蒭") = false := by decide
  have missing : ¬Records BC346.allRows (benefit 53 "旋花") :=
    fun h => Bool.false_ne_true (miss53.symm.trans ((has_iff _ _).mpr h))
  have silent : ¬Records BC346.allRows (benefit 61 "石龍蒭") :=
    fun h => Bool.false_ne_true (miss61.symm.trans ((has_iff _ _).mpr h))
  have diff : benefit 53 "旋花" ≠ benefit 61 "石龍蒭" := by decide
  refine ⟨m, fit, entails _ _ (by decide) m fit, entails _ _ (by decide) m fit,
    entails _ _ (by decide) m fit, ?_, ?_⟩
  · simp only [m, missing, diff, false_and, or_false, false_or, true_and]
  · simp only [m, silent, Ne.symm diff, false_and, false_or, true_and]

/-- 两方药列逐位对读。芫花的炮制文字留在方中。 -/
def trio := [BC261.rows[8], BC241.rows[16], BC261.rows[1]]

theorem column_bridge :
    trio.map Drug.number = [269,257,262] ∧
    X20.names X20.song.drugs = trio.map (·.main.name) ∧
    X20.names X20.jin.drugs = trio.map (·.main.name) ∧
    X20.song.drugs.head?.map (·.wording) = some "芫花（熬）" ∧
    X20.jin.drugs.head?.map (·.wording) = some "芫花（熬）" ∧
    trio.map (·.main.tox.wording) = ["有小毒","有毒","有小毒"] := by decide

theorem column_limit :
    X20.names X20.song.drugs = X20.names X20.jin.drugs ∧
    (∀ d ∈ trio, d.main.tox.assertion = some true ∧
      permits d.main.tox.assertion none = false ∧ refuses d.main.tox.assertion none = false) ∧
    ¬(∀ e p : Prop, X20.nextSong e p ↔ X20.nextJin e) := by
  refine ⟨X20.columns.2.2.1, ?_, fun h => X20.witnesses.1.2 ((h _ _).mp X20.witnesses.1.1)⟩
  simp only [trio, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> decide

/-- 从正文主称、别名跨号重现的十一种写法取成对索引。
索引全集由导出读回逐词重建。这里只试设主药毒性肯否同值。 -/
def links : List (String × Nat × Nat) := [
  ("林蘭",24,196), ("鬼督郵",28,60), ("豕首",50,131), ("地葵",56,122),
  ("徐長卿",60,279), ("水芝",83,87), ("冬葵子",85,176), ("知母",136,172),
  ("鬼目",203,271), ("立制石",220,323), ("草蒿",249,259)]

def record (n : Nat) := if n = 0 then none else BC346.allRows[n - 1]?
def evidence (n : Nat) := (record n).bind (·.main.tox.assertion)

/-- 声明一个补全作为存在见证。未记处的补值不能反写到底本。 -/
def completion (n : Nat) := (evidence n).getD false

def names (n : Nat) (s : String) := (record n).any fun d =>
  d.number == n && d.main.cells.any fun c =>
    (c.kind == .name || c.kind == .alias) && c.term == s && c.guardText.isEmpty

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem anchored :
    links.all (fun (s,i,j) => names i s && names j s && i != j) = true := by decide

def conflict (p : String × Nat × Nat) : Bool :=
  (evidence p.2.1).isSome && (evidence p.2.2).isSome &&
    completion p.2.1 != completion p.2.2

def rejected := (links.filter conflict).map Prod.fst

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem four :
    rejected = ["地葵","徐長卿","鬼目","立制石"] ∧
    links.all (fun p => conflict p || completion p.2.1 == completion p.2.2) = true := by decide

def Joint (enabled : String → Prop) (v : Nat → Bool) :=
  (∀ n, Accepts (evidence n) (v n)) ∧
  ∀ p ∈ links, enabled p.1 → v p.2.1 = v p.2.2

theorem completion_fits (n : Nat) : Accepts (evidence n) (completion n) := by
  unfold Accepts completion
  cases evidence n <;> simp

theorem forced {n : Nat} {v : Bool} (a : Accepts (evidence n) v)
    (h : (evidence n).isSome = true) : v = completion n := by
  unfold Accepts at a
  unfold completion
  rcases a with e | e
  · simp [e] at h
  · simp [e]

/-- 任意同值范围的必要充分条件。见证固定，不随选择或题目而换。 -/
theorem alias_iff (enabled : String → Prop) :
    (∃ v, Joint enabled v) ↔ ∀ s ∈ rejected, ¬enabled s := by
  constructor
  · rintro ⟨v,fit,agree⟩ s hs he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    obtain ⟨member,bad⟩ := List.mem_filter.mp hp
    simp only [conflict, Bool.and_eq_true, bne_iff_ne] at bad
    exact bad.2 ((forced (fit _) bad.1.1).symm.trans
      ((agree p member he).trans (forced (fit _) bad.1.2)))
  · intro pass
    refine ⟨completion, completion_fits, fun p hp he => ?_⟩
    have h := List.all_eq_true.mp four.2 p hp
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact h.resolve_left fun bad =>
      pass p.1 (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,bad⟩,rfl⟩) he

theorem minimal (s : String) (bad : s ∈ rejected) :
    (¬∃ v, Joint (· = s) v) ∧ (∃ v, Joint (fun _ => False) v) :=
  ⟨fun h => (alias_iff _).mp h s bad rfl, ⟨completion, completion_fits, fun _ _ h => h.elim⟩⟩

/-- 只取下品正文中确有久服条件的功效。保留炼制等并列条件。 -/
def prolonged (q : Claim) : Bool :=
  q.kind == .effect && q.scope == .main && ["久服","久服之","鍊之，久服","水飲之，久服"].contains q.guardText &&
    241 ≤ q.number && q.number ≤ 365

def longClaims := (BC346.lowerGrade.flatMap Drug.claims).filter prolonged

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem long_numbers : longClaims.map Claim.number =
    [293,293,293,311,311,313,313,313,314,314,316,318] := by decide

/-- “不可久服”按下品主药的通禁读。另试设由条件功效推许可，限定相同主体与条件。 -/
def LongTheory (promote : Claim → Prop) (permitted : Nat → String → Prop) :=
  (∀ n guard, 241 ≤ n → n ≤ 365 → ¬permitted n guard) ∧
  ∀ q ∈ longClaims, promote q → permitted q.number q.guardText

theorem long_iff (promote : Claim → Prop) :
    (∃ p, LongTheory promote p) ↔ ∀ q ∈ longClaims, ¬promote q := by
  constructor
  · rintro ⟨p,ban,transfer⟩ q hq hp
    have bounds := (List.mem_filter.mp hq).2
    simp only [prolonged, Bool.and_eq_true, decide_eq_true_eq] at bounds
    exact ban _ _ bounds.1.2 bounds.2 (transfer q hq hp)
  · exact fun h => ⟨fun _ _ => False, fun _ _ _ _ => id, h⟩

theorem combined (enabled : String → Prop) (promote : Claim → Prop) :
    (∃ v p m, Joint enabled v ∧ LongTheory promote p ∧ Fits BC346.allRows m) ↔
    (∀ s ∈ rejected, ¬enabled s) ∧ (∀ q ∈ longClaims, ¬promote q) := by
  constructor
  · rintro ⟨v,p,_,hv,hp,_⟩
    exact ⟨(alias_iff _).mp ⟨v,hv⟩, (long_iff _).mp ⟨p,hp⟩⟩
  · rintro ⟨h,k⟩
    obtain ⟨v,hv⟩ := (alias_iff _).mpr h
    obtain ⟨p,hp⟩ := (long_iff _).mpr k
    exact ⟨v,p,_,hv,hp,BCCore.compatible _⟩

/-- 同条的部位、状态与附载对象单列毒性。以下十条各有一条肯否可核。 -/
def secondary := [89,116,209,213,214,215,226,230,237,321]

def marks (n : Nat) := ((record n).toList.flatMap Drug.other).filterMap (·.tox.assertion)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem secondary_marks :
    secondary.all (fun n => marks n == [false] &&
      evidence n == some (n == 215 || n == 230)) = true := by decide

def SameEntry (copy : Nat → Prop) (v : Nat → Bool) :=
  ∀ n ∈ secondary, copy n → ∀ b ∈ marks n, v n = b

theorem same_entry_iff (v : Nat → Bool) (fit : ∀ n, Accepts (evidence n) (v n))
    (copy : Nat → Prop) :
    SameEntry copy v ↔ ¬copy 215 ∧ ¬copy 230 := by
  have key : ∀ n ∈ secondary, marks n = [false] ∧ v n = (n == 215 || n == 230) := by
    intro n hn
    have h := List.all_eq_true.mp secondary_marks n hn
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ok := fit n
    rw [h.2] at ok
    exact ⟨h.1, by symm; simpa [Accepts] using ok⟩
  constructor
  · intro h
    have blocked (n : Nat) (hn : n ∈ secondary) (bad : n = 215 ∨ n = 230) : ¬copy n := by
      intro hc
      have eq := h n hn hc false (by rw [(key n hn).1]; simp)
      rw [(key n hn).2] at eq
      rcases bad with rfl | rfl <;> contradiction
    exact ⟨blocked 215 (by decide) (.inl rfl), blocked 230 (by decide) (.inr rfl)⟩
  · rintro ⟨a,b⟩ n hn hc t ht
    rw [(key n hn).1] at ht
    obtain rfl := List.mem_singleton.mp ht
    have x : n ≠ 215 := fun e => a (e ▸ hc)
    have y : n ≠ 230 := fun e => b (e ▸ hc)
    simp [(key n hn).2,x,y]

/-- 每个药名的肯否解释同时满足跨条和条内约束。 -/
theorem joint_iff (enabled : String → Prop) (copy : Nat → Prop) (promote : Claim → Prop) :
    (∃ v p m, Joint enabled v ∧ SameEntry copy v ∧ LongTheory promote p ∧ Fits BC346.allRows m) ↔
    (∀ s ∈ rejected, ¬enabled s) ∧ (¬copy 215 ∧ ¬copy 230) ∧
      (∀ q ∈ longClaims, ¬promote q) := by
  constructor
  · rintro ⟨v,p,m,hv,hc,hp,hm⟩
    obtain ⟨a,b⟩ := (combined _ _).mp ⟨v,p,m,hv,hp,hm⟩
    exact ⟨a,(same_entry_iff v hv.1 copy).mp hc,b⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨v,p,m,hv,hp,hm⟩ := (combined enabled promote).mpr ⟨a,c⟩
    exact ⟨v,p,m,hv,(same_entry_iff v hv.1 copy).mpr b,hp,hm⟩

theorem accepts_iff (e : Option Bool) (b : Bool) : Accepts e b ↔ Completes e b := by
  cases e <;> simp [Accepts, Completes]

/-- 未决案只在指定两处切换。第 215 条初表所列寒气主治随句读一起重判。 -/
def habitat : Claim := ⟨115,.context,"丹雄雞",.habitat,"","","平澤"⟩
def unresolved : Claim := ⟨215,.main,"麻蕡",.uncertain,"","","下血"⟩
def cold : Claim := ⟨215,.main,"麻蕡",.indication,"","","寒氣"⟩

theorem cited :
    has BC111.rows habitat = true ∧ has BC201.rows unresolved = true ∧
    has BC201.rows cold = true := by decide

def site (lastOnly : Bool) : Claim :=
  if lastOnly then {habitat with scope := .added, subject := "雞白蠹"}
  else {habitat with scope := .collective}

def variant (action extend : Bool) : Claim × Claim :=
  (if action then {unresolved with kind := .effect, verb := "下", term := "血"}
   else {unresolved with kind := .indication},
   if extend then {cold with kind := .effect, verb := "下"} else cold)

/-- 第二处只有“下”作动作时才可兼领寒气，同一变量决定两项。 -/
def choices := [false,true].flatMap fun lastOnly =>
  [(false,false),(true,false),(true,true)].map fun p => (site lastOnly,variant p.1 p.2)

theorem six_readings :
    choices.length = 6 ∧ choices.Nodup ∧
    choices.all (fun (_,x,y) => x.scope == .main && y.scope == .main &&
      x.subject == "麻蕡" && y.subject == "麻蕡") = true := by decide

theorem choice_iff (a b c : Bool) :
    (site a,variant b c) ∈ choices ↔ (c = true → b = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 序录中品的两类由正文中两条主药同时作证，不借麻子替麻蕡取值。 -/
def Middle (v : Nat → Bool) := ∀ b : Bool, ∃ n, 121 ≤ n ∧ n ≤ 240 ∧ v n = b

set_option maxRecDepth 6000 in
theorem middle_witnesses {v : Nat → Bool} (fit : ∀ n, Accepts (evidence n) (v n)) :
    v 121 = false ∧ v 215 = true ∧ Middle v := by
  have a : evidence 121 = some false := by decide
  have b : evidence 215 = some true := by decide
  have x : v 121 = false := by simpa [Accepts,a] using (fit 121)
  have y : v 215 = true := by simpa [Accepts,b] using (fit 215)
  refine ⟨x,y,?_⟩
  rintro (_|_)
  · exact ⟨121,by decide,by decide,x⟩
  · exact ⟨215,by decide,by decide,y⟩

def methods := ["宜丸者","宜散者","宜水煮者","宜酒漬者","宜膏煎者"]

theorem preparation_source :
    ((BC000.rules.filter (fun r => r.1 == 12)).map (·.2.2.2)) =
      methods ++ ["一物兼宜者","不可入湯酒者"] := by decide

/-- 限序录所列五法。禁入汤酒保留合语，不把作酒视为酒渍，不把煮饮视为宜水煮。
匿名药物举例只证存在量词可满足。 -/
def Preparation {α : Type} (suitable : α → String → Prop) (ban : α → Prop) :=
  (∀ m ∈ methods, ∃ d, suitable d m) ∧
  (∃ d, ∃ m ∈ methods, ∃ n ∈ methods, m ≠ n ∧ suitable d m ∧ suitable d n) ∧
  ∃ d, ban d

def assignment {α : Type} (x y : α) (d : α) (m : String) :=
  m ∈ methods ∧ d = if m ∈ ["宜丸者","宜散者"] then x else y

theorem preparation_model {α : Type} (x y z : α) :
    Preparation (assignment x y) (· = z) :=
  ⟨fun m h => ⟨_,h,rfl⟩,
   ⟨x,"宜丸者",by decide,"宜散者",by decide,by decide,⟨by decide,rfl⟩,⟨by decide,rfl⟩⟩,
   ⟨z,rfl⟩⟩

/-- 给定任意三个不同的药物，三者可以轮换作证。不能由存在断语指定丸法或禁例。 -/
theorem preparation_open {α : Type} {x y z : α} (xy : x ≠ y) (xz : x ≠ z) :
    (∃ s b, Preparation s b ∧ s x "宜丸者" ∧ ¬b x) ∧
    (∃ s b, Preparation s b ∧ ¬s x "宜丸者" ∧ b x) :=
  ⟨⟨_,_,preparation_model x y z,⟨by decide,rfl⟩,xz⟩,
   ⟨_,_,preparation_model y z x,fun h => xy h.2,rfl⟩⟩

/-- 兼宜与逐药至多一法相斥。 -/
theorem multiple_required {α : Type} {s : α → String → Prop} {b : α → Prop}
    (h : Preparation s b) : ¬∀ d m n, s d m → s d n → m = n := by
  obtain ⟨d,m,_,n,_,diff,x,y⟩ := h.2.1
  exact fun single => diff (single d m n x y)

/-- 竹叶根与实同载益气。只变药用部位或作汤一项，即不能沿用另一项证据。
菖蒲久服、葡萄久食与天雄未另标条件的轻身同样分列。 -/
def bamboo (part guardText : String) : Claim := ⟨182,.part,part,.effect,guardText,"益","氣"⟩
def light (n : Nat) (s guardText : String) : Claim := ⟨n,.main,s,.effect,guardText,"","輕身"⟩

def guardedPairs := [
  (bamboo "根" "作湯", bamboo "根" ""),
  (bamboo "實" "", bamboo "實" "作湯"),
  (light 1 "菖蒲" "久服", light 1 "菖蒲" ""),
  (light 81 "葡萄" "久食", light 81 "葡萄" "久服"),
  (light 243 "天雄" "", light 243 "天雄" "久服")]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem guarded_contrast :
    guardedPairs.all (fun (q,r) => has BC346.allRows q && !has BC346.allRows r) = true := by decide

theorem guard_not_transferable {q r : Claim} (member : (q,r) ∈ guardedPairs) :
    (∀ m, Fits BC346.allRows m → m q) ∧
    (∃ m, Fits BC346.allRows m ∧ m q ∧ ¬m r) ∧
    (∃ m, Fits BC346.allRows m ∧ m q ∧ m r) := by
  have both := List.all_eq_true.mp guarded_contrast _ member
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
  have yes := entails _ _ both.1
  obtain ⟨n,hn,neg⟩ := (blocked _ _ both.2).2
  let p := fun c => Records BC346.allRows c ∨ c = r
  have hp : Fits BC346.allRows p := fun _ h => .inl h
  exact ⟨yes,⟨n,hn,yes n hn,neg⟩,⟨p,hp,yes p hp,.inr rfl⟩⟩

/-- 三品共用同一份主药解释。上品按序录概称全称读，下品多毒按过半读。
未记者仅在补全内取值，不能据此添一条药文。 -/
def Grades (v : Nat → Bool) :=
  (∀ n ∈ List.range' 1 120, v n = false) ∧ Middle v ∧
  2 * ((List.range' 241 125).countP v) > 125

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5500000 in
theorem grades_realized : Grades completion := by
  refine ⟨?_,(middle_witnesses completion_fits).2.2,?_⟩
  · decide
  · decide

/-- 固定见证同时满足三品、条内与跨条取值、久服通禁及匿名制法。此定理
仅涉及列明约束，未要求任何一个方中药物都满足某种制法。 -/
theorem grade_joint_iff (enabled : String → Prop) (copy : Nat → Prop) (promote : Claim → Prop) :
    (∃ v p m, ∃ s : Fin 3 → String → Prop, ∃ b, Grades v ∧ Preparation s b ∧
      Joint enabled v ∧ SameEntry copy v ∧ LongTheory promote p ∧ Fits BC346.allRows m) ↔
    (∀ w ∈ rejected, ¬enabled w) ∧ (¬copy 215 ∧ ¬copy 230) ∧
      (∀ q ∈ longClaims, ¬promote q) := by
  constructor
  · rintro ⟨v,p,m,_,_,_,_,h⟩
    exact (joint_iff _ _ _).mp ⟨v,p,m,h⟩
  · rintro ⟨pass,b,c⟩
    have hv : Joint enabled completion := by
      refine ⟨completion_fits, fun pair hp he => ?_⟩
      have h := List.all_eq_true.mp four.2 pair hp
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact h.resolve_left fun bad =>
        pass pair.1 (List.mem_map.mpr ⟨pair,List.mem_filter.mpr ⟨hp,bad⟩,rfl⟩) he
    obtain ⟨p,hp⟩ := (long_iff _).mpr c
    exact ⟨_,p,_,_,_,grades_realized,preparation_model 0 1 2,hv,
      (same_entry_iff _ completion_fits _).mpr b,hp,BCCore.compatible _⟩

end MedicalHarness.Global.Books.BC
