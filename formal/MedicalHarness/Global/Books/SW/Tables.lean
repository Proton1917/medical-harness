import MedicalHarness.Global.Semantics.Formula
import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Studies.SW03
import MedicalHarness.Studies.SW63
import MedicalHarness.Studies.SW71C
import MedicalHarness.Studies.SW73
import MedicalHarness.Studies.SW65
import MedicalHarness.Studies.SWMore19
import MedicalHarness.Studies.SW74D
import MedicalHarness.Studies.SWMore65
import MedicalHarness.Studies.YearReading
import MedicalHarness.Studies.ReadingConsequences

/-! 旧条件表和公共公式的对应。给定观测，不把所宜、所禁与已发生混在一起。 -/
namespace MedicalHarness.Global.Books.SW
open MedicalHarness.Studies MedicalHarness.Studies.SWCore

/-- 对同一对象解释多表。未裁定的词义不靠显示名对齐。
    参数取各角色已经定域的解释，输出只陈述“原表在此输入报告了什么”。 -/
def reports {α : Type} (meaning : Fact → α) (ts : List (List Rule)) (obs : List Fact) :
    Formula α :=
  .all ts fun t => .all (run t obs) fun f => .atom (meaning f)

theorem reports_iff {α : Type} (meaning : Fact → α) (ts : List (List Rule))
    (obs : List Fact) (m : α → Prop) :
    (reports meaning ts obs).Holds m ↔ ∀ t ∈ ts, Valid t obs (fun x => m (meaning x)) := by
  simp only [reports,Formula.Holds]
  constructor
  · exact fun h t ht r hr needs => h t ht _ (soundComplete.mpr ⟨r,hr,needs,rfl⟩)
  · intro h t ht f hf
    obtain ⟨r,hr,needs,rfl⟩ := soundComplete.mp hf
    exact h t ht r hr needs

theorem reports_projection {α : Type} (meaning : Fact → α)
    (ts : List (List Rule)) (obs : List Fact) :
    ExactProjection (fun m => ∀ t ∈ ts, Valid t obs (fun x => m (meaning x)))
      (fun v => (reports meaning ts obs).compile.eval v = true) reflectVal := by
  intro m
  exact (reports_iff meaning ts obs m).symm.trans
    (Formula.exact_projection (reports meaning ts obs) m)

theorem reports_forced {α : Type} (meaning : Fact → α)
    (ts : List (List Rule)) (obs : List Fact) (a : α) :
    Forced (fun v => (reports meaning ts obs).compile.eval v = true) (fun v => v a = true) ↔
    ∃ t ∈ ts, ∃ f ∈ run t obs, meaning f = a := by
  refine (projection_forced (Formula.exact_projection (reports meaning ts obs))
    (fun m => m a)).symm.trans ?_
  let least := fun b => ∃ t ∈ ts, ∃ f ∈ run t obs, meaning f = b
  have valid : (reports meaning ts obs).Holds least := by
    simp only [reports,Formula.Holds]
    exact fun t ht f hf => ⟨t,ht,f,hf,rfl⟩
  refine ⟨fun h => h.2 least valid, ?_⟩
  rintro ⟨t,ht,f,hf,rfl⟩
  refine ⟨⟨least,valid⟩,?_⟩
  simp only [reports,Formula.Holds]
  exact fun _ h => h t ht f hf

/-- 四方各承本句，核对版本三错位的两组。中风不能作西风的代名。 -/
theorem west_north :
    run SW03.rules [⟨.direction,"西风"⟩] =
      [⟨.time,"秋"⟩,⟨.site,"肺"⟩,⟨.relation,"俞在肩背"⟩] ∧
    run SW03.rules [⟨.direction,"北风"⟩] =
      [⟨.time,"冬"⟩,⟨.site,"肾"⟩,⟨.relation,"俞在腰股"⟩] ∧
    run SW03.rules [⟨.direction,"中风"⟩] = [] := by decide

/-- 原标作排除项的条件，若为本句并需项，调换极性改变可达分支。
    此处 p、q 分别代表保留条件和经回读确定的并需条件。 -/
theorem guard_change (p q : Prop) :
    ((p ∧ q) → ¬(p ∧ ¬q)) ∧ ((p ∧ ¬q) → ¬(p ∧ q)) :=
  ⟨fun a b => b.2 a.2,fun b a => b.2 a.2⟩

/-- 未知并需项时，原条件齐备本身不足以断言结论或反面。 -/
theorem guard_unknown (p : Prop) :
    (∃ q result : Prop, ((p ∧ q) → result) ∧ result) ∧
    (∃ q result : Prop, ((p ∧ q) → result) ∧ ¬result) :=
  ⟨⟨True,True,fun _ => trivial,trivial⟩,⟨False,False,fun h => h.2,id⟩⟩

/-- 已有专题表能检验左病取右、主气不足与客气胜、心失守例等并需条件。 -/
theorem corrected_guards :
    (∀ m, Valid SW63.rules [⟨.context,"足少阴络"⟩,⟨.context,"不已"⟩,⟨.side,"左"⟩] m →
      m ⟨.advice,"取右"⟩) ∧
    OpenAt SW63.rules [⟨.context,"足少阴络"⟩,⟨.context,"不已"⟩] ⟨.advice,"取右"⟩ ∧
    (∀ c : SW71C.Context, c.hostLow = true → c.guestWins = true → SW71C.avoid c = false) ∧
    (∀ m, Valid SW73.rules [⟨.context,"心已伤"⟩,⟨.context,"少阴司天"⟩,⟨.context,"天数不及"⟩,
      ⟨.event,"太阴作接间至"⟩,⟨.event,"惊而夺精"⟩,⟨.event,"汗出于心"⟩] m → m ⟨.title,"三虚"⟩) ∧
    OpenAt SW73.rules [⟨.context,"心已伤"⟩,⟨.context,"少阴司天"⟩,⟨.context,"天数不及"⟩,
      ⟨.event,"太阴作接间至"⟩,⟨.event,"惊而夺精"⟩] ⟨.title,"三虚"⟩ :=
  ⟨SW63.side.1,undecided (by decide),SW71C.special,SW73.heart.1,undecided (by decide)⟩

/-- 同一发作里选定两次观察。反序时必须改用另一条；同时或跨发作不构成先后。 -/
def orderedSigns (time : Event → Nat) (first last : Event) (a b : String) : List Fact :=
  if first.episode = last.episode ∧ time first < time last then
    [⟨.before,a⟩,⟨.after,b⟩] else []

theorem ordered_iff (time : Event → Nat) (x y : Event) (a b : String) :
    orderedSigns time x y a b = [⟨.before,a⟩,⟨.after,b⟩] ↔ Event.Before time x y := by
  simp [orderedSigns,Event.Before]

theorem order_matters (time : Event → Nat) (x y : Event) (h : Event.Before time x y) :
    ⟨.advice,"治标"⟩ ∈ run SW65.rules (orderedSigns time x y "热" "中满") ∧
    ⟨.advice,"治标"⟩ ∉ run SW65.rules (orderedSigns time y x "热" "中满") ∧
    ⟨.advice,"治本"⟩ ∈ run SW65.rules (orderedSigns time x y "寒" "病") ∧
    ⟨.advice,"治本"⟩ ∈ run SW65.rules (orderedSigns time x y "病" "寒") := by
  have rev : ¬(y.episode = x.episode ∧ time y < time x) := (Event.before_scope h).2.2.2
  simp only [orderedSigns,if_pos (show x.episode = y.episode ∧ time x < time y from h),if_neg rev]
  decide

/-- 同一病程、同一末候、规定连续日数。两端有证据不能替代中间每一天。 -/
def Persistent (day : Event → Nat) (a b : Event) (d : Nat) (ill : Episode → Nat → Prop) :=
  Event.DayGap day a b d ∧ Event.Persists day a b ill

theorem terminal_gap {day a b ill} (h : Persistent day a b 6 ill) :
    ¬Persistent day a b 2 ill ∧ ill a.episode (day a + 3) := by
  have gap := h.1.2
  refine ⟨fun k => ?_, h.2.2.2 _ (by omega) (by omega)⟩
  have other := k.1.2
  omega

/-- 对任意发作构造相隔六日的两点，比较未中断与第三日中断的两种补全。
    同有首末两天的记录不能决定是否持续不已。 -/
theorem continuity_open (episode : Episode) :
    ∃ a b : Event, ∃ day : Event → Nat, ∃ m n : Episode → Nat → Prop,
      a.episode = episode ∧ Event.DayGap day a b 6 ∧
      Persistent day a b 6 m ∧ n episode (day a) ∧ n episode (day b) ∧
      ¬Persistent day a b 6 n := by
  refine ⟨⟨episode,0⟩,⟨episode,1⟩,fun e => 6 * e.occurrence,
    fun ep t => ep = episode ∧ t ≤ 6,fun ep t => ep = episode ∧ t ≤ 6 ∧ t ≠ 3,
    rfl,⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,rfl,by simp,fun _ _ hi => ⟨rfl,hi⟩⟩,
    ⟨rfl,by simp⟩,⟨rfl,by simp⟩,?_⟩
  intro k
  exact (terminal_gap k).2.2.2 rfl

/-- 病机十九条中的痉、项强与暴强直并见时，两种归属并存。
    额外要求湿和风互斥才会冲突，不能把“皆属”读作唯一病因。 -/
def signs : List Fact := [⟨.sign,"痉"⟩,⟨.sign,"项强"⟩,⟨.sign,"暴强直"⟩]

theorem multiple_causes :
    (∃ m, Valid SW74D.rules signs m ∧ m ⟨.relation,"属湿"⟩ ∧ m ⟨.relation,"属风"⟩ ∧
      ¬m ⟨.relation,"属火"⟩) ∧
    (∀ m, Valid SW74D.rules signs m →
      (m ⟨.relation,"属湿"⟩ → ¬m ⟨.relation,"属风"⟩) → False) :=
  ⟨⟨_,coherent _ _,by decide⟩,fun m h excl =>
    excl (entails.mpr (by decide) m h) (entails.mpr (by decide) m h)⟩

/-- 限同一次评定，两条相反判断同解恰需前件不交。对禁与可另须假定
    同一次施治中许可与禁止互斥，结果参数此时指许可，不指实际施治。 -/
theorem opposite_iff {α : Type} (positive negative : α → Prop) :
    (∃ m : α → Prop, ∀ x, (positive x → m x) ∧ (negative x → ¬m x)) ↔
    ∀ x, ¬(positive x ∧ negative x) :=
  ⟨fun ⟨_,h⟩ x ⟨p,n⟩ => (h x).2 n ((h x).1 p),
   fun h => ⟨positive, fun x => ⟨id, fun n p => h x ⟨p,n⟩⟩⟩⟩

theorem pulse_sources :
    (∀ m, Valid SWMore19.pulsesRules [⟨.subject,"脾脉"⟩,⟨.context,"善"⟩] m →
      m ⟨.absence,"可见"⟩) ∧
    (∀ m, Valid SWMore19.pulsesRules [⟨.subject,"脾脉"⟩,⟨.context,"恶"⟩] m →
      m ⟨.effect,"可见"⟩) ∧
    (∀ m, Valid SWMore65.locationsRules [⟨.context,"病传"⟩,⟨.context,"以次相传"⟩] m →
      m ⟨.ban,"刺"⟩) :=
  ⟨entails.mpr (by decide),entails.mpr (by decide),SWMore65.locationsTest3.1⟩

/-- 不预设客主无胜时有无复。额外把有胜必复推广到客主时给出全部冲突条件。 -/
theorem victory_iff {α : Type} (guest wins : α → Prop) (universal : Prop) :
    (∃ later : α → Prop, ∀ x, SW74C.Reading ⟨guest x,wins x,later x⟩ ∧
      (universal → wins x → later x)) ↔ ¬∃ x, universal ∧ guest x ∧ wins x := by
  constructor
  · rintro ⟨_,h⟩ ⟨x,u,g,w⟩
    exact SW74C.collapsed (h x).1 g w ((h x).2 u)
  · intro h
    exact ⟨fun x => wins x ∧ ¬guest x,fun x =>
      ⟨⟨fun n => ⟨fun w => ⟨w,n⟩,And.left⟩,fun g _ l => l.2 g⟩,
       fun u w => ⟨w,fun g => h ⟨x,u,g,w⟩⟩⟩⟩

open ReadingConsequences

/-- 一套读法同时用于任意多个方次。每方可有自己的奇偶，读法不能逐方变更。 -/
theorem order_uniform {α : Type} (comment : Bool) (near sweat : α → Bool) :
    (∃ choice : α → Bool, ∀ k, jointly comment (near k) (sweat k) (choice k)) ↔
    ∀ k, near k ≠ banned comment (sweat k) :=
  ⟨fun ⟨_,h⟩ k => (solution_iff _ _ _).mp ⟨_,h k⟩, fun h => ⟨near,fun k => ⟨rfl,h k⟩⟩⟩

theorem order_not_per_case :
    (∀ k : Bool, ∃ c q, jointly c true k q) ∧
    ¬∃ c, ∃ q : Bool → Bool, ∀ k : Bool, jointly c true k (q k) := by
  constructor
  · intro k
    exact ⟨k,true,by cases k <;> simp [jointly,banned]⟩
  · rintro ⟨c,q,h⟩
    have bad := (order_uniform c (fun _ => true) id).mp ⟨q,h⟩ (!c)
    cases c <;> exact bad rfl

/-- 六政表和后表的同一年必须共享司天、在泉两名。后表的五行修饰另留。 -/
def seatName : String → Option String
  | "太阳水" => some "太阳"
  | "阳明金" => some "阳明"
  | "少阳相火" => some "少阳"
  | "太阴土" => some "太阴"
  | "少阴火" => some "少阴"
  | "厥阴木" => some "厥阴"
  | _ => none

def sameSeats (r : SW71B.Row) (g : SW71A.Government) :=
  seatName r.sky == some g.sky && seatName r.earth == some g.earth

def agree (rs : List SW71B.Row) :=
  rs.all fun r => r.pair.all fun y =>
    SW71A.governments.any fun g => g.years.contains y && sameSeats r g

set_option maxHeartbeats 3000000 in
theorem seats_checked :
    agree SW71B.rows = true ∧ agree YearReading.full = true ∧
    agree (YearReading.restored.map YearReading.switchedSky) = false := by decide

theorem seats_shared {y : String} (h : y ∈ YearReading.earlier) :
    ∃ r ∈ YearReading.full, y ∈ r.pair ∧
      ∃ g ∈ SW71A.governments, y ∈ g.years ∧ sameSeats r g = true := by
  obtain ⟨r,hr,hy⟩ := List.mem_flatMap.mp (YearReading.corresponds.mpr h)
  have check := List.all_eq_true.mp (List.all_eq_true.mp seats_checked.2.1 r hr) y hy
  refine ⟨r,hr,hy,?_⟩
  simpa using List.any_eq_true.mp check

end MedicalHarness.Global.Books.SW
