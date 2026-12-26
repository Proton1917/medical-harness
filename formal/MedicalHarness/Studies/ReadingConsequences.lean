import MedicalHarness.Studies.SW74C
import MedicalHarness.Studies.JG12A
import MedicalHarness.Studies.JG12B
import MedicalHarness.Studies.BC000

/-! 经文和注文改变的是哪一项前提。对照的布尔值只取已指定的两类，
未知以另一层 Option 表示。 -/
namespace MedicalHarness.Studies.ReadingConsequences
open MedicalHarness.Research MedicalHarness.Export

/-- 限一个位置与一种作用，真分别表示近、汗、奇。位置决定所宜，
作用决定所禁。假定在同一方次两者都必须服从。 -/
def banned (comment sweat : Bool) := if comment then !sweat else sweat
def jointly (comment near sweat odd : Bool) :=
  odd = near ∧ odd ≠ banned comment sweat

theorem solution_iff (c n s : Bool) :
    (∃ q, jointly c n s q) ↔ n ≠ banned c s := by
  constructor
  · rintro ⟨_,rfl,h⟩
    exact h
  · exact fun h => ⟨n,rfl,h⟩

theorem unique {c n s x y : Bool} (a : jointly c n s x) (b : jointly c n s y) : x = y :=
  a.1.trans b.1.symm

theorem fork (n s : Bool) :
    ((∃ q, jointly false n s q) ↔ n ≠ s) ∧
    ((∃ q, jointly true n s q) ↔ n = s) := by
  simp only [solution_iff,banned]
  cases n <;> cases s <;> decide

theorem each_alone (c n s : Bool) :
    (∃ q, q = n) ∧ (∃ q, q ≠ banned c s) :=
  ⟨⟨n,rfl⟩,⟨!(banned c s),by cases banned c s <;> decide⟩⟩

def options := [false,true]

def grid := Json.array (options.flatMap fun c => options.flatMap fun n => options.map fun s =>
  Json.obj [("据王注",.flag c),("近",.flag n),("汗",.flag s),("禁奇",.flag (banned c s)),
    ("可选奇偶",.strings ((options.filter fun q => q == n && q != banned c s).map
      fun q => if q then "奇" else "偶"))])

/-- 不尔是否成立也须证据。两个条件各有未记、明是、明非三种输入。 -/
def permits (a b : Option Bool) := a == some true && b == some true
def refuses (a b : Option Bool) := a == some false || b == some false

theorem explicit_iff (a b : Option Bool) :
    (permits a b = true ↔ a = some true ∧ b = some true) ∧
    (refuses a b = true ↔ a = some false ∨ b = some false) := by
  simp [permits,refuses]

theorem exclusion (a b : Option Bool) :
    permits a b = true → refuses a b = false := by
  intro h
  obtain ⟨rfl,rfl⟩ := (explicit_iff a b).1.mp h
  rfl

theorem projection (a b : Bool) :
    permits a b = BC000.allowed a b ∧ refuses a b = !BC000.allowed a b := by
  cases a <;> cases b <;> decide

theorem unknown :
    permits (some true) none = false ∧ refuses (some true) none = false ∧
    refuses none (some false) = true ∧ refuses none none = false := by decide

def stated : List (Option Bool) := [none,some false,some true]

def permissionTable := Json.array (stated.flatMap fun a => stated.map fun b =>
  Json.obj [("有毒",.optional .flag a),("宜制",.optional .flag b),
    ("可",.flag (permits a b)),("禁",.flag (refuses a b))])

/-- 取明确的一支，不能把原文与一作都当成独立充分条件。 -/
def cough (variant : Bool) (g : JGCore.Context) :=
  JGReason.outcomes JG12A.branches ((if variant then "依异文" else "依正文") :: g)

theorem cough_cases :
    cough true ["留饮","咳嗽"] = ["胁下痛引缺盆","转甚"] ∧
    cough false ["留饮","咳嗽"] = ["胁下痛引缺盆","辄已"] ∧
    cough true ["留饮"] = ["胁下痛引缺盆"] ∧ cough true ["咳嗽"] = [] := by decide

def follows (r : JGCore.Branch) := r.source.line == 2298
def swelling := JG12B.branches.filter follows
def reaction (g : JGCore.Context) := JGReason.outcomes swelling g

theorem exception_cases :
    reaction ["水去","呕止","形肿"] = ["加杏仁"] ∧
    reaction ["本证","遂痹"] = ["不内麻黄"] ∧
    reaction ["本证","遂痹","逆而内之"] = ["不内麻黄","厥"] ∧
    reaction ["本证","逆而内之"] = [] := by decide

theorem withhold_not_violation :
    ∃ m n, MedicalHarness.Evidence.Valid (JGReason.rules swelling) ["本证","遂痹"] m ∧
      MedicalHarness.Evidence.Valid (JGReason.rules swelling) ["本证","遂痹"] n ∧
      m "厥" ∧ ¬n "厥" ∧ ∀ x, x ≠ "厥" → (m x ↔ n x) :=
  JGReason.openIfMissing _ _ _ (by decide)

def reactions := Json.array ([["水去","呕止","形肿"],["本证","遂痹"],
   ["本证","遂痹","逆而内之"],["本证","逆而内之"]].map fun xs =>
     Json.obj [("输入",.strings xs),("可得",.strings (reaction xs))])

def findings : List Finding := [
  ⟨"SW74C.order","近奇远偶与汗下禁句同用于一方时，哪几种组合相容？",
   [⟨"SW74C",1925,"近者奇之，遠者偶之，汗者不以奇，下者不以偶"⟩,
    ⟨"SW74C",1926,"近而奇偶制小其服也，遠而奇偶制大其服也"⟩],
   ["假定每次确知近远之一和汗下之一，限同一方、同一时点、同一奇偶含义，两条规范都必须满足。",
    "据经文汗禁奇、下禁偶。另据王注、吴注和《类经》互换所禁的奇偶。不把服量大小等同于奇偶。"],
   "原读下近与汗、远与下各有冲突。王注下改为近与下、远与汗冲突。每条规范单独都有模型，放弃同一方次合用的前提就不能据此判全篇矛盾。",
   .proved,[``SW74C.parity,``solution_iff,``unique,``fork,``each_alone],grid⟩,
  ⟨"BC000.otherwise","不尔的禁令和有毒宜制的许可之间，未记一个条件会怎样？",
   [⟨"BC000",10,"若有毒宜製，可用相畏、相殺者，不爾，勿合用也。"⟩],
   ["以上文两项合取解释许可。不尔要有至少一项明确否定，每个条件允许未记。只就相畏、相杀两项解释。"],
   "九组输入中，一组许可，五组有禁令依据，三组两者都推不出。两项已知时与原许可表相合。许可仍不等于已经合用。",
   .proved,[``BC000.guarded_permission,``BC000.no_event,``explicit_iff,``exclusion,``projection,``unknown],
   permissionTable⟩,
  ⟨"JG12A.coughReading","留饮条采用转甚后，是否可省去咳嗽条件？",
   [JG12A.q2184],["取《脉经》《千金》及《医宗金鉴》支持的一作转甚，底本辄已单独复算。只比较本问中的留饮、咳嗽两个输入。"],
   "两种读法都有胁下痛引缺盆。只有留饮而没有咳嗽时，都不据这条增加痛势变化。不能把两个版本合成先后转归。",
   .refuted,[``JG12A.compatible,``JG12A.comparisons,``cough_cases,``JGCore.exact_support],
   .obj [("校读",.strings (cough true ["留饮","咳嗽"])),("原读",.strings (cough false ["留饮","咳嗽"])),
         ("缺咳嗽",.strings (cough true ["留饮"]))]⟩,
  ⟨"JG12B.exception","形肿条已有遂痹和不内麻黄，能据此断言必厥吗？",
   [JG12B.q2298],["复用第 12.39 条的三支。本证指前文水去、呕止而形肿的例子。区分一般应内、遂痹而不内、逆而内之。"],
   "不内之与逆而内之分属不同输入。只给本证和遂痹时，厥与不厥各有相容模型。再给逆而内之，才有本句必厥的推导。",
   .insufficient,[``JG12B.verified,``exception_cases,``JGReason.exact,``withhold_not_violation],reactions⟩]

end MedicalHarness.Studies.ReadingConsequences
