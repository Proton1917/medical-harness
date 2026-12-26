import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Global.Semantics.Theory
import MedicalHarness.Studies.NJ04
import MedicalHarness.Studies.NJ16
import MedicalHarness.Studies.NJ08

/-! 四难至六难、十三难、十七难、十八难与《灵枢》的取脉语境。
观测按一次诊察、脉位、取法和本次记录绑定。时一是诊察中的一次另见，
不是新增第七种脉，也不要求与主述同一瞬间。 -/
namespace MedicalHarness.Global.Books.LS.Pulse
open MedicalHarness.Studies

structure Exam where
  episode : Episode
  visit : Nat
  site : String
  deriving DecidableEq

structure Sample where
  exam : Exam
  method : String
  occasion : Nat
  deriving DecidableEq

abbrev Reading := Sample → String → Prop

def together (r : Reading) (x : Sample) (xs : List String) :=
  ∀ q ∈ xs, r x q

theorem conjunction (r : Reading) (x : Sample) (a b : List String) :
    together r x (a ++ b) ↔ together r x a ∧ together r x b := by
  simp [together,or_imp,forall_and]

/-- 给任意两个不同观测点，不能把一处浮与另一处紧合成同处浮紧。 -/
theorem no_splicing {x y : Sample} (ne : x ≠ y) :
    ∃ r : Reading, r x "浮" ∧ r y "紧" ∧ ¬∃ z, together r z ["浮","紧"] := by
  refine ⟨fun z q => z=x ∧ q="浮" ∨ z=y ∧ q="紧",.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨z,h⟩
  have a := h "浮" (by decide)
  have b := h "紧" (by decide)
  simp at a b
  exact ne (a.symm.trans b)

theorem separate_methods (e : Exam) (t : Nat) :
    (⟨e,"浮取",t⟩ : Sample) ≠ ⟨e,"沉取",t⟩ := by simp

theorem separate_sites (episode : Episode) (n : Nat) (method : String) :
    (⟨⟨episode,n,"脉口"⟩,method,0⟩ : Sample) ≠
      ⟨⟨episode,n,"人迎"⟩,method,0⟩ := by simp

/-- 六难的辨别需要同一诊察的两种取法，不要求两个结果在同一取法下成立。
对照一例分别见损小和实大，并无任何一次同时见小、大。 -/
def paired (r : Reading) (e : Exam) :=
  ∃ t u, together r ⟨e,"浮取",t⟩ ["损","小"] ∧ together r ⟨e,"沉取",u⟩ ["实","大"]

theorem paired_model (e : Exam) :
    ∃ r, paired r e ∧ ¬∃ x, together r x ["小","大"] := by
  let r : Reading := fun x q => x.exam=e ∧
    ((x.method="浮取" ∧ q ∈ (["损","小"] : List String)) ∨
     (x.method="沉取" ∧ q ∈ (["实","大"] : List String)))
  refine ⟨r,⟨0,1,fun _ h => ⟨rfl,.inl ⟨rfl,h⟩⟩,fun _ h => ⟨rfl,.inr ⟨rfl,h⟩⟩⟩,?_⟩
  rintro ⟨x,h⟩
  have a := h "小" (by decide)
  have b := h "大" (by decide)
  simp [r] at a b
  exact (by decide : "浮取" ≠ "沉取") (a.2.symm.trans b.2)

/-- 四难每例按原有完整组合检验；六组不是脉象的穷尽清单。 -/
def patterns := (NJ04.qualities.drop 7).map fun row => (row.1.dropLast,row.2)

set_option maxHeartbeats 1000000 in
theorem listed :
    patterns.length = 6 ∧ (patterns.all fun row => NJ04.mixture row.1 == row.2) = true ∧
    NJ04.mixture ["浮","滑","长","沉"] = [] ∧
    NJ04.mixture ["沉","涩","短","浮"] = [] ∧ NJ04.mixture ["浮","数","紧"] = [] := by
  decide

/-- 「时一沉」可满足而无同一次浮沉。「时一浮」同理。
时标 0、1 只是两个见证，不是原文所定时刻。 -/
theorem occasional {main other : String} (diff : main ≠ other) :
    ∃ r : Nat → String → Prop,
      r 0 main ∧ r 1 other ∧ ¬∃ t, r t main ∧ r t other := by
  refine ⟨fun t q => (t=0 ∧ q=main) ∨ (t=1 ∧ q=other),
    .inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨t,a,b⟩
  simp [diff,Ne.symm diff] at a b
  omega

/-- 把《难经经释》的「滑澀短長不得並見」按两对解释，仅作附加试读。
只检验一个脉象报告内的两对限制，不假设特征之间相互独立。 -/
def commentary (r : String → Prop) :=
  ¬(r "滑" ∧ r "涩") ∧ ¬(r "短" ∧ r "长")

def neck (r : String → Prop) := commentary r ∧ r "大" ∧ r "紧" ∧ r "浮"

def specimen (extra : Bool) (q : String) :=
  q ∈ (["大","紧","浮"] : List String) ∨ (extra = true ∧ q = "数")

theorem fits (extra : Bool) : neck (specimen extra) := by
  cases extra <;> simp [neck,commentary,specimen]

theorem triple_open :
    Underdetermined neck (fun r => r "浮" ∧ r "数" ∧ r "紧") := by
  exact ⟨⟨_,fits true,.inl (by decide),.inr ⟨rfl,rfl⟩,.inl (by decide)⟩,
    ⟨_,fits false,fun h => (by simp [specimen] : ¬specimen false "数") h.2.1⟩⟩

/-- 若要求人迎本例可达，强加同位浮紧排斥便与本例相冲。
数既非该例明文必需，也未由这两项排除。 -/
theorem forbidden_pair (r : String → Prop) (h : neck r) :
    ¬(r "浮" → ¬r "紧") := fun ban => ban h.2.2.2 h.2.2.1

theorem no_synonym :
    ∃ r : String → Prop, commentary r ∧ r "紧" ∧ ¬r "急" ∧ ¬r "数" :=
  ⟨specimen false,(fits false).1,(fits false).2.2.1,by simp [specimen],by simp [specimen]⟩

/-- 十三难色青的两条相胜假例取析取，不能要求两侧的症候在同次并见。 -/
def alternatives (r : String → Prop) :=
  (r "浮" ∧ r "涩" ∧ r "短") ∨ (r "大" ∧ r "缓")

theorem distinct_examples :
    (∃ r, alternatives r ∧ ¬r "缓") ∧ (∃ r, alternatives r ∧ ¬r "浮") := by
  refine ⟨⟨fun q => q ∈ (["浮","涩","短"] : List String),?_⟩,
          ⟨fun q => q ∈ (["大","缓"] : List String),?_⟩⟩ <;> simp [alternatives]

/-- 十七难当见的紧实数不是实见。反脉支与所列兼症仍须同时具备。 -/
theorem expected_only :
    NJCore.applyTable NJ16.opposite ["开目而渴","心下牢"] = ["当紧实数"] ∧
    NJCore.applyTable NJ16.opposite ["沉涩微"] = [] ∧
    NJCore.applyTable NJ16.opposite ["开目而渴","心下牢","沉涩微"] = ["当紧实数","死候"] := by
  decide

/-- 十难举心脉的十个分支。急与缓各有微、甚，不能把数或紧代入急。 -/
theorem changes :
    NJ08.changes.length = 10 ∧
    NJCore.applyTable NJ08.changes ["急","甚"] = ["肝","干心"] ∧
    NJCore.applyTable NJ08.changes ["缓","甚"] = ["脾","干心"] ∧
    NJCore.applyTable NJ08.changes ["缓","微"] = ["胃","干小肠"] ∧
    NJCore.applyTable NJ08.changes ["紧","甚"] = [] ∧
    NJCore.applyTable NJ08.changes ["数","甚"] = [] ∧
    NJCore.applyTable NJ08.speed ["迟"] = ["脏","寒"] ∧
    NJCore.applyTable NJ08.speed ["缓"] = [] := by decide

/-- 固定本地《五色》脉口浮滑的输入。传本并非两个命令同时生效；
只有试取两处结论、承认同一输入和同一病势时段，并要求进损排斥才冲突。 -/
structure Trends where
  corresponding : Prop
  otherStage : Nat
  rising : Nat → Prop
  falling : Nat → Prop

def compatible (localText parallelText link align exclude : Prop) (m : Trends) :=
  (localText → m.rising 0) ∧
  (parallelText → m.corresponding → m.falling m.otherStage) ∧
  (link → m.corresponding) ∧ (align → m.otherStage = 0) ∧
  (exclude → ∀ stage, m.rising stage → ¬m.falling stage)

theorem editions_iff (a b c d e : Prop) :
    Possible (compatible a b c d e) ↔ ¬(a ∧ b ∧ c ∧ d ∧ e) := by
  classical
  constructor
  · rintro ⟨m,h,j,k,l,n⟩ ⟨ha,hb,hc,hd,he⟩
    have fall := j hb (k hc)
    rw [l hd] at fall
    exact n he 0 (h ha) fall
  · intro ok
    let last := if d then 0 else 1
    refine ⟨⟨c,last,fun t => a ∧ t=0,fun t => b ∧ c ∧ t=last⟩,
      fun h => ⟨h,rfl⟩,fun h k => ⟨h,k,rfl⟩,id,fun h => if_pos h,?_⟩
    rintro he _ ⟨ha,rfl⟩ ⟨hb,hc,eq⟩
    by_cases hd : d
    · exact ok ⟨ha,hb,hc,hd,he⟩
    · simp [last,hd] at eq

theorem each_reading :
    Possible (compatible True False True True True) ∧
    Possible (compatible False True True True True) ∧
    ¬Possible (compatible True True True True True) := by
  simp [editions_iff]

end MedicalHarness.Global.Books.LS.Pulse
