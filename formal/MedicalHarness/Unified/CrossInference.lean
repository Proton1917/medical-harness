import MedicalHarness.Global.Coverage
import MedicalHarness.Global.Interpretation.Classification

/-! 由来源律、对应和本家律组成的一条跨书路径。先证任意背景中的收窄条件，
再对无额外律的小片段求出所有允许回答。全表哪些路径满足条件另由数据验证。 -/
namespace MedicalHarness.Unified.CrossInference
open MedicalHarness.Global MedicalHarness.Global.Joint

variable {A M N : Type}

/-- 两个答案的集合。空背景不算证据。 -/
def Answers (t : Theory M) (q : M → Prop) (b : Bool) :=
  ∃ m, t m ∧ (q m ↔ b = true)

/-- 本家允许两值，联合只允许肯定。否定问题可直接以其否定作目标。 -/
def Gain (t : Theory M) (u : Theory N) (q : M → Prop) (p : N → Prop) :=
  (∀ b, Answers t q b) ∧ (∀ b, Answers u p b ↔ b = true)

theorem gain_iff (t : Theory M) (u : Theory N) (q : M → Prop) (p : N → Prop) :
    Gain t u q p ↔ Underdetermined t q ∧ Forced u p := by
  constructor
  · rintro ⟨localBoth,combined⟩
    obtain ⟨a,ha,pa⟩ := localBoth true
    obtain ⟨b,hb,pb⟩ := localBoth false
    obtain ⟨c,hc,_⟩ := (combined true).mpr rfl
    refine ⟨⟨⟨a,ha,pa.mpr rfl⟩,⟨b,hb,fun h => Bool.noConfusion (pb.mp h)⟩⟩,⟨c,hc⟩,?_⟩
    intro m hm
    exact Classical.byContradiction fun n => Bool.noConfusion
      ((combined false).mp ⟨m,hm,⟨fun h => (n h).elim,fun e => Bool.noConfusion e⟩⟩)
  · rintro ⟨⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩,⟨z,hz⟩,all⟩
    constructor
    · intro bit
      cases bit
      · exact ⟨y,hy,⟨fun e => (b e).elim,fun e => Bool.noConfusion e⟩⟩
      · exact ⟨x,hx,⟨fun _ => rfl,fun _ => a⟩⟩
    · exact fun _ => ⟨fun ⟨_,h,e⟩ => e.mp (all _ h),fun eq => ⟨z,hz,⟨fun _ => eq,fun _ => all _ hz⟩⟩⟩

/-- 允许真析取、时间和公共量等附加限制。正向推导适用于所有扩充；
    反面须另给满足全部限制的完整模型。 -/
theorem global_gain {rules : Law A → Prop} {given : A → Prop}
    {extra : Theory (A → Prop)} {q : A} {localTheory : Theory M} {p : M → Prop}
    (localBoth : Underdetermined localTheory p)
    (nonempty : Possible (fun m => fits rules given m ∧ extra m))
    (proof : Derived rules given q) :
    Gain localTheory (fun m => fits rules given m ∧ extra m) p (fun m => m q) :=
  (gain_iff _ _ _ _).mpr ⟨localBoth,nonempty,fun _ h => least h.1 proof⟩

/-- 双边见证可传给所有删项子集。这一步只用固定背景中输入的包含关系。 -/
theorem preserve_pair {rules : Law A → Prop} {extra : Theory (A → Prop)}
    {g h : A → Prop} {q : A} (sub : Within h g)
    (pair : Underdetermined (fun m => fits rules g m ∧ extra m) (fun m => m q)) :
    Underdetermined (fun m => fits rules h m ∧ extra m) (fun m => m q) := by
  have shrink (v : A → Prop) (ok : fits rules g v ∧ extra v) : fits rules h v ∧ extra v :=
    ⟨⟨fun a x => ok.1.1 a (sub a x),ok.1.2⟩,ok.2⟩
  obtain ⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩ := pair
  exact ⟨⟨x,shrink _ hx,a⟩,⟨y,shrink _ hy,b⟩⟩

/-- 每次分枝找出一个极小组。不同极小组不可能包含它，至少落入一个逐撤分枝。 -/
theorem split_minima {test : (A → Prop) → Prop}
    (mono : ∀ s t, Within s t → test s → test t)
    {allowed first other : A → Prop} (fit : Within other allowed)
    (one : MinimalBad test first) (two : MinimalBad test other) :
    first = other ∨ ∃ i, first i ∧ Within other (fun a => allowed a ∧ a ≠ i) := by
  by_cases h : Within first other
  · have reverse := ((minimal_iff mono other).mp two).2 _ h one.1
    exact .inl (funext fun i => propext ⟨h i,reverse i⟩)
  · right
    apply Classical.byContradiction
    intro n
    apply h
    intro i hi
    apply Classical.byContradiction
    intro missing
    exact n ⟨i,hi,fun a ha => ⟨fit a ha,fun e => missing (e ▸ ha)⟩⟩

/-- 目标书所用的实参键。允许多条来源映到同一个有据的键。 -/
abbrev Key := Interpretation.Classification.Target String String

structure Data (K : Type) where
  source : K → Prop
  translate : K → K → Prop
  own : K → Prop
  context : K → Prop
  independent : K → Prop

variable {K : Type}

namespace Data

/-- 第一分量是来源判断，第二是接收条件，第三是目标判断。
    不限制它们有其他来源，独立后件亦可在输入中明给。 -/
structure Model (K : Type) where
  result : K → Prop
  input : K → Prop
  target : K → Prop

def Fits (d : Data K) (m : Model K) :=
  (∀ a, d.source a → m.result a) ∧
  (∀ a b, d.translate a b → m.result a → m.input b) ∧
  (∀ b, d.own b → m.input b) ∧
  (∀ b, d.context b → m.input b → m.target b) ∧
  (∀ b, d.independent b → m.target b)

def shared (d : Data K) (b : K) := ∃ a, d.translate a b ∧ d.source a

def need (d : Data K) (b : K) :=
  d.independent b ∨ d.context b ∧ (d.own b ∨ d.shared b)

def minimal (d : Data K) : Model K where
  result := d.source
  input b := d.own b ∨ d.shared b
  target := d.need

theorem inhabited (d : Data K) : d.Fits d.minimal :=
  ⟨fun _ => id,fun a _ t h => .inr ⟨a,t,h⟩,fun _ => .inl,
    fun _ c h => .inr ⟨c,h⟩,fun _ => .inl⟩

theorem consequence (d : Data K) {m : Model K} (ok : d.Fits m) (b : K) :
    d.need b → m.target b := by
  rintro (p|⟨c,q⟩)
  · exact ok.2.2.2.2 b p
  apply ok.2.2.2.1 b c
  rcases q with q|⟨a,e,h⟩
  · exact ok.2.2.1 b q
  · exact ok.2.1 a b e (ok.1 a h)

/-- 联合回答逐项的下界能同时实现，所有超集均有同一份扩充。
    对目标间另有互斥、析取的体系只适用 global_gain 的单向保证。 -/
theorem exact_projection (d : Data K) (answers : K → Prop) :
    (∃ m, d.Fits m ∧ m.target = answers) ↔ Within d.need answers := by
  constructor
  · rintro ⟨m,ok,rfl⟩
    exact d.consequence ok
  · intro sup
    have ok := d.inhabited
    exact ⟨{d.minimal with target := answers},
      ⟨ok.1,ok.2.1,ok.2.2.1,fun b c h => sup b (.inr ⟨c,h⟩),
        fun b p => sup b (.inl p)⟩,rfl⟩

theorem exact_forced (d : Data K) (b : K) :
    Forced d.Fits (fun m => m.target b) ↔ d.need b :=
  ⟨fun h => h.2 _ d.inhabited,
    fun n => ⟨⟨_,d.inhabited⟩,fun _ ok => d.consequence ok b n⟩⟩

theorem open_iff (d : Data K) (b : K) :
    Underdetermined d.Fits (fun m => m.target b) ↔ ¬d.need b := by
  constructor
  · exact fun ⟨_,_,ok,n⟩ h => n (d.consequence ok b h)
  · intro h
    obtain ⟨m,ok,e⟩ := (d.exact_projection (fun _ => True)).mpr (fun _ _ => trivial)
    exact ⟨⟨m,ok,by change m.target b; rw [e]; trivial⟩,⟨_,d.inhabited,h⟩⟩

def isolate (d : Data K) := {d with translate := fun _ _ => False}

theorem novel_iff (d : Data K) (b : K) :
    Gain d.isolate.Fits d.Fits (fun m => m.target b) (fun m => m.target b) ↔
    d.context b ∧ d.shared b ∧ ¬d.own b ∧ ¬d.independent b := by
  rw [gain_iff,open_iff,exact_forced]
  simp only [isolate,need,shared,false_and,exists_false,or_false]
  grind

/-- 允许本家直接取得与跨书对应同内容的资料时，联合回答的像不再收窄。
    对照必须说明这些资料能否不借来源律而独立取得。 -/
def supplied (d : Data K) :=
  {d.isolate with own := fun b => d.own b ∨ d.shared b}

theorem substitute (d : Data K) (answers : K → Prop) :
    (∃ m, d.Fits m ∧ m.target = answers) ↔
    (∃ m, d.supplied.Fits m ∧ m.target = answers) := by
  rw [exact_projection,exact_projection]
  simp [Within,need,supplied,isolate,shared]

/-- 原始记录相同而模型允许两种答案时，私藏完整选择不能算从原始记录恢复。
    同一份合法记录足以打破任何单值恢复。 -/
theorem no_private_decoder (d : Data K) (b : K) (missing : ¬d.need b) :
    ¬∃ decode : Data K → Prop, ∀ m, d.Fits m → (decode d ↔ m.target b) := by
  rintro ⟨_,h⟩
  obtain ⟨⟨x,hx,a⟩,⟨y,hy,n⟩⟩ := (d.open_iff b).mpr missing
  exact n ((h y hy).mp ((h x hx).mpr a))

/-- 不知道哪一种来源证明会成立也可以迫使目标成立。只有同时撤净所有来源
    并排除独立途径，才能恢复未定。 -/
theorem other_source (d : Data K) (a a' b : K) (different : a ≠ a')
    (context : d.context b) (hit : d.source a') (link : d.translate a' b) :
    Forced ({d with source := fun x => d.source x ∧ x ≠ a} : Data K).Fits
      (fun m => m.target b) :=
  (exact_forced _ _).mpr (.inr ⟨context,.inr ⟨a',link,hit,different.symm⟩⟩)

/-- 同一槽的有向接续。改变患者、病程、发作、诊次、时点、部位或含义
    只要造成键不等，就无法沿这一条边转用。 -/
def single (sourceKey : Key) (s bridge localInput context other : Prop) : Data Key where
  source k := k = sourceKey ∧ s
  translate a b := a = b ∧ bridge
  own _ := localInput
  context _ := context
  independent _ := other

theorem aligned_iff (a b : Key) (s bridge localInput context other : Prop) :
    let d := single a s bridge localInput context other
    Gain d.isolate.Fits d.Fits (fun m => m.target b) (fun m => m.target b) ↔
      context ∧ a = b ∧ bridge ∧ s ∧ ¬localInput ∧ ¬other := by
  dsimp only
  rw [novel_iff]
  simp [single,shared,and_assoc,eq_comm,and_left_comm]

end Data

/- 用两条不同观察写法对照《难经》与《金匮要略》。
    两路都足以得同一预见。本条的实脾还须有排除例外的一项实据。 -/
namespace Liver

structure Row where
  upper : Prop
  nan : Prop
  jin : Prop
  outsideSeason : Prop
  notProsperous : Prop
  affected : Prop

def exceptCleared (r : Row) := r.outsideSeason ∨ r.notProsperous ∨ r.affected

/-- 计算这几条律最少要求的内容。三元组依次为预见、实其脾气和先实脾。
    暂撤来源律不影响另一书根据同一观察另行预见。 -/
def outputs (r : Row) (njToJg jgToNj sourceNj sourceJg : Prop) :=
  let n := r.nan ∨ jgToNj ∧ r.jin
  let j := r.jin ∨ njToJg ∧ r.nan
  let forecast := r.upper ∧ (sourceNj ∧ n ∨ sourceJg ∧ j)
  (forecast, forecast ∧ n, forecast ∧ j ∧ exceptCleared r)

theorem independent (r : Row) :
    outputs r True True True True =
    outputs r True True False True ∧
    outputs r True True True True =
    outputs r True True True False := by
  simp only [outputs,Prod.mk.injEq]
  simp [or_comm]

theorem observations_only (r : Row) :
    outputs r True True True True =
      outputs {r with nan := r.nan ∨ r.jin, jin := r.nan ∨ r.jin} False False True True := by
  simp [outputs,exceptCleared,or_comm]

theorem exception_open (r : Row) (h : r.upper) (n : r.nan ∨ r.jin)
    (unknown : ¬exceptCleared r) :
    (outputs r True True True True).2.1 ∧ ¬(outputs r True True True True).2.2 := by
  simp [outputs,h,n,unknown]

end Liver
/-- 《灵枢》杂病篇同列腰痛和项痛。已知两处都痛时，两个“不可俯仰”
    可有不同所指。任何把两处都解释为同一标志的译法都不能表达下列区别。 -/
theorem site_erasure {Site : Type} (waist neck : Site) (diff : waist ≠ neck) :
    (∃ blocked : Site → Prop, blocked waist ∧ ¬blocked neck) ∧
    (∀ blocked : Site → Prop, blocked waist → ¬blocked neck →
      ¬∃ flag : Prop, (flag ↔ blocked waist) ∧ (flag ↔ blocked neck)) := by
  refine ⟨⟨fun s => s = waist,rfl,diff.symm⟩,?_⟩
  rintro blocked a b ⟨_,x,y⟩
  exact b (y.mp (x.mpr a))

/-- 限于两条前件，分别绑定足以恢复局部回答。只要同一次合并记录更改不了部位，
    区别两种部位取值的四种配对都一定要保留。 -/
theorem site_minimum {Code : Type} (encode : Bool × Bool → Code)
    (decode : Code → Bool × Bool)
    (exactAt : ∀ w n, decode (encode (w,n)) = (w,n)) :
    Function.Injective encode := by
  rintro ⟨w,n⟩ ⟨w',n'⟩ e
  exact (exactAt w n).symm.trans ((congrArg decode e).trans (exactAt w' n'))

end MedicalHarness.Unified.CrossInference
