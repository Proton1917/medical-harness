import MedicalHarness.Global.Interpretation.ActionDomains
import MedicalHarness.Unified.Core
import MedicalHarness.Studies.VariantChecks
import MedicalHarness.Studies.WB01B
import MedicalHarness.Studies.WB02A
import MedicalHarness.Studies.WB02D
import MedicalHarness.Studies.SH08C
import MedicalHarness.Studies.SH08E
import MedicalHarness.Studies.SH20
import MedicalHarness.Studies.SHMoreSteps
import MedicalHarness.Studies.WBMoreNotes2

/-! 温疫下法。比较所引文本对同一次决定能作哪些断言。
    输入每一行都是有独立前件的文献试例。没有给证的特征不能充当否定。 -/
namespace MedicalHarness.Unified.TongueScope
open MedicalHarness.Global MedicalHarness.Global.Interpretation
open MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Studies MedicalHarness.Studies.WBCore

section Scope
variable {X I : Type} (obs : X → I → Prop)

/-- 只凭已交给比较者的证据转用。若有明否，须将它作为另一项证据给出。 -/
def Extends (x y : X) := ∀ i, obs x i → obs y i

def Stable (q : Region X) := ∀ x y, Extends obs x y → q x → q y

def Lower (p : Region X) : Region X := fun y => ∃ x, p x ∧ Extends obs x y

def Interior (u : Region X) : Region X := fun x => ∀ y, Extends obs x y → u y

theorem interior_greatest (u : Region X) :
    Stable obs (Interior obs u) ∧ Included (Interior obs u) u ∧
    ∀ q, Stable obs q → Included q u → Included q (Interior obs u) :=
  ⟨fun _ _ h k z g => k z (fun i a => g i (h i a)),
   fun x k => k x (fun _ => id),
   fun _ h sub x k y g => sub y (h x y g k)⟩

def Compatible (e : Evidence X) (q : Region X) := Stable obs q ∧ e.Fits q

/-- 任意可转用判断都在两个端点之间。上端只保证不与禁令相抵。 -/
theorem interval_iff (e : Evidence X) (q : Region X) :
    Compatible obs e q ↔ Stable obs q ∧ Included (Lower obs e.positive) q ∧
      Included q (Interior obs (fun x => ¬e.negative x)) := by
  constructor
  · rintro ⟨h,a,b⟩
    exact ⟨h,fun y ⟨x,k,g⟩ => h x y g (a x k),
      fun x k y g n => b y n (h x y g k)⟩
  · rintro ⟨h,a,b⟩
    exact ⟨h,fun x k => a x ⟨x,k,fun _ => id⟩,
      fun x n k => b x k x (fun _ => id) n⟩

/-- 必须从每个肯定例向每个禁止例找一条不能传下去的证据，方向不能颠倒。 -/
theorem separation_iff (e : Evidence X) :
    Possible (Compatible obs e) ↔
    ∀ x y, e.positive x → e.negative y → ∃ i, obs x i ∧ ¬obs y i := by
  constructor
  · rintro ⟨q,h,a,b⟩ x y p n
    exact Classical.byContradiction fun bad =>
      b y n (h x y (fun i k => Classical.byContradiction fun l => bad ⟨i,k,l⟩) (a x p))
  · intro ok
    refine ⟨Lower obs e.positive,?_,fun x k => ⟨x,k,fun _ => id⟩,?_⟩
    · exact fun _ _ h ⟨x,p,g⟩ => ⟨x,p,fun i k => h i (g i k)⟩
    · rintro y n ⟨x,p,g⟩
      obtain ⟨i,k,l⟩ := ok x y p n
      exact l (g i k)

/-- 两端都能取得。区间内部还须满足上闭条件，未任意放开各点选择。 -/
theorem endpoints (e : Evidence X) (h : Possible (Compatible obs e)) :
    Compatible obs e (Lower obs e.positive) ∧
    Compatible obs e (Interior obs (fun x => ¬e.negative x)) := by
  obtain ⟨q,g⟩ := h
  obtain ⟨_,a,b⟩ := (interval_iff obs e q).mp g
  refine ⟨⟨?_,fun x p => ⟨x,p,fun _ => id⟩,fun y n l => g.2.2 y n (a y l)⟩,
    (interior_greatest obs _).1, included_trans g.2.1 b,
    fun y n u => u y (fun _ => id) n⟩
  exact fun _ _ r ⟨x,k,i⟩ => ⟨x,k,fun j p => r j (i j p)⟩

end Scope

/-! 首条老黄苔支。固定阳明温病的完整共同背景，另给本次脉浮或沉实等注文条件。
    两侧各取一个脉候，第三行不交付这些脉候。 -/
def first (pulse : Option Bool) :=
  WB02A.paths[0].needs ++ ["阳明温病"] ++
  match pulse with
  | some false => ["脉浮洪躁甚","脉浮"]
  | some true => ["脉沉数有力","脉体沉实","燥结痞满","真正实热蔽痼","气血俱结"]
  | none => []

theorem fixed_source :
    WB02A.paths[0].line = 444 ∧ WB02A.paths[0].needs =
      ["面目俱赤","语声重浊","呼吸俱粗","大便闭","小便涩","舌苔老黄",
       "但恶热","不恶寒","日晡益甚","在本例范围"] ∧
    SH20.readings[22].line = 1398 ∧ SH20.readings[22].groups = [["脉数"]] ∧
    SH20.readings[22].claim = "不可下" ∧ SH08E.readings[34].line = 946 ∧
    SH08E.readings[34].groups = [["无表里证"],["发热七八日"],["浮数"]] ∧
    SH08E.readings[34].claim = "可下" := by decide

theorem first_branches (p : Option Bool) :
    answers WB02A.paths[0] (first p) = ["阳明温病"] ∧
    (answers WB02A.paths[1] (first p) = ["白虎汤"] ↔ p = some false) ∧
    (answers WB02A.paths[2] (first p) = ["大承气汤"] ↔ p = some true) ∧
    answers WB02A.paths[3] (first p) = [] := by
  rcases p with _|(_|_) <;> decide

/-- 色称对应、黄苔宜下升格、首条沉脉支升格、数脉禁令的适用域分开。
    各项比较预先对齐同人、同次、同类下法，正反最终判断相斥。 -/
def three (color settleYellow settleDeep inScope rapid : Prop) : Evidence (Option Bool) where
  positive p := (color ∧ settleYellow) ∨ (settleDeep ∧ p = some true)
  negative p := p = some false ∨ (inScope ∧ rapid ∧ p = some true)

/-- 脉候编号只用于这两支。舌候和共同背景已固定，比较者可多看任意一支的阳性证据。 -/
def visible (see : Region Bool) (p : Option Bool) (i : Bool) := see i ∧ p = some i

theorem three_iff (see : Region Bool) (c y w s n : Prop) :
    Possible (Compatible (visible see) (three c y w s n)) ↔
    ¬(c ∧ y) ∧ (w → see true ∧ ¬(s ∧ n)) := by
  rw [separation_iff]
  constructor
  · intro h
    constructor
    · intro k
      obtain ⟨_,a,b⟩ := h (some false) (some false) (.inl k) (.inl rfl)
      exact b a
    · intro v
      obtain ⟨i,⟨a,b⟩,_⟩ := h (some true) (some false) (.inr ⟨v,rfl⟩) (.inl rfl)
      refine ⟨(Option.some.inj b).symm ▸ a,?_⟩
      rintro ⟨u,t⟩
      obtain ⟨_,j,k⟩ := h (some true) (some true) (.inr ⟨v,rfl⟩) (.inr ⟨u,t,rfl⟩)
      exact k j
  · rintro ⟨a,b⟩ x z (p|⟨w,rfl⟩) hn
    · exact (a p).elim
    rcases hn with rfl|⟨u,t,_⟩
    · exact ⟨true,⟨(b w).1,rfl⟩,fun k => by cases k.2⟩
    · exact ((b w).2 ⟨u,t⟩).elim

/-- 原书未定不能当作禁止。不许新增证据推翻旧判断时，却不能先在无脉行断言肯定。 -/
theorem silence_gap :
    let e := three True False True False True
    let obs := visible (fun _ => True)
    Possible (Compatible obs e) ∧ Undecided e.Fits (fun q => q none) ∧
    (∀ q, Compatible obs e q → ¬q none) ∧ ¬e.negative none := by
  let e := three True False True False True
  let obs := visible (fun _ => True)
  have h : Possible (Compatible obs e) :=
    (three_iff _ _ _ _ _ _).mpr ⟨fun x => x.2,fun _ => ⟨trivial,fun x => x.1⟩⟩
  have d : Disjoint e.negative e.positive :=
    (evidence_possible _).mp (by obtain ⟨q,k⟩ := h; exact ⟨q,k.2⟩)
  have n : ¬e.negative none := by simp [e,three]
  refine ⟨h,silence e d (by simp [e,three]) n,?_,n⟩
  intro q k yes
  apply k.2.2 (some false) (.inl rfl)
  exact k.1 none (some false) (fun _ v => by cases v.2) yes

/-- 两吴各自有正面依据，且所采用的《伤寒论》禁令未覆盖此支。
    对这种交集求有据上闭的最大范围，避免把未见禁令当成原文许可。 -/
def both (c s n : Prop) : Region (Option Bool) :=
  fun p => c ∧ p = some true ∧ ¬(s ∧ n)

theorem strongest_shared (see : Region Bool) (c s n : Prop) (p : Option Bool) :
    (∃ q, Stable (visible see) q ∧ Included q (both c s n) ∧ q p) ↔
      both c s n p ∧ see true := by
  obtain ⟨stable,inside,greatest⟩ := interior_greatest (visible see) (both c s n)
  constructor
  · rintro ⟨q,h,k,v⟩
    have a := k p v
    refine ⟨a,?_⟩
    apply Classical.byContradiction
    intro miss
    have b : Extends (visible see) p (some false) := by
      intro i t
      have e := Option.some.inj (t.2.symm.trans a.2.1)
      exact (miss (e ▸ t.1)).elim
    cases (greatest q h k p v _ b).2.1
  · rintro ⟨k,d⟩
    exact ⟨_,stable,inside,fun _ r => ⟨k.1,(r true ⟨d,k.2.1⟩).2,k.2.2⟩⟩

/-- 调用原脉数条与浮数条时，单称、明确久数有热和便硬分别给出。
    只比第257条的浮数分支，固定同次无表里证且发热七八日。
    金鉴注两处的限定既可分别试验也可同时取用。 -/
def judgement (requireHard requirePersistent hard rapid lasting heat : Prop) :=
  RealizesAt (requireHard → hard) (rapid ∧ (requirePersistent → lasting ∧ heat))
where
  RealizesAt (positive negative : Prop) := ∃ q : Prop, (positive → q) ∧ (negative → ¬q)

theorem commentary_iff (h k b n l t : Prop) :
    judgement h k b n l t ↔ ¬((h → b) ∧ n ∧ (k → l ∧ t)) := by
  constructor
  · exact fun ⟨_,p,r⟩ ⟨a,y⟩ => r y (p a)
  · exact fun m => ⟨h → b,id,fun y a => m ⟨a,y⟩⟩

theorem commentary_survivor :
    judgement True True False True True True ∧
    judgement True True True True False True ∧
    ¬judgement True True True True True True ∧
    ¬judgement False False False True False True := by simp [commentary_iff]

/-! 《温疫论》三个不同的问句。只比较指定文本依据，不据未给的依据断言禁用。
    在温疫背景下，边白中微黄是否算舌黄、是否算黄苔分别试设。 -/
structure Yellow where
  rimWhite : Prop
  centerFaint : Prop
  asYellowTongue : Prop
  asYellowCoat : Prop
  fullness : Prop
  threeChannel : Prop
  internal : Prop
  divided : Prop
  residue : Prop

def repeatAddition (x : Yellow) :=
  x.threeChannel ∧ x.internal ∧ x.divided ∧ x.residue

def earlyAddition (x : Yellow) (either : Prop) :=
  (x.asYellowTongue ∧ x.fullness) ∨ (either ∧ (x.asYellowTongue ∨ x.fullness))

def documentedAddition (x : Yellow) (either : Prop) :=
  repeatAddition x ∨ earlyAddition x either

/-- 只让步“舌黄”对应，尚需给出何种额外依据。 -/
theorem addition_iff (x : Yellow) (either : Prop) (h : x.asYellowTongue) :
    documentedAddition x either ↔ repeatAddition x ∨ x.fullness ∨ either := by
  constructor
  · rintro (r|⟨_,f⟩|⟨k,_⟩)
    · exact .inl r
    · exact .inr (.inl f)
    · exact .inr (.inr k)
  · rintro (r|f|k)
    · exact .inl r
    · exact .inr (.inl ⟨h,f⟩)
    · exact .inr (.inr ⟨k,.inl h⟩)

def quotation (fullness : Prop) : Yellow :=
  ⟨True,True,True,True,fullness,False,False,False,False⟩

theorem quote_limits :
    let x := quotation False
    x.rimWhite ∧ x.centerFaint ∧ x.asYellowTongue ∧ x.asYellowCoat ∧
    ¬documentedAddition x False ∧ documentedAddition x True ∧
    documentedAddition (quotation True) False := by
  simp [quotation,documentedAddition,repeatAddition,earlyAddition]

/-- 旁证。即使见“初头硬”，也不自动具足仲景的两组禁攻前件。
    第209条的试前背景与试后结果均需有据，未记结果保持未定。 -/
def attackBan (background tested : Bool) (gas : Option Bool)
    (post slight hard : Bool) :=
  (background ∧ SH08C.permit tested gas = some false) ∨ (post ∧ slight ∧ hard)

theorem stool_iff (a t : Bool) (g : Option Bool) (b s h : Bool) :
    attackBan a t g b s h ↔ (a ∧ t ∧ g = some false) ∨ (b ∧ s ∧ h) := by
  cases t <;> simp [attackBan,SH08C.permit]

theorem stool_separation :
    SH08C.readings[8].line = 831 ∧
    SH08C.readings[8].groups = [["少与小承气汤"],["不转矢气"]] ∧
    SH08E.readings[5].line = 902 ∧
    SH08E.readings[5].groups = [["阳明下后"],["腹微满"],["初硬"]] ∧
    ¬attackBan true true none false false true ∧
    attackBan true true (some false) false false true ∧
    attackBan true true none true true true := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  simp [stool_iff]

/-! 同一复诊的两层问题。将第15条、16条各自的共同前件同诊对齐另作假设。
    在已沉的两个深度、两种力候上比较。深而无力与弱在本设例试作同一。 -/
structure Return where
  very : Bool
  strong : Bool

def ban (literal : Bool) (p : Return) := p.very = literal ∨ p.strong = false

/-- 同一大类中区分承气与非承气。false 是容许的其他实现，不指认具体方名。
    any 要求有一种实现，named 要求属于承气，forbid 禁的是承气。 -/
def Realizes (any named forbid : Prop) (m : Region Bool) :=
  (any → ∃ i, m i) ∧ (named → m true) ∧ (forbid → ¬m true)

theorem realization_iff (a p n : Prop) :
    Possible (Realizes a p n) ↔ ¬(p ∧ n) := by
  constructor
  · exact fun ⟨_,_,y,b⟩ ⟨i,j⟩ => b j (y i)
  · intro h
    exact ⟨fun i => if i then p else a,fun k => ⟨false,k⟩,id,fun j i => h ⟨i,j⟩⟩

/-- 只有另外的种类排他性才会迫使这一大类的存在见证属于承气。
    兼容“当下”“不可行承气”的最小模型与吴氏第11条对应。 -/
theorem substitute :
    WB02B.paths[2].line = 484 ∧
    answers WB02B.paths[2] WB02B.paths[2].needs = ["增液汤"] ∧
    Realizes True False True (· = false) ∧
    ¬Possible (fun m => Realizes True False True m ∧ ∀ i, m i → i = true) := by
  refine ⟨by decide,by decide,⟨fun _ => ⟨false,rfl⟩,False.elim,fun _ => by decide⟩,?_⟩
  rintro ⟨m,⟨a,_,n⟩,only⟩
  obtain ⟨i,k⟩ := a trivial
  exact n trivial (only i k ▸ k)

theorem return_sources :
    WB02B.paths[9].line = 509 ∧ WB02B.paths[9].needs =
      ["下后数日","热不退或退不尽","口燥咽干","舌苔干黑或金黄","脉沉有力"] ∧
    WB02B.paths[9].options = ["护胃承气汤微和"] ∧
    WB02B.paths[10].options = ["增液汤"] ∧
    WB02B.paths[11].line = 515 ∧
    VariantChecks.pulse[1].needs = ["阳明温病","下后二三日","下证复现","脉不甚沉"] ∧
    VariantChecks.pulse[2].needs = ["阳明温病","下后二三日","下证复现","脉沉而无力"] ∧
    VariantChecks.answersFor VariantChecks.pulse VariantChecks.pulse[2].needs =
      ["只可增液","不可与承气"] := by decide

/-- 吴有性所述先后条件。该诊“脉复沉”另由 Return 两档均已沉给出。
    下后初浮与复诊沉不能用同一时点代替。 -/
def relapse (internal firstDeepRapid afterFloat noSweat dayTwoThree : Prop) :=
  internal ∧ firstDeepRapid ∧ afterFloat ∧ noSweat ∧ dayTwoThree

/-- w 是第15条同诊且护胃承气纳入同次禁令的强读，y 是吴有性更下的肯定依据，
    f 是把这一更下限于承气。第16条背景已给；本段的结论同问一个最终许可。 -/
def Fits (literal : Bool) (w y f : Prop) (p : Return) :=
  Realizes y ((w ∧ p.strong) ∨ (y ∧ f)) (ban literal p)

theorem return_iff (r : Bool) (w y f : Prop) (p : Return) :
    Possible (Fits r w y f p) ↔
    ¬(w ∧ p.strong ∧ p.very = r) ∧ ¬(y ∧ f ∧ ban r p) := by
  rw [Fits,realization_iff]
  constructor
  · exact fun n => ⟨fun ⟨a,b,c⟩ => n ⟨.inl ⟨a,b⟩,.inl c⟩,
      fun ⟨a,b,c⟩ => n ⟨.inr ⟨a,b⟩,c⟩⟩
  · rintro ⟨u,v⟩ ⟨h|h,b⟩
    · exact b.elim (fun c => u ⟨h.1,h.2,c⟩)
        (fun k => Bool.noConfusion (h.2.symm.trans k))
    · exact v ⟨h.1,h.2,b⟩

/-- 每个受检复诊用同一个版本。只要吴有性的“更下”没有被窄化成承气，
    它不再限缩第15、16条未知量的可行范围。 -/
def Covers (D : Region Return) (r : Bool) (w y f : Prop) :=
  ∃ m : {p // D p} → Region Bool, ∀ p, Fits r w y f p.val (m p)

theorem fixed_iff (D : Region Return) (r : Bool) (w y f : Prop) :
    Covers D r w y f ↔
      (w → ¬D ⟨r,true⟩) ∧ (y → f → ∀ p, D p → p.strong ∧ p.very ≠ r) := by
  rw [Covers,Core.fixed (fun p : {p // D p} => Fits r w y f p.val)]
  simp only [Subtype.forall]
  constructor
  · intro h
    refine ⟨fun a b => ((return_iff _ _ _ _ _).mp (h _ b)).1 ⟨a,rfl,rfl⟩,?_⟩
    intro i j p k
    have n : ¬ban r p := fun b => ((return_iff _ _ _ _ _).mp (h _ k)).2 ⟨i,j,b⟩
    exact ⟨(by cases g : p.strong; exact (n (.inr g)).elim; rfl),fun c => n (.inl c)⟩
  · rintro ⟨h,n⟩ p k
    apply (return_iff _ _ _ _ _).mpr
    constructor
    · rintro ⟨a,b,c⟩
      have e : p = ⟨r,true⟩ := by cases p; simp_all only
      exact h a (e ▸ k)
    · rintro ⟨i,j,t⟩
      have a := n i j p k
      exact t.elim a.2 (fun g => Bool.noConfusion (a.1.symm.trans g))

/-- 逐例可改版本与整组固定版本不同。两种版本对沉而无力都有同一禁令。 -/
theorem version_obstruction :
    (∀ p, ∃ r, Possible (Fits r True True False p)) ∧
    ¬(∃ r, Covers (fun _ => True) r True True False) ∧
    (∀ r, Covers (fun _ => True) r False True False) ∧
    (∀ r v, ¬Possible (Fits r False True True ⟨v,false⟩)) := by
  refine ⟨fun p => ⟨!p.very,?_⟩,?_,?_,?_⟩
  · rw [return_iff]
    simp
  · exact fun ⟨r,h⟩ => ((fixed_iff _ _ _ _ _).mp h).1 trivial trivial
  · intro r
    rw [fixed_iff]
    simp
  · intro r v
    rw [return_iff]
    simp [ban]

/-- 将两个版本的固定参数结果合起来。在严格重叠、一般更下不限方的试读中，
    必须而且只须少掉一种深度的有力例；极大域恰为各去掉一个点的两域。 -/
theorem maximal_domains (D : Region Return) :
    (∃ r, Covers D r True True False) ↔
    Included D (· ≠ ⟨true,true⟩) ∨ Included D (· ≠ ⟨false,true⟩) := by
  have atVersion (r : Bool) :
      Covers D r True True False ↔ Included D (· ≠ ⟨r,true⟩) := by
    rw [fixed_iff]
    exact ⟨fun k _ p eq => k.1 trivial (eq ▸ p),
      fun u => ⟨fun _ p => u _ p rfl,fun _ => False.elim⟩⟩
  constructor
  · rintro ⟨_|_,k⟩
    · exact .inr ((atVersion _).mp k)
    · exact .inl ((atVersion _).mp k)
  · rintro (k|k)
    · exact ⟨true,(atVersion true).mpr k⟩
    · exact ⟨false,(atVersion false).mpr k⟩

theorem incomparable :
    let A : Region Return := (· ≠ ⟨true,true⟩)
    let B : Region Return := (· ≠ ⟨false,true⟩)
    Covers A true True True False ∧ Covers B false True True False ∧
    Outside A B ∧ Outside B A := by
  refine ⟨(fixed_iff _ _ _ _ _).mpr ⟨fun _ k => k rfl,fun _ => False.elim⟩,
    (fixed_iff _ _ _ _ _).mpr ⟨fun _ k => k rfl,fun _ => False.elim⟩,
    ⟨⟨false,true⟩,(fun h => by cases h),fun h => h rfl⟩,
    ⟨⟨true,true⟩,(fun h => by cases h),fun h => h rfl⟩⟩

/-! 方后止服、相隔数日的重新判断。 -/
open ActionDomains

theorem stop_sources :
    SHMoreSteps.notes08C[0].line = 826 ∧
    SHMoreSteps.notes08C[0].requires = ["得下"] ∧
    SHMoreSteps.triggered SHMoreSteps.notes08C[0] [0] = ["余勿服"] ∧
    WBMoreNotes2.notes02A[4].line = 450 ∧
    WBMoreNotes2.notes02A[4].needs = ["大承气汤","先服一杯","约二时","得利"] ∧
    answers WBMoreNotes2.notes02A[4] WBMoreNotes2.notes02A[4].needs = ["止后服"] ∧
    WBMoreNotes2.notes02B[17].line = 513 ∧
    answers WBMoreNotes2.notes02B[17] ["护胃承气汤","得利"] = [] ∧
    answers WBMoreNotes2.notes02B[17] ["护胃承气汤","得结粪"] = ["止后服"] := by decide

/-- day 以实际发作为单位，限定比较只看同一发作。不得由早次沉数
    自动判后一次也数。 -/
def History (day : Event → Nat) (prior mid now : Event)
    (internal deepRapid floating noSweat deep : Region Event) :=
  day prior ≤ day mid ∧ prior.episode = mid.episode ∧ prior ≠ mid ∧
  relapse (internal prior) (deepRapid prior) (floating mid) (noSweat mid)
    (mid.DayGap day now 2 ∨ mid.DayGap day now 3) ∧ deep now

/-- 保留早诊所定停服和后诊有据许可。把两次都投到同一个行动编号则矛盾。 -/
theorem stop_and_return {O T M : Type} {day : Event → Nat} {before : Event}
    {i d f n g : Region Event} (old later : Action O T M)
    (h : History day before old.event later.event i d f n g) :
    Possible (ActionDomains.Valid (fun _ => False)
      (Requires later True) (Requires old True) False True) ∧
    ¬Possible (ActionDomains.Valid (fun _ => False)
      (Requires later True) (Requires later True) False True) := by
  have a : old.event.Before day later.event :=
    (h.2.2.2.1.2.2.2.2).elim (fun x => Event.gap_positive x (by decide))
      (fun x => Event.gap_positive x (by decide))
  have ne := (Event.before_scope a).2.2.1
  rw [pair_iff,pair_iff]
  exact ⟨fun k => ne (congrArg (·.event) k.2.2.2.symm),
    fun k => k ⟨trivial,trivial,trivial,rfl⟩⟩

theorem history_live :
    let event := fun k => Event.mk ⟨⟨1,1⟩,1⟩ k
    History Event.occurrence (event 0) (event 1) (event 3)
      (· = event 0) (· = event 0) (· = event 1) (· = event 1) (· = event 3) ∧
    event 3 ≠ event 0 :=
  ⟨⟨by decide,rfl,by decide,⟨rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,rfl⟩,by decide⟩

/-- 把上焦两条、下后第33条送回原路径。后条的“勿轻与”不升级为首支的“断不可”。 -/
theorem adjacent_contexts :
    WB01B.paths[7].line = 114 ∧
    answers WB01B.paths[7] ["太阴温病","脉浮洪","舌黄","渴甚","大汗","面赤","恶热"] =
      ["白虎汤"] ∧
    WB01B.paths[26].line = 143 ∧
    answers WB01B.paths[26]
      ["太阴病二三日","舌微黄","寸脉盛","心烦懊憹","起卧不安","欲呕不得呕","无中焦证"] =
      ["栀子豉汤"] ∧
    answers WB02A.paths[0] WB01B.paths[26].needs = [] ∧
    WB02D.paths[8].line = 585 ∧
    answers WB02D.paths[8] ["阳明温病","下后","脉静","身不热","舌上津回","十数日不大便"] =
      ["可与益胃增液、不可再与承气"] ∧
    answers WB02D.paths[8] WB02D.paths[9].needs = [] := by decide

/-- 下卷〈肢体浮肿〉开头一支明给单称脉数。各项均是该支同诊的证据，
    浮肿后的分类与具体方名不在本句；这里固定时疫。 -/
def explicitRapid (fever thirst yellow ache full pain rapid : Prop) :=
  fever ∧ thirst ∧ yellow ∧ ache ∧ full ∧ pain ∧ rapid

theorem plain_rapid_iff (a b c d e f n scope final : Prop) :
    (∃ q : Prop, (explicitRapid a b c d e f n → final → q) ∧ (scope → n → ¬q)) ↔
      ¬(a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ n ∧ scope ∧ final) := by
  constructor
  · exact fun ⟨_,x,y⟩ ⟨i,j,k,l,m,o,p,s,t⟩ => y s p (x ⟨i,j,k,l,m,o,p⟩ t)
  · intro z
    refine ⟨explicitRapid a b c d e f n ∧ final,And.intro,?_⟩
    exact fun s p ⟨⟨i,j,k,l,m,o,_⟩,t⟩ => z ⟨i,j,k,l,m,o,p,s,t⟩

/-- 戴天章的“属里证”、疫邪在表与吴有性的入胃分别赋值。
    两种转用均只从本地判断进入同次的里位，未取反向。 -/
def Sites (whiteDry feverScope sand bySigns byStomach single : Prop) :=
  ∃ surface inside signs gastric : Prop,
    (whiteDry → surface) ∧ (whiteDry → feverScope → signs) ∧ (sand → gastric) ∧
    (bySigns → signs → inside) ∧ (byStomach → gastric → inside) ∧
    (single → surface → ¬inside)

theorem sites_iff (d f s i g k : Prop) :
    Sites d f s i g k ↔ ¬(d ∧ k ∧ ((f ∧ i) ∨ (s ∧ g))) := by
  constructor
  · rintro ⟨_,_,_,_,surface,signs,gastric,left,right,one⟩ ⟨hd,hk,h⟩
    apply one hk (surface hd)
    exact h.elim (fun t => left t.2 (signs hd t.1)) (fun t => right t.2 (gastric t.1))
  · intro notBoth
    refine ⟨d,((d ∧ f) ∧ i) ∨ (s ∧ g),d ∧ f,s,id,And.intro,id,
      fun a b => .inl ⟨b,a⟩,fun a b => .inr ⟨b,a⟩,?_⟩
    exact fun hk hd h => notBoth ⟨hd,hk,h.elim (fun a => .inl ⟨a.1.2,a.2⟩) Or.inr⟩

theorem two_obstructions :
    Sites True True True True True False ∧ Sites True True True False False True ∧
    ¬Sites True True True True False True ∧ ¬Sites True True True False True True := by
  simp [sites_iff]

end MedicalHarness.Unified.TongueScope
