import MedicalHarness.Unified.FormulaScale
import MedicalHarness.Unified.HerbAction
import MedicalHarness.Unified.Medication
import MedicalHarness.Unified.Materia
import MedicalHarness.Unified.Preparation
import MedicalHarness.Unified.Readings
import MedicalHarness.Studies.WB01B
import MedicalHarness.Studies.WBMoreRecipes3

/-! 制本号确定出处。跨书对读时，两张各自只选一方的列可描述同一个拟处置。
    施用记录含受者、病程、发作、事件、施者、制备记录、服次和方名。 -/
namespace MedicalHarness.Unified.PrescriptionSynthesis
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Global.Books
open MedicalHarness.Global.Interpretation.Objects MedicalHarness.Studies
open Medication

section Table
variable {I S K V A Q : Type}

/-- 同一服后的决定。保留前一服身份与复察事件。 -/
structure Review where
  dose : Dose
  revisit : Event
  deriving DecidableEq

/-- 一列一条来源的实参。正反查询可以包含动作、量、部位、制法和时点。
    只有明确转入本次决定的判断才放在相应一侧。 -/
structure Use (I S Q : Type) where
  col : I
  origin : S
  atReview : Review
  yes : Q → Prop
  no : Q → Prop

variable (base : Theory (I → A → Prop)) (e : S → Entry K V A)
variable (m : I → A → Prop) (xs : Use I S Q → Prop)

def onRecord (r : I → S → Prop) (x : Use I S Q) :=
  xs x ∧ r x.col x.origin

def localYes (r : I → S → Prop) (x : Use I S Q) (q : Q) := onRecord xs r x ∧ x.yes q
def localNo (r : I → S → Prop) (x : Use I S Q) (q : Q) := onRecord xs r x ∧ x.no q

/-- 所有来源同时读取，同一服同一次决定只有一个解释。判据保留全表赋值。
    相容时取所有同址来源肯定项之并集即可。不在这里推出已经给药。 -/
theorem table_projection :
    (∃ r, ∃ f : Review → Q → Prop, Preparation.Expanded base e (m,r) ∧
      HerbAction.FitsAll (localYes xs r) (localNo xs r) (fun x => f x.atReview)) ↔
    base m ∧ (∀ i s, obey (m i) (e s).rule) ∧
      ∀ x y, x.atReview = y.atReview → ∀ q,
      localYes xs (fun i s => contains (m i) (e s).requires) x q →
      ¬localNo xs (fun i s => contains (m i) (e s).requires) y q := by
  constructor
  · rintro ⟨r,f,h,z⟩
    obtain ⟨b,g,rfl⟩ := (Preparation.expansion_iff base e m r).mp h
    exact ⟨b,g,(HerbAction.uniform_iff _ _ Use.atReview).mp ⟨f,z⟩⟩
  · rintro ⟨b,g,c⟩
    let r := fun i s => contains (m i) (e s).requires
    obtain ⟨f,h⟩ := (HerbAction.uniform_iff (localYes xs r) (localNo xs r) Use.atReview).mpr c
    exact ⟨r,f,(Preparation.expansion_iff base e m r).mpr ⟨b,g,rfl⟩,h⟩

/-- 只在原结论已经出现时检查。多个前件同时缺失可任选一项拦截。 -/
def Gap (D : A → Prop) :=
  (∃ a, D a) ∧ ∃ i s, m i (e s).result ∧ D = Preparation.Missing m e i s

theorem recheck_iff (ok : ∀ i s, obey (m i) (e s).rule) (keep : A → Prop) :
    Preparation.Recovers m e keep ↔ ∀ D, Gap e m D → ∃ a, D a ∧ keep a := by
  constructor
  · rintro read D ⟨⟨a,ha⟩,i,s,head,rfl⟩
    apply Classical.byContradiction
    intro h
    exact ha.2 ((read i s).mp ⟨head,fun b hb k => Classical.byContradiction
      (fun t => h ⟨b,⟨hb,t⟩,k⟩)⟩ a ha.1)
  · intro hits i s
    constructor
    · rintro ⟨head,checks⟩ a ha
      apply Classical.byContradiction
      intro bad
      obtain ⟨b,⟨hb,no⟩,k⟩ := hits (Preparation.Missing m e i s) ⟨⟨a,ha,bad⟩,i,s,head,rfl⟩
      exact no (checks b hb k)
    · intro u
      obtain ⟨a,eq,ha⟩ := ok i s u
      exact ⟨(Option.some.inj eq).symm ▸ ha,fun a h _ => u a h⟩

/-- 只需真实出现且按包含极小的缺项集。无需枚举所有候选复核表。 -/
theorem reduced_iff (ok : ∀ i s, obey (m i) (e s).rule)
    (basis : (A → Prop) → Prop) (real : ∀ d, basis d → Gap e m d)
    (cover : ∀ D, Gap e m D → ∃ d, basis d ∧ ∀ a, d a → D a) (keep : A → Prop) :
    Preparation.Recovers m e keep ↔ ∀ d, basis d → ∃ a, d a ∧ keep a := by
  rw [recheck_iff e m ok]
  refine ⟨fun h d hd => h d (real d hd),fun h D hD => ?_⟩
  obtain ⟨d,hd,le⟩ := cover D hD
  obtain ⟨a,u,v⟩ := h d hd
  exact ⟨a,le a u,v⟩

/-- 若每一块互不相交，极小选择恰是每块选一个且不含块外项目。 -/
def Hits (B : (A → Prop) → Prop) (W : A → Prop) := ∀ d, B d → ∃ a, d a ∧ W a

theorem one_per_block (B : (A → Prop) → Prop)
    (disjoint : ∀ d t, B d → B t → ∀ a, d a → t a → d = t)
    (W : A → Prop) (hit : Hits B W) :
    (∀ a, W a → ¬Hits B (fun b => W b ∧ b ≠ a)) ↔
    (∀ a, W a → ∃ d, B d ∧ d a) ∧
    (∀ d, B d → ∀ a b, d a → W a → d b → W b → a = b) := by
  have need : ∀ a, ¬Hits B (fun b => W b ∧ b ≠ a) →
      ∃ d, B d ∧ d a ∧ ∀ b, d b → W b → b = a := by
    intro a h
    apply Classical.byContradiction
    intro bad
    apply h
    intro d hd
    obtain ⟨x,u,v⟩ := hit d hd
    by_cases t : x = a
    · subst x
      exact Classical.byContradiction fun no => bad ⟨d,hd,u,fun y k l =>
        Classical.byContradiction fun ne => no ⟨y,k,l,ne⟩⟩
    exact ⟨x,u,v,t⟩
  constructor
  · intro minimal
    constructor
    · intro a ha
      obtain ⟨d,hd,u,_⟩ := need a (minimal a ha)
      exact ⟨d,hd,u⟩
    · intro d hd a b ha wa hb wb
      obtain ⟨t,ht,u,one⟩ := need a (minimal a wa)
      obtain rfl := disjoint d t hd ht a ha u
      exact (one b hb wb).symm
  · rintro ⟨inside,one⟩ a ha h
    obtain ⟨d,hd,u⟩ := inside a ha
    obtain ⟨b,hb,wb,ne⟩ := h d hd
    exact ne (one d hd b a hb wb u ha)
/-- 检验所有允许列。head 有一条前件齐全的生效来路 t。若 s 与 t 可同选，
    核对 s 新增的前件。若两方互斥，核对 s 所选制本即可。
    下界见证可以来自不同的列，分别满足同一套固定背景。 -/
theorem grounded_minimum {T : Type} (producer : T → Entry K V A)
    (models : (A → Prop) → Prop) (exclusive : A → A → Prop) (W : A → Prop)
    (sound : ∀ m, models m → ∀ s, obey m (e s).rule)
    (ground : ∀ m, models m → ∀ s, m (e s).result →
      ∃ t, (producer t).result = (e s).result ∧ contains m (producer t).requires)
    (mutex : ∀ m, models m → ∀ a b, exclusive a b → m a → ¬m b)
    (upper : ∀ s t, (producer t).result = (e s).result →
       (∀ a ∈ (e s).requires, a ∈ (producer t).requires ∨ W a) ∨
       ∃ a ∈ (e s).requires, ∃ b ∈ (producer t).requires, W a ∧ exclusive a b)
    (witness : ∀ a, W a → ∃ m s, models m ∧ m (e s).result ∧ a ∈ (e s).requires ∧
      ¬m a ∧ ∀ b ∈ (e s).requires, b ≠ a → m b) (keep : A → Prop) :
    (∀ m, models m → Preparation.Recovers (fun _ : Unit => m) e keep) ↔
      ∀ a, W a → keep a := by
  constructor
  · intro recover a ha
    obtain ⟨u,s,hu,h,ins,no,rest⟩ := witness a ha
    apply Classical.byContradiction
    intro missed
    exact no (((recover u hu) () s).mp
      ⟨h,fun b hb k => rest b hb (fun eq => missed (eq ▸ k))⟩ a ins)
  · intro all u hu _ s
    constructor
    · rintro ⟨head,check⟩
      obtain ⟨t,eq,req⟩ := ground u hu s head
      rcases upper s t eq with extra|⟨a,ha,b,hb,k,ne⟩
      · exact fun a ha => (extra a ha).elim (req a) (fun k => check a ha (all a k))
      exact (mutex u hu a b ne (check a ha (all a k)) (req b hb)).elim
    · intro req
      obtain ⟨a,eq,ha⟩ := sound u hu s req
      exact ⟨(Option.some.inj eq).symm ▸ ha,fun a h _ => req a h⟩
end Table

section Processing
open WBMoreRecipes3

/-- 计数前后同为九对，猪肤与黄土两对的归属却交换。
    控涎丹共用的两味也各有自己的处理。 -/
theorem additional_wordings :
    SH11B.formulas[5].drugs[0].wording = "豬膚（一斤）" ∧
    form03C[5].entries[0].drug.wording = "豬膚（一斤，用白皮從內刮去肥，令如紙薄）" ∧
    X20.names JGMore.formsJG16[3].drugs = WBMoreCore.names form03F[3] ∧
    JGMore.formsJG16[3].drugs[3].wording = "附子（炮）" ∧
    form03F[3].entries[3].drug.wording = "附子（炮，三兩）" ∧
    JGMore.formsJG16[3].tailText.map (·.fragment) =
      some "右七味，以水八升，煮取三升，分溫二服。" ∧
    form03F[3].directions = [(1182,"水八升，煮取二升，分溫二服（分量服法，悉錄古方，未敢增減，用者自行斟酌可也）。")] ∧
    form03E[5].entries[0].drug.wording = "甘遂（去心制）" ∧
    form03E[5].entries[1].drug.wording = "大戟（去皮製）" :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- 每书升值各自固定为正。保留两方共同分两服，不能同时对齐水量和取液量。
    若额外以体积均分，每服体积相同与取液量相同是同一条限制。 -/
theorem yellow_earth (water liquid dose : Prop) :
    (∃ j w : Rat, 0 < j ∧ 0 < w ∧ (water → 8*j = 8*w) ∧
      (liquid → 3*j = 2*w) ∧ (dose → (3*j)/2 = (2*w)/2)) ↔
    ¬(water ∧ (liquid ∨ dose)) := by
  constructor
  · rintro ⟨j,w,_,_,h⟩
    grind
  · intro h
    by_cases k : water
    · exact ⟨1,1,by decide,by decide,by grind⟩
    exact ⟨2,3,by decide,by decide,by grind⟩
end Processing

section Jujube

/-- 主药条目的毒性、主治、功效各有原字段。方中的“熬”没有被抹去。 -/
theorem materia_origin :
    (BC.trio.map BCCore.Drug.number = [269,257,262] ∧
     X20.names X20.song.drugs = BC.trio.map (·.main.name) ∧
     X20.names X20.jin.drugs = BC.trio.map (·.main.name) ∧
     X20.song.drugs.head?.map (·.wording) = some "芫花（熬）" ∧
     X20.jin.drugs.head?.map (·.wording) = some "芫花（熬）" ∧
     BC.trio.map (·.main.tox.wording) = ["有小毒","有毒","有小毒"]) ∧
    BCCore.has BC241.rows ⟨257,.main,"甘遂",.indication,"","","留飲"⟩ = true ∧
    BCCore.has BC241.rows ⟨257,.main,"甘遂",.effect,"","利","水、穀道"⟩ = true :=
  ⟨BC.column_bridge,by decide,by decide⟩

/-- 对齐后的局部回答仍是有单位的下一服要求。none 表示此处没有再服要求。
    未受限制时允许一切回答。初量与增量由外部同尺度读数提供。 -/
def Guidance (start : Rat) (persists governs : Prop) (z : Option Rat) :=
  governs → (persists → z = some (2*start)) ∧ (¬persists → z = none)

def Common (start step : Rat) (s j persists governs exactS exactJ : Prop) (z : Option Rat) :=
  Rule s exactS (z = some (start + step)) ∧
  Rule j exactJ (z = some (start + step)) ∧ Guidance start persists governs z

theorem double_iff (a b : Rat) : some (2*a) = some (a+b) ↔ a = b := by
  rw [Option.some.injEq]
  grind

/-- 附加“倍之”与“病去即止”后，保留完整的触发、必要条件读法和计量。
    每个等式都在同一种量内。 -/
theorem amount_fibre (a b : Rat) (s j p g x y : Prop) :
    (∃ z, Common a b s j p g x y z) ↔
      (g → Rule s x (p ∧ a = b) ∧ Rule j y (p ∧ a = b)) ∧
      (¬g → Joint s j x y True) := by
  constructor
  · rintro ⟨z,h,k,l⟩
    constructor
    · intro hg
      have key : (z = some (a+b)) ↔ p ∧ a = b := by
        by_cases hp : p
        · rw [(l hg).1 hp,double_iff]
          simp [hp]
        · rw [(l hg).2 hp]
          simp [hp]
      rw [←key]
      exact ⟨h,k⟩
    · exact fun _ => ⟨_,_,h,k,fun _ => Iff.rfl⟩
  · rintro ⟨h,k⟩
    by_cases hg : g
    · by_cases hp : p
      · exact ⟨some (2*a),by simpa only [double_iff,hp,true_and] using (h hg).1,
          by simpa only [double_iff,hp,true_and] using (h hg).2,by simp [Guidance,hp]⟩
      · exact ⟨none,by simpa [hp] using (h hg).1,by simpa [hp] using (h hg).2,by simp [Guidance,hp]⟩
    · obtain ⟨q,r,hs,hj,eq⟩ := k hg
      rw [←eq trivial] at hj
      by_cases t : q
      · exact ⟨some (a+b),by simpa [t] using hs,by simpa [t] using hj,fun u => (hg u).elim⟩
      · exact ⟨none,by simpa [t] using hs,by simpa [t] using hj,fun u => (hg u).elim⟩

/-- 记录所给为下否、未除、下少，三者共用一个补全。 -/
def Compatible (a b : Rat) (e p l : Option Bool) (n g x y : Prop) (z : Option Rat) :=
  ∃ v s j, Completes p v ∧ Variant e (some v) l n s j ∧ Common a b s j (v = true) g x y z

theorem partial_iff (a b : Rat) (e p l : Option Bool) (n g x y : Prop) :
    (∃ z, Compatible a b e p l n g x y z) ↔
    ∃ v s j, Completes p v ∧ Variant e (some v) l n s j ∧
      (g → Rule s x (v = true ∧ a = b) ∧ Rule j y (v = true ∧ a = b)) ∧
      (¬g → Joint s j x y True) := by
  constructor
  · rintro ⟨z,v,s,j,hv,h,k⟩
    exact ⟨v,s,j,hv,h,(amount_fibre _ _ _ _ _ _ _ _).mp ⟨z,k⟩⟩
  · rintro ⟨v,s,j,hv,h,k⟩
    obtain ⟨z,hz⟩ := (amount_fibre _ _ _ _ _ _ _ _).mpr k
    exact ⟨z,v,s,j,hv,h,hz⟩

/-- 序录的量确实管本次决定、两书均只取正向时，每一份完整观察的最大可行域。 -/
theorem governed_domain (a b : Rat) (d p l n : Prop) :
    (∃ z, Common a b (X20.nextSong d (p ∧ (n → l))) (X20.nextJin d)
      p True False False z) ↔
    ((¬d → p ∧ a = b) ∧ (d → p → (n → l) → a = b)) := by
  rw [amount_fibre]
  simp only [Rule, X20.nextSong, X20.nextJin]
  grind

/-- 在同次给药后按原读已知病未除。撤去任一来源，或初量等于增量，均有见证。 -/
theorem triple_iff (a b : Rat) (song jin bc : Prop) :
    (∃ d z, Common a b (song ∧ X20.nextSong d True) (jin ∧ X20.nextJin d)
       True bc False False z) ↔ (song ∧ jin ∧ bc → a = b) := by
  simp only [amount_fibre,Medication.joint_iff,Rule,X20.nextSong,X20.nextJin]
  constructor
  · rintro ⟨d,h⟩
    grind
  · intro h
    exact ⟨jin,by grind⟩

/-- 允许的开关组。次日决定是一个有量的对象，各书取得各自投影。 -/
def switches (a b : Rat) (t : Bool × Bool × Bool) :=
  ∃ d z, Common a b (t.1 ∧ X20.nextSong d True) (t.2.1 ∧ X20.nextJin d)
       True (t.2.2 = true) False False z

def twoViews (i : Fin 3) (t : Bool × Bool × Bool) :=
  if i = 0 then (t.1,t.2.1) else if i = 1 then (t.1,t.2.2) else t.2

/-- 三个两两投影会多出三书全取的组合。所有三个删一方案均保留原来的病未除。 -/
theorem pairwise_failure (a b : Rat) (diff : a ≠ b) :
    RecipeFactors.Join twoViews (switches a b) (true,true,true) ∧
    ¬switches a b (true,true,true) ∧
    ¬(∀ t, RecipeFactors.Same twoViews (switches a b) t → switches a b = t) := by
  have missing : ¬switches a b (true,true,true) := by simp only [switches,triple_iff]; simp [diff]
  have extra : RecipeFactors.Join twoViews (switches a b) (true,true,true) := by
    intro i
    by_cases h : i = 0
    · exact ⟨(true,true,false),by simp only [switches,triple_iff]; simp,by simp [twoViews,h]⟩
    by_cases k : i = 1
    · exact ⟨(true,false,true),by simp only [switches,triple_iff]; simp,by simp [twoViews,k]⟩
    exact ⟨(false,true,true),by simp only [switches,triple_iff]; simp,by simp [twoViews,h,k]⟩
  exact ⟨extra,missing,fun unique => missing (((RecipeFactors.unique_iff _ _).mp unique).1 _ extra)⟩

/-- 已下未除且明确不属下少。《伤寒论》另取必要条件读法。
    量同则只容宽读，量异则只容窄读。 -/
theorem reading_forced (a b : Rat) (n : Prop) :
    (∃ z, Compatible a b (some true) (some true) (some false) n True True False z) ↔
       (n ↔ a ≠ b) := by
  simp only [partial_iff,variant_iff,completes_iff,Rule]
  simp
  constructor
  · rintro ⟨s,h,j,k⟩
    grind
  · intro h
    exact ⟨¬n,False,by grind⟩

/-- 两个次日决策可各自选取反应与量，但必须用同一套校读。 -/
theorem no_casewise (a b : Rat) (diff : a ≠ b) :
    (∃ n z, Compatible b b (some true) (some true) (some false) n True True False z) ∧
    (∃ n z, Compatible a b (some true) (some true) (some false) n True True False z) ∧
    ¬∃ n z w, Compatible b b (some true) (some true) (some false) n True True False z ∧
      Compatible a b (some true) (some true) (some false) n True True False w := by
  refine ⟨⟨False,(reading_forced b b False).mpr (by simp)⟩,
    ⟨True,(reading_forced a b True).mpr (by simp [diff])⟩,?_⟩
  rintro ⟨n,z,w,h,k⟩
  exact ((reading_forced b b n).mp ⟨z,h⟩).mp (((reading_forced a b n).mp ⟨w,k⟩).mpr diff) rfl

/-- 同一读法对任意一批指定输入可用，恰须各输入同取“初量等于增量”的真值。 -/
theorem common_reading {I : Type} (a b : I → Rat) :
    (∃ n, ∀ i, ∃ z, Compatible (a i) (b i) (some true) (some true) (some false) n
      True True False z) ↔ ∀ i j, a i = b i → a j = b j := by
  simp only [reading_forced]
  constructor
  · rintro ⟨n,h⟩ i j hi
    exact Classical.byContradiction fun ne => ((h i).mp ((h j).mpr ne)) hi
  · intro h
    exact ⟨∀ i, a i ≠ b i,fun i => ⟨fun all => all i,fun ne j t => ne (h j i t)⟩⟩
end Jujube


/-- 不额外对齐决策时点。每剂统一记录下否，每次复察统一给出所要求的量。
    在三个本来都可用的出处之间，只改变对齐关系。 -/
def Project (a b : Rat) (s j c : Review) :=
  ∃ down : Dose → Prop, ∃ z : Review → Option Rat,
    (X20.nextSong (down s.dose) True → z s = some (a+b)) ∧
    (X20.nextJin (down j.dose) → z j = some (a+b)) ∧
    Guidance a True True (z c)

theorem aligned_iff (a b : Rat) (s j c : Review) :
    Project a b s j c ↔ (s = j ∧ j = c → a = b) := by
  constructor
  · rintro ⟨down,z,sh,jg,bc⟩ ⟨rfl,rfl⟩
    apply (double_iff a b).mp
    rw [← (bc trivial).1 trivial]
    by_cases h : down s.dose
    · exact sh ⟨h,trivial⟩
    exact jg h
  · intro h
    let z := fun u => if u = c then some (2*a) else some (a+b)
    refine ⟨fun _ => j = c,z,?_,?_,?_⟩
    · rintro ⟨t,_⟩
      by_cases u : s = c
      · simpa only [z,u,if_true] using (double_iff a b).mpr (h ⟨u.trans t.symm,t⟩)
      simp [z,u]
    · intro v
      change j ≠ c at v
      simp [z,v]
    · simp [Guidance,z]

def visit (n : Nat) (name : String) : Review :=
  ⟨⟨⟨⟨⟨0,0⟩,0⟩,n⟩,0,0,1,name⟩,⟨⟨⟨0,0⟩,0⟩,n+1⟩⟩

/-- 同人、同方、同制备记录且分别为次日，换一次施用可使冲突消失。 -/
theorem two_reviews (a b : Rat) (diff : a ≠ b) :
    ∃ s t, s.dose.name = "十枣汤" ∧ t.dose.name = s.dose.name ∧
      s.dose.preparation = t.dose.preparation ∧ s.dose.event.episode = t.dose.event.episode ∧
      s.dose.event.DayGap Event.occurrence s.revisit 1 ∧
      t.dose.event.DayGap Event.occurrence t.revisit 1 ∧
      s.revisit.Before Event.occurrence t.dose.event ∧
      ¬Project a b s s s ∧ Project a b s s t := by
  refine ⟨visit 0 "十枣汤",visit 2 "十枣汤",rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,by decide⟩,?_,?_⟩
  · simp [aligned_iff,diff]
  · rw [aligned_iff]
    exact fun h => ((by decide : visit 0 "十枣汤" ≠ visit 2 "十枣汤") h.2).elim

/-- 仅比较下否两值的可达性。两种解释保全整张本草表，且都给同一量的决定。
    记有“利水、穀道”不会因成分对接就迫使这次已下。 -/
theorem response_open (b : Rat) :
    ∃ m, BCCore.Fits BC346.allRows m ∧
      ∀ d : Bool, ∃ z, Compatible b b (some d) (some true) none False True False False z := by
  obtain ⟨m,h,_⟩ := BC.role_models False False
  refine ⟨m,h,fun d => ?_⟩
  rw [partial_iff]
  refine ⟨true,d = true,¬d = true,?_,?_,?_,?_⟩
  · simp [Completes]
  · exact (variant_projection _ _ _ _).mpr
      ⟨d,true,by simp [Completes],by simp [Completes],by simp [X20.nextSong],by simp [X20.nextJin]⟩
  · simp [Rule]
  · simp

section Cinnamon
open WBCore

/-- 原方两分支及吴氏方后语。初诊恶风寒、服后恶寒解、余证不解独立给出。 -/
theorem cinnamon_sources :
    SHMoreSteps.notes05B[0].requires = ["初服","汗出","病差"] ∧
    SHMoreSteps.notes05B[1].requires = ["初服","不汗"] ∧
    SHMoreSteps.notes05B[1].thenText = "更服依前法" ∧
    answers WB01B.paths[0] (WB01B.prior ++ ["余病不解"]) = ["银翘散"] ∧
    answers WB01B.paths[2] ["恶寒已解","止余温病"] = ["禁辛温改辛凉"] ∧
    answers WB01B.paths[2] ["恶寒已解"] = [] :=
  ⟨rfl,rfl,rfl,WB01B.deletion.1,by decide,by decide⟩

/-- 所问只及是否应续原方。建议改方与明禁原法分列。
    w 是服药后的汗，r 是病瘥。禁令在另一决定时不约束本次。 -/
def Cinnamon (s u : Review) (v : Response) (cite warm resolved residual strict : Prop) :=
  ∃ order : Review → Prop,
    (cite → v.sweat = some false → order s) ∧
    (Stop s.dose v → ¬order s) ∧
    (warm → resolved → (strict → residual) → ¬order u)

/-- 一份记录说汗出，另一份说本方不汗。仅当确认是同一服同一窗口时无法同立。 -/
theorem sweat_identity (s t : Review) :
    (∃ obs : Review → Prop, obs s ∧ ¬obs t) ↔ s ≠ t := by
  constructor
  · rintro ⟨_,h,no⟩ rfl
    exact no h
  · exact fun h => ⟨(· = s),rfl,Ne.symm h⟩

/-- 已在合法首次施用背景，保留吴氏所指煎服比例和两家停服条件。
    strict 开启时采用另明给“止余温病”的窄域。 -/
theorem cinnamon_iff (s u : Review) (v : Response)
    (name : s.dose.name = "桂枝汤") (first : s.dose.ordinal = 1)
    (cite warm resolved residual strict : Prop) (a b c : Rat) :
    (FormulaScale.method a b c ∧ Cinnamon s u v cite warm resolved residual strict) ↔
      (0 < c ∧ 3*a = 7*b ∧ b = 3*c) ∧
      ¬(cite ∧ v.sweat = some false ∧ s = u ∧ warm ∧ resolved ∧ (strict → residual)) := by
  rw [FormulaScale.method_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,k,_,h⟩ ⟨p,t,rfl,w,r,q⟩
    exact h w r q (k p t)
  · intro ok
    refine ⟨fun x => x = s ∧ cite ∧ v.sweat = some false,fun p t => ⟨rfl,p,t⟩,?_,?_⟩
    · intro stop
      rw [cinnamon_agreement _ name first _ _ _ rfl rfl] at stop
      simp [SH.stop] at stop
      simp [stop.1]
    · rintro w r q ⟨h,p,t⟩
      exact ok ⟨p,t,h.symm,w,r,q⟩

/-- 固定任意适用范围 D。若要无条件移入续服支，D 中必须排除哪一组合。
    其中任意一项撤去都可由上一定理构造决定。 -/
theorem cinnamon_domain (s : Review)
    (name : s.dose.name = "桂枝汤") (first : s.dose.ordinal = 1)
    (D : Response → Prop → Prop → Prop) (strict : Prop) :
    (∀ v a b, D v a b → Cinnamon s s v True True a b strict) ↔
    ∀ v a b, D v a b → v.sweat = some false → a → ¬(strict → b) := by
  have h (v a b) := cinnamon_iff s s v name first True True a b strict 7 3 1
  have firstMethod := FormulaScale.method_not_formula.1
  constructor
  · exact fun all v a b d no r k =>
      ((h v a b).mp ⟨firstMethod,all v a b d⟩).2 ⟨trivial,no,rfl,trivial,r,k⟩
  · intro all v a b d
    exact ((h v a b).mpr ⟨(FormulaScale.method_iff _ _ _).mp firstMethod,
      fun ⟨_,no,_,_,r,k⟩ => all v a b d no r k⟩).2

/-- 同一决定、同一不汗读数。方法本身相容，加入无例外续服才失败。
    换成未知汗时不能启动不汗支。 -/
theorem warm_release :
    let s := visit 0 "桂枝汤"
    let t := visit 2 "桂枝汤"
    let v : Response := ⟨none,some false,some false⟩
    FormulaScale.method 7 3 1 ∧
    ¬Cinnamon s s v True True True True True ∧
    Cinnamon s s v False True True True True ∧
    Cinnamon s t v True True True True True ∧
    Cinnamon s s v True True True False True ∧
    ¬Cinnamon s s v True True True False False ∧
    Cinnamon s s {v with sweat := none} True True True True True := by
  have key (u v c r b) := cinnamon_iff (visit 0 "桂枝汤") u v rfl rfl c True True r b 7 3 1
  have eq (u v c r b) : Cinnamon (visit 0 "桂枝汤") u v c True True r b ↔
      ¬(c ∧ v.sweat = some false ∧ visit 0 "桂枝汤" = u ∧ (b → r)) := by
    have h := (FormulaScale.method_iff _ _ _).mp FormulaScale.method_not_formula.1
    have f := key u v c r b
    have q := FormulaScale.method_not_formula.1
    grind
  have h : visit 0 "桂枝汤" ≠ visit 2 "桂枝汤" := by decide
  simp [eq,h,FormulaScale.method_not_formula.1]
end Cinnamon

section Pinellia

/-- 甘遂半夏汤采用或移去第四味。只认本方本位“炙”所系之甘草。 -/
def pairAt (keep : Bool) (a b : String) :=
  (a,b) ∈ Materia.hits "甘草" "炙甘草" (if keep then Materia.half else Materia.half.erase "甘草")

theorem pairAt_iff (k : Bool) (a b : String) :
    pairAt k a b ↔ k ∧ a = "炙甘草" ∧ b = "甘遂" := by
  have h : Materia.hits "甘草" "炙甘草" (if k then Materia.half else Materia.half.erase "甘草")
      = if k then [("炙甘草","甘遂")] else [] := by cases k <;> decide
  unfold pairAt
  rw [h]
  cases k <;> simp

/-- 两端材料已分别给定禁配对应。把本方读作最终许可。 -/
def Permit (k : Bool) (L R : String → Prop) :=
  ∃ p, Materia.Admits (fun _ : Unit => True) (fun _ => pairAt k) L R p

theorem permit_iff (k : Bool) (L R : String → Prop) :
    Permit k L R ↔ ¬(k ∧ L "炙甘草" ∧ R "甘遂") := by
  unfold Permit
  rw [Materia.joint_iff]
  simp [Materia.Compatible,Materia.Obstacle,pairAt_iff]
  grind

/-- x 指调和汁的蜜另计一味，h 是吴氏炼蜜的计味值。
    before 只计“右”以前的主列。across 试设两种用蜜同计。 -/
def Counted (before across : Prop) (h k x : Bool) (L R : String → Prop) :=
  3 + k.toNat + x.toNat = 4 ∧ (before → x = false) ∧ (across → x = h) ∧ Permit k L R

theorem counted_iff (before across : Prop) (h : Bool) (L R : String → Prop) :
    (∃ k x, Counted before across h k x L R) ↔
      ¬(before ∧ L "炙甘草" ∧ R "甘遂") ∧
      (across → before → h = false) ∧
      (across → L "炙甘草" → R "甘遂" → h = true) := by
  cases h <;> simp [Bool.exists_bool,Counted,permit_iff] <;> grind

/-- p、b 为原来的跨方醋、蜜同计开关。现在还须共用甘遂半夏汤的蜜位。
    第十读法只取 1 或 2。 -/
def Binding (p b before across : Prop) (code : Nat) (L R : String → Prop) :=
  ∃ v h u j k x, Readings.Counting p b v h u j ∧ code = 2*v.toNat + h.toNat ∧
    Counted before across h k x L R

theorem binding_iff (p b before across : Prop) (code : Nat) (L R : String → Prop) :
    Binding p b before across code L R ↔
      ¬(before ∧ L "炙甘草" ∧ R "甘遂") ∧
      ((code = 1 ∧ ¬b ∧ ¬(across ∧ before)) ∨
       (code = 2 ∧ ¬p ∧ ¬(across ∧ L "炙甘草" ∧ R "甘遂"))) := by
  have h (v h : Bool) :
      (∃ u j k x, Readings.Counting p b v h u j ∧ code = 2*v.toNat + h.toNat ∧
        Counted before across h k x L R) ↔
      (∃ u j, Readings.Counting p b v h u j) ∧ code = 2*v.toNat + h.toNat ∧
        (∃ k x, Counted before across h k x L R) := by
    constructor
    · exact fun ⟨u,j,k,x,t,e,f⟩ => ⟨⟨u,j,t⟩,e,k,x,f⟩
    · exact fun ⟨⟨u,j,t⟩,e,⟨k,x,f⟩⟩ => ⟨u,j,k,x,t,e,f⟩
  unfold Binding
  simp only [h,Readings.counting_fibre,counted_iff]
  simp [Bool.exists_bool]
  grind

theorem counting_contrast (L R : String → Prop) (left : L "炙甘草") (right : R "甘遂") :
    (∀ c, ¬Binding False False True False c L R) ∧
    (∀ c, Binding False False False True c L R ↔ c = 1) ∧
    (∀ c, ¬Binding False True False True c L R) ∧
    (∀ c, Binding False False True True c (fun _ => False) R ↔ c = 2) := by
  simp [binding_iff,left,right]
end Pinellia

/-- 同时强取本草的两种转用。甘遂同指作为共同前提保留，
    相反适用与“用毒药治病”的适用分别判定，任何一项都不能代替另一项。
    两方各处在自己的证候范围，禁止论域不互相移用。 -/
def Both (a b : Rat) (sameName applies opposed baked before across : Prop) (code : Nat) :=
  (∃ d z, Common a b (True ∧ X20.nextSong d True) (True ∧ X20.nextJin d)
    True (sameName ∧ applies) False False z) ∧
  Binding False False before across code
    (fun x => x = "炙甘草" ∧ baked) (fun y => y = "甘遂" ∧ sameName ∧ opposed)

theorem two_formulas (a b : Rat) (sameName applies opposed baked before across : Prop)
    (code : Nat) :
    Both a b sameName applies opposed baked before across code ↔
      (sameName → applies → a = b) ∧
      ¬(before ∧ sameName ∧ opposed ∧ baked) ∧
      ((code = 1 ∧ ¬(across ∧ before)) ∨
       (code = 2 ∧ ¬(across ∧ sameName ∧ opposed ∧ baked))) := by
  unfold Both
  rw [triple_iff,binding_iff]
  grind

/-- 放开计味改读，合并两种用蜜的开关也可撤。若甘遂同指，
    两条限制来自不同的出处，既不能互相挽救，也不能互相推定。 -/
theorem two_obstacles (a b : Rat) (applies opposed baked before across : Prop) :
    (∃ code, Both a b True applies opposed baked before across code) ↔
      (applies → a = b) ∧ ¬(before ∧ opposed ∧ baked) := by
  simp only [two_formulas]
  constructor
  · rintro ⟨_,h⟩
    grind
  · intro h
    by_cases k : before
    · exact ⟨2,by grind⟩
    exact ⟨1,by grind⟩

end MedicalHarness.Unified.PrescriptionSynthesis
