import MedicalHarness.Unified.Core
import MedicalHarness.Studies.LS04
import MedicalHarness.Studies.LSMorePartE
import MedicalHarness.Studies.NJ22
import MedicalHarness.Studies.NJ30
import MedicalHarness.Studies.NJ36
import MedicalHarness.Studies.NJ42
import MedicalHarness.Studies.NJ62
import MedicalHarness.Studies.SW08

/-! 命门的所指和三焦的形与用。用原表的读数检验新加的同指、分说及转用条件。
    本题的“形”指有本腑自己的形体。“属”专指三十九难所计的正配。
    读法决定哪些条件生效。它在整组输入上固定，不得逐人选择。 -/
namespace MedicalHarness.Unified.BodyFunction
open MedicalHarness.Studies NJCore

/-! 同数、同字和同用分别检验。 -/

/-- 《五藏别论》“此五者”的原列序，保留同篇后文另说的“六府”。 -/
def transmitting := ["胃","大肠","小肠","三焦","膀胱"]

theorem old_counts :
    (NJ36.viscera.length, NJ36.broadFu.length) = (5,6) ∧
    (NJ36.laterZang.length, NJ36.related.length) = (6,5) ∧
    (NJ36.viscera.length + NJ36.broadFu.length + 1) = (NJ22.loopPath.take 12).length ∧
    (["肾","命门"].count "肾") = 1 ∧ (NJ42.weights 4).getLast? = some 17 := by
  exact ⟨NJ36.counted.2.1, NJ36.counted.2.2.1, by decide, NJ36.counted.1, by decide⟩

theorem fixed_count_impossible :
    ¬ ∃ z f : Nat, (z,f) = (5,6) ∧ (z,f) = (6,5) := by
  rintro ⟨z,f,h,k⟩
  exact NJ36.fixed z f h k

/-- 依三十五难明列的归属，对三十九难的正配名单逐一回查。 -/
theorem different_fives :
    (NJ36.viscera.zip NJ36.related).all
      (fun z => (applyTable NJ30.offices [z.2]).contains z.1) = true ∧
    NJ36.related.length = transmitting.length ∧
    NJ36.related.filter (fun f => transmitting.contains f) = ["小肠","胃","大肠","膀胱"] ∧
    NJ36.related.filter (fun f => !transmitting.contains f) = ["胆"] ∧
    transmitting.filter (fun f => !NJ36.related.contains f) = ["三焦"] ∧
    (⟨.kind,"奇恒之府"⟩ : SWCore.Fact) ∈ SWCore.run SW08.rules [⟨.subject,"胆"⟩] := by
  decide

theorem no_count_decoder :
    ¬ ∃ f : Nat → String → Prop, ∀ l ∈ [NJ36.related, transmitting],
      ∀ z, f l.length z ↔ z ∈ l := by
  rintro ⟨f,h⟩
  have same := (Core.predicate (fun l => l ∈ [NJ36.related,transmitting])
    List.length (fun l => "胆" ∈ l)).mp ⟨fun n => f n "胆",fun l hl => h l hl "胆"⟩
  have e := same NJ36.related transmitting (by simp) (by simp) different_fives.2.1
  exact (by decide : "胆" ∉ transmitting) (e.mp (by decide : "胆" ∈ NJ36.related))

theorem named_sites :
    ("太陽","至陰","命門","開") ∈ LS04.links ∧
    applyTable NJ36.sides ["左"] = ["肾"] ∧
    applyTable NJ36.sides ["右"] = ["命门","诸神精之所舍","原气所系"] ∧
    applyTable NJ36.sides ["右","男"] = ["命门","诸神精之所舍","原气所系","藏精"] ∧
    applyTable NJ36.sides ["右","女"] = ["命门","诸神精之所舍","原气所系","系胞"] ∧
    applyTable NJ36.paired ["命门"] = ["精神之所舍","气与肾通"] ∧
    applyTable NJ36.paired ["命门","女子"] = ["精神之所舍","气与肾通","系胞"] := by
  exact ⟨by decide, NJ36.sides_cases.1, NJ36.sides_cases.2.1,
    NJ36.sides_cases.2.2.1, NJ36.sides_cases.2.2.2, by decide, by decide⟩

variable {X : Type}

/-- 两个语境的指定位置都能保留。当且仅当位置相同，才可只留一个所指。 -/
theorem single_site_iff (a b : X) :
    (∃ atName : X, atName = a ∧ atName = b) ↔ a = b := by
  exact ⟨fun ⟨_,h,k⟩ => h.symm.trans k, fun e => ⟨a,rfl,e⟩⟩

theorem location_conflicts :
    (∃ root renal : String, root = "目" ∧ renal = "右肾" ∧ root ≠ renal) ∧
    (¬ ∃ x : String, x = "目" ∧ x = "右肾") ∧
    (¬ ∃ x : String, x = "右肾" ∧ x = "两肾中") ∧
    (¬ ∃ x : String, x = "右肾" ∧ x = "子宫之下的门") := by
  refine ⟨⟨"目","右肾",rfl,rfl,by decide⟩,?_,?_,?_⟩ <;>
    rw [single_site_iff] <;> decide

/-- 只比较两条带条件的功用。可替换的承载位置不能从问句中读出。 -/
def duty (facts : Terms) (q : String) :=
  q ∈ ["藏精","系胞"] ∧ q ∈ applyTable NJ36.paired ("命门" :: facts)

def located (site x : X) (facts : Terms) (q : String) :=
  x = site ∧ duty facts q

theorem duties_without_location (site : X) (facts : Terms) (q : String) :
    (∃ x, located site x facts q) ↔ duty facts q :=
  ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨site,rfl,h⟩⟩

theorem function_not_site {a b : X} (apart : a ≠ b) :
    (∀ f q, (∃ x, located a x f q) ↔ ∃ x, located b x f q) ∧
    (located a a ["男子"] "藏精" ∧ ¬ located b a ["男子"] "藏精") ∧
    (located b b ["女子"] "系胞" ∧ ¬ located a b ["女子"] "系胞") ∧
    ¬ duty [] "藏精" ∧ ¬ duty [] "系胞" := by
  refine ⟨fun f q => (duties_without_location a f q).trans
    (duties_without_location b f q).symm, ⟨⟨rfl,?_⟩,fun h => apart h.1⟩,
    ⟨⟨rfl,?_⟩,fun h => apart h.1.symm⟩,?_,?_⟩ <;> unfold duty <;> decide

theorem no_site_decoder {a b : X} (apart : a ≠ b) :
    ¬ ∃ f : (Terms → String → Prop) → X, ∀ s ∈ [a,b],
      f (fun obs q => ∃ x, located s x obs q) = s := by
  rintro ⟨f,h⟩
  let visible := fun s : X => fun obs q => ∃ x, located s x obs q
  letI : Nonempty X := ⟨a⟩
  have same := (Core.recover_iff (fun s => s ∈ [a,b]) visible id).mp ⟨f,h⟩
  exact apart (same a b (by simp) (by simp)
    (funext fun t => funext fun q => propext ((function_not_site apart).1 t q)))

/-! 观察条件和功能。厚、薄取原表，另四条照《本藏》同段续列。 -/

def skinRows : Table :=
  ((LSMore.viscera.filter fun c => c.line == 2594).map fun c =>
    (c.full, [(c.result.2.drop 4).toString])) ++
  [(["疏腠理"], ["缓"]), (["皮急","无毫毛"], ["急"]),
   (["毫毛美","毫毛粗"], ["直"]), (["稀毫毛"], ["结"])]

def reports (p : Terms) := applyTable skinRows p
def samples (p : Terms) := p ∈ skinRows.map Prod.fst
def thickness (k : String) := k = "厚" ∨ k = "薄"
def triggered (D : Terms → Prop) := ∃ p k, D p ∧ k ∈ reports p ∧ thickness k

set_option maxRecDepth 4096 in
theorem all_conditions :
    skinRows.take 2 = [(["皮厚","密理"],["厚"]),(["皮薄","粗理"],["薄"])] ∧
    (skinRows.map Prod.fst).Nodup ∧
    skinRows.map (fun r => reports r.1) = [["厚"],["薄"],["缓"],["急"],["直"],["结"]] ∧
    (skinRows.all (fun r => r.1.all (fun c => (reports (r.1.erase c)).isEmpty))) = true ∧
    ("形态","三焦膀胱厚") ∈ LSMore.answers LSMore.viscera ["密理","皮厚"] ∧
    ("形态","三焦膀胱薄") ∈ LSMore.answers LSMore.viscera ["粗理","皮薄"] ∧
    ("外应","腠理毫毛") ∈ LSMore.answers LSMore.viscera ["肾合三焦膀胱"] := by
  decide

theorem examples_trigger : triggered samples := by
  refine ⟨["皮厚","密理"], "厚", ?_, by decide, Or.inl rfl⟩
  unfold samples
  decide

def nDuties := ((applyTable NJ36.six ["三焦"]).take 2) ++ applyTable NJ62.sources ["三焦之职"]
def swDuties (name : String) :=
  ((SWCore.run SW08.rules [⟨.subject,name⟩]).filter fun q =>
    decide (q.axis = .function)).map (·.label)

theorem duties_checked :
    applyTable NJ36.six ["三焦"] = ["原气之别","主持诸气","有名无形","手少阳","外腑"] ∧
    applyTable NJ36.paired ["三焦"] = ["是腑","不属五脏"] ∧
    "原气别使" ∈ nDuties ∧ "主持诸气" ∈ nDuties ∧
    swDuties "三焦" = ["水道出"] ∧ swDuties "膀胱" = ["津液藏"] ∧
    "主内不出" ∈ applyTable NJ30.burners ["上焦"] ∧
    "主腐熟水谷" ∈ applyTable NJ30.burners ["中焦"] ∧
    "主出不内" ∈ applyTable NJ30.burners ["下焦"] := by
  exact ⟨NJ36.six_cases, NJ36.paired_cases.2, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-! 两组可替换前提共用同一个同指选择。分别问有无本腑特形、是否正配于五脏。
    block 采用《难经》对该项的否定，each 将《本藏》合称中的说法落实到三焦，
    bridge 分别把厚薄转成有形，把肾合转成正配。 -/

structure Gate where
  block : Bool
  each : Bool
  bridge : Bool
  deriving DecidableEq

structure Reading where
  same : Bool
  shape : Gate
  pairing : Gate
  deriving DecidableEq

/-- 三个称谓所指的局部对象。n 对应《难经》，l 对应《本藏》，b 对应膀胱。
    覆盖只限其所指的像，不限制全部人体对象的个数。 -/
structure Places (A : Type) where
  n : A
  l : A
  b : A
  nb : n ≠ b
  lb : l ≠ b
  used : ∀ x, x = n ∨ x = l ∨ x = b

theorem placement (same : Bool) :
    ∃ A : Type, ∃ c : Places A, c.n = c.l ↔ same = true := by
  cases same
  · exact ⟨Fin 3, ⟨0,1,2,by decide,by decide, by decide⟩, by decide⟩
  · exact ⟨Bool, ⟨false,false,true,by decide,by decide,by decide⟩, by decide⟩

structure Model (A : Type) extends Places A where
  acts : A → String → Prop
  sign : A → Terms → String → Prop
  form : A → Prop
  /-- 所议观察下气化是否容易直接看清，未加入现代测量结论。 -/
  qiPlain : A → Prop
  joinsKidney : A → Prop
  paired : A → Prop

/-- 观察条件从外候到合称判断，再问承载者。保留所有正向要求，未给的性质可自由补全。
    《灵兰秘典论》水道之职在本试验中接到《本藏》所称三焦，津液藏接到膀胱。 -/
structure Fits {A : Type} (r : Reading) (D : Terms → Prop) (m : Model A) : Prop where
  link : m.n = m.l ↔ r.same = true
  original : ∀ q ∈ nDuties, m.acts m.n q
  water : ∀ q ∈ swDuties "三焦", m.acts m.l q
  store : ∀ q ∈ swDuties "膀胱", m.acts m.b q
  bladder : m.form m.b ∧ m.joinsKidney m.b ∧ m.paired m.b
  noForm : r.shape.block → ¬ m.form m.n
  record : ∀ p k, D p → k ∈ reports p → m.sign m.b p k
  distribute : r.shape.each → ∀ p k, D p → k ∈ reports p → m.sign m.l p k
  hasForm : r.shape.bridge → ∀ x p k, D p → thickness k → m.sign x p k → m.form x
  noPair : r.pairing.block → ¬ m.paired m.n
  join : r.pairing.each → m.joinsKidney m.l
  belong : r.pairing.bridge → ∀ x, m.joinsKidney x → m.paired x

/-- 每个所指都有原表可核的功用。无特形不允许把对象删掉。 -/
theorem no_idle_role {r D} {m : Model X} (h : Fits r D m) :
    Nonempty X ∧ (∃ a b : X, a ≠ b) ∧
    (∀ x, m.acts x "主持诸气" ∨ m.acts x "水道出" ∨ m.acts x "津液藏") ∧
    (r.same = false → ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  refine ⟨⟨m.n⟩, ⟨m.n,m.b,m.nb⟩, ?_, ?_⟩
  · intro x
    rcases m.used x with e|e|e
    · exact e.symm ▸ Or.inl (h.original "主持诸气" (by decide))
    · exact e.symm ▸ Or.inr (Or.inl (h.water "水道出" (by decide)))
    · exact e.symm ▸ Or.inr (Or.inr (h.store "津液藏" (by decide)))
  · intro no
    exact ⟨m.n,m.l,m.b,fun e => Bool.noConfusion (no.symm.trans (h.link.mp e)),m.nb,m.lb⟩

/-- 这两项条件适用于任意模型。下界由独立的正面证据给出，上界由同指下的否定给出。 -/
def interval (same : Bool) (g : Gate) (active answer : Prop) :=
  (same = true → g.block = true → ¬ answer) ∧
  (g.each = true → g.bridge = true → active → answer)

theorem restrictions {r D} {m : Model X} (h : Fits r D m) :
    interval r.same r.shape (triggered D) (m.form m.l) ∧
    interval r.same r.pairing True (m.paired m.l) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro sn b yes
    exact h.noForm b ((h.link.mpr sn).symm ▸ yes)
  · rintro both rule ⟨p,k,hp,hk,t⟩
    exact h.hasForm rule _ _ _ hp t (h.distribute both p k hp hk)
  · intro sn b yes
    exact h.noPair b ((h.link.mpr sn).symm ▸ yes)
  · exact fun both rule _ => h.belong rule _ (h.join both)

/-- 只加各对象须承担的工作。S、P 为待核的两个答案，不能作为公共观察输入。 -/
def assemble (c : Places X) (r : Reading) (D : Terms → Prop) (S P : Prop) : Model X :=
  { toPlaces := c
    acts := fun x q => (x = c.n ∧ q ∈ nDuties) ∨ (x = c.l ∧ q ∈ swDuties "三焦") ∨
      (x = c.b ∧ q ∈ swDuties "膀胱")
    sign := fun x p k => (x = c.b ∨ (x = c.l ∧ r.shape.each = true)) ∧ D p ∧ k ∈ reports p
    form := fun x => x = c.b ∨ (x = c.l ∧ S)
    qiPlain := fun _ => False
    joinsKidney := fun x => x = c.b ∨ (x = c.l ∧ r.pairing.each = true)
    paired := fun x => x = c.b ∨ (x = c.l ∧ P) }

theorem realize {c : Places X} {r D S P}
    (same : c.n = c.l ↔ r.same = true)
    (s : interval r.same r.shape (triggered D) S)
    (p : interval r.same r.pairing True P) :
    Fits r D (assemble c r D S P) ∧
    ((assemble c r D S P).form c.l ↔ S) ∧
    ((assemble c r D S P).paired c.l ↔ P) := by
  refine ⟨?_,by simp [assemble,c.lb],by simp [assemble,c.lb]⟩
  constructor
  · exact same
  · exact fun _ h => Or.inl ⟨rfl,h⟩
  · exact fun _ h => Or.inr (Or.inl ⟨rfl,h⟩)
  · exact fun _ h => Or.inr (Or.inr ⟨rfl,h⟩)
  · exact ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  · rintro b (e|⟨e,h⟩)
    · exact c.nb e
    · exact s.1 (same.mp e) b h
  · exact fun _ _ v k => ⟨Or.inl rfl,v,k⟩
  · exact fun both _ _ v k => ⟨Or.inr ⟨rfl,both⟩,v,k⟩
  · rintro rule x obs k hobs t ⟨(e|⟨e,both⟩),_,hk⟩
    · exact Or.inl e
    · exact Or.inr ⟨e,s.2 both rule ⟨obs,k,hobs,hk,t⟩⟩
  · rintro b (e|⟨e,h⟩)
    · exact c.nb e
    · exact p.1 (same.mp e) b h
  · exact fun both => Or.inr ⟨rfl,both⟩
  · rintro rule x (e|⟨e,both⟩)
    · exact Or.inl e
    · exact Or.inr ⟨e,p.2 both rule trivial⟩

def possible (r : Reading) (D : Terms → Prop) (S P : Prop) :=
  ∃ X : Type, ∃ m : Model X, Fits r D m ∧ (m.form m.l ↔ S) ∧ (m.paired m.l ↔ P)

/-- 充要判据。整个观察域共用一组所指，同时实现两种回答。 -/
theorem answers_exact (r : Reading) (D : Terms → Prop) (S P : Prop) :
    possible r D S P ↔
      interval r.same r.shape (triggered D) S ∧ interval r.same r.pairing True P := by
  constructor
  · rintro ⟨_,m,h,a,b⟩
    rw [← propext a, ← propext b]
    exact restrictions h
  · rintro ⟨a,b⟩
    obtain ⟨X,c,e⟩ := placement r.same
    exact ⟨X,assemble c r D S P,realize e a b⟩

def hasModel (r : Reading) (D : Terms → Prop) := ∃ X : Type, ∃ m : Model X, Fits r D m

def allThree : Gate := ⟨true,true,true⟩
def collective : Gate := ⟨true,false,true⟩
def limited : Gate := ⟨false,true,true⟩
def separateRule : Gate := ⟨true,true,false⟩

theorem all_three_iff (g : Gate) :
    g = allThree ↔ g.block = true ∧ g.each = true ∧ g.bridge = true := by
  cases g
  simp [allThree]

/-- 任一组分说与转用所给出的下界本身就是最小可行答案。
    可另行禁止肯定，用于检验经脉强同位对正配的影响。 -/
theorem interval_exists (same : Bool) (g : Gate) (active forbid : Prop) :
    (∃ answer, interval same g active answer ∧ ¬(forbid ∧ answer)) ↔
      ¬(same = true ∧ g = allThree ∧ active) ∧
      ¬(forbid ∧ g.each = true ∧ g.bridge = true ∧ active) := by
  rw [all_three_iff]
  unfold interval
  constructor
  · rintro ⟨_,⟨a,b⟩,n⟩
    exact ⟨fun ⟨x,⟨y,u,v⟩,z⟩ => a x y (b u v z),
      fun ⟨x,u,v,z⟩ => n ⟨x,b u v z⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨g.each = true ∧ g.bridge = true ∧ active,
      ⟨fun x y ⟨u,v,z⟩ => a ⟨x,⟨y,u,v⟩,z⟩, fun u v z => ⟨u,v,z⟩⟩,b⟩

/-- 把答案作为变量消去。两个障碍分别存在，共用的同指前提只取一次。 -/
theorem consistency_iff (r : Reading) (D : Terms → Prop) :
    hasModel r D ↔
    ¬ (r.same = true ∧ r.shape = allThree ∧ triggered D) ∧
    ¬ (r.same = true ∧ r.pairing = allThree) := by
  have chosen : hasModel r D ↔ ∃ S P, possible r D S P :=
    ⟨fun ⟨X,m,h⟩ => ⟨_,_,X,m,h,Iff.rfl,Iff.rfl⟩,
      fun ⟨_,_,X,m,h,_⟩ => ⟨X,m,h⟩⟩
  rw [chosen]
  have one (g : Gate) (a : Prop) := interval_exists r.same g a False
  simp only [false_and,not_false_eq_true,and_true] at one
  simp only [answers_exact,exists_and_left,exists_and_right,one,and_true]

/-- 排除空域和未触发的假相容。保留全部六组外候时，共用同指下的强形体读法失效。
    逐撤同指、否定、分说、桥接和厚薄实例。只有最后一项更换输入域。 -/
theorem shape_obstruction :
    ¬ hasModel ⟨true,allThree,collective⟩ samples ∧
    hasModel ⟨false,allThree,collective⟩ samples ∧
    hasModel ⟨true,limited,collective⟩ samples ∧
    hasModel ⟨true,collective,collective⟩ samples ∧
    hasModel ⟨true,separateRule,collective⟩ samples ∧
    hasModel ⟨true,allThree,collective⟩ (fun _ => False) ∧
    hasModel ⟨true,allThree,collective⟩ (fun p => p = ["疏腠理"]) := by
  have empty : ¬ triggered (fun _ => False) := fun ⟨_,_,h,_⟩ => h
  have sparse : ¬ triggered (fun p => p = ["疏腠理"]) := by
    rintro ⟨_,k,rfl,h,t⟩
    rw [show reports ["疏腠理"] = ["缓"] by decide, List.mem_singleton] at h
    subst k
    exact (by unfold thickness; decide : ¬ thickness "缓") t
  simp [consistency_iff,examples_trigger,empty,sparse,allThree,collective,limited,separateRule]

/-- “肾合”能否推出“属五脏”是独立问题。删掉全部病人也不能消除这组矛盾。 -/
theorem pairing_obstruction (D : Terms → Prop) :
    ¬ hasModel ⟨true,collective,allThree⟩ D ∧
    hasModel ⟨false,collective,allThree⟩ D ∧
    hasModel ⟨true,collective,limited⟩ D ∧
    hasModel ⟨true,collective,collective⟩ D ∧
    hasModel ⟨true,collective,separateRule⟩ D := by
  simp [consistency_iff,allThree,collective,limited,separateRule]

/-- 两组都采取强读时，共同保留厚薄实例。
    撤去同指，两项同时可解。若保留同指，两边各须至少撤去一项。 -/
theorem simultaneous_repair (r : Reading) :
    hasModel r samples ↔ r.same = false ∨ (r.shape ≠ allThree ∧ r.pairing ≠ allThree) := by
  rw [consistency_iff]
  cases r.same <;> simp [examples_trigger]

def gates : List Gate :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => ⟨a,b,c⟩

theorem gate_coverage (g : Gate) : g ∈ gates := by
  rcases g with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def proper := gates.filter (fun g => decide (g ≠ allThree))
def options (same : Bool) := if same then proper else gates

theorem feasible_choices (r : Reading) :
    hasModel r samples ↔ r.shape ∈ options r.same ∧ r.pairing ∈ options r.same := by
  rw [simultaneous_repair]
  cases r.same <;> simp [options,proper,gate_coverage]

theorem counts_by_reading :
    gates.Nodup ∧ proper.Nodup ∧ gates.length = 8 ∧ proper.length = 7 ∧
    gates.length * gates.length + proper.length * proper.length = 113 ∧
    2 * gates.length * gates.length - 113 = 15 := by decide

/-! 合称、分说和所指。此投影保留合称下的全部功用和外候，保留膀胱本职，
    也保留“肾合三焦膀胱”合称；不在这些读数里藏入独立的形体或正配答案。 -/

structure Public where
  functions : String → Prop
  bladder : String → Prop
  descriptions : Terms → String → Prop
  kidney : Prop

def project (m : Model X) : Public :=
  ⟨fun q => m.acts m.n q ∨ m.acts m.l q, m.acts m.b,
    fun p k => m.sign m.l p k ∨ m.sign m.b p k,
    m.joinsKidney m.l ∨ m.joinsKidney m.b⟩

def common (D : Terms → Prop) : Public :=
  ⟨fun q => q ∈ nDuties ∨ q ∈ swDuties "三焦", fun q => q ∈ swDuties "膀胱",
    fun p k => D p ∧ k ∈ reports p, True⟩

theorem observation_preserved (c : Places X) (r : Reading) (D : Terms → Prop) (S P : Prop) :
    project (assemble c r D S P) = common D := by
  simp [project,common,assemble,c.nb,c.lb,c.nb.symm,c.lb.symm]
  constructor
  · funext q
    apply propext
    exact ⟨fun h => by
      rcases h with (a|⟨_,b⟩)|(⟨_,a⟩|b)
      · exact Or.inl a
      · exact Or.inr b
      · exact Or.inl a
      · exact Or.inr b,
      fun h => h.elim (fun a => Or.inl (Or.inl a)) (fun b => Or.inr (Or.inr b))⟩
  · funext p k
    exact propext ⟨fun h => h.elim And.right id, Or.inr⟩

/-- 强检验要求每个对象至少有一项功用能将其与其余对象区别开。
    只要求存在这种见证，不把专属功用写成古书通则。 -/
def separated (m : Model X) :=
  ∀ x, ∃ q, m.acts x q ∧ ∀ y, m.acts y q → y = x

theorem separation_witness (c : Places X) (r : Reading) (D : Terms → Prop) (S P : Prop) :
    separated (assemble c r D S P) := by
  have n : ∀ x, (assemble c r D S P).acts x "主持诸气" ↔ x = c.n := by
    simp [assemble,show "主持诸气" ∈ nDuties by decide,
      show "主持诸气" ∉ swDuties "三焦" by decide, show "主持诸气" ∉ swDuties "膀胱" by decide]
  have l : ∀ x, (assemble c r D S P).acts x "水道出" ↔ x = c.l := by
    simp [assemble,show "水道出" ∉ nDuties by decide,
      show "水道出" ∈ swDuties "三焦" by decide, show "水道出" ∉ swDuties "膀胱" by decide]
  have b : ∀ x, (assemble c r D S P).acts x "津液藏" ↔ x = c.b := by
    simp [assemble,show "津液藏" ∉ nDuties by decide,
      show "津液藏" ∉ swDuties "三焦" by decide, show "津液藏" ∈ swDuties "膀胱" by decide]
  intro x
  rcases c.used x with e|e|e
  · exact ⟨"主持诸气",(n _).mpr e,fun y hy => ((n y).mp hy).trans e.symm⟩
  · exact ⟨"水道出",(l _).mpr e,fun y hy => ((l y).mp hy).trans e.symm⟩
  · exact ⟨"津液藏",(b _).mpr e,fun y hy => ((b y).mp hy).trans e.symm⟩

/-- 只有正向功用约束时，把功用全置真也能过。用它不能证明对象可区分。 -/
theorem all_true_not_enough {r D} {m : Model X} (h : Fits r D m) :
    ∃ w : Model X, Fits r D w ∧ ¬ separated w := by
  let w := { m with acts := fun _ _ => True }
  have valid : Fits r D w :=
    { h with
      original := fun _ _ => trivial
      water := fun _ _ => trivial
      store := fun _ _ => trivial }
  refine ⟨w,valid,?_⟩
  intro bad
  obtain ⟨_,_,only⟩ := bad m.b
  exact m.nb (only m.n trivial)

/-- 双向。任何可实现的组合都能同时达到对象可区分、气化难直接观察和公共读数相同。
    后两项不随撤去无形前提而增减。 -/
theorem common_answers_exact (r : Reading) (D : Terms → Prop) (S P : Prop) :
    (∃ X : Type, ∃ m : Model X, Fits r D m ∧ separated m ∧ ¬m.qiPlain m.n ∧
      project m = common D ∧
      (m.form m.l ↔ S) ∧ (m.paired m.l ↔ P)) ↔ possible r D S P := by
  constructor
  · rintro ⟨X,m,h,_,_,_,a,b⟩
    exact ⟨X,m,h,a,b⟩
  · intro ok
    obtain ⟨s,p⟩ := (answers_exact r D S P).mp ok
    obtain ⟨X,c,e⟩ := placement r.same
    obtain ⟨f,u,v⟩ := realize e s p
    exact ⟨X,assemble c r D S P,f,separation_witness _ _ _ _ _,id,
      observation_preserved _ _ _ _ _,u,v⟩

/-- 三种文献启发的试读。配属读法另行给出，具体取舍见正文。 -/
def sun : Reading := ⟨true,collective,collective⟩
def ma : Reading := ⟨false,allThree,allThree⟩
def ye : Reading := ⟨true,limited,collective⟩

theorem three_readings (S P : Prop) :
    (possible sun samples S P ↔ ¬ S ∧ ¬ P) ∧
    (possible ma samples S P ↔ S ∧ P) ∧
    (possible ye samples S P ↔ S ∧ ¬ P) := by
  simp [answers_exact,interval,sun,ma,ye,collective,limited,allThree,examples_trigger]

theorem three_witnesses :
    possible sun samples False False ∧ possible ma samples True True ∧
    possible ye samples True False :=
  ⟨(three_readings _ _).1.mpr ⟨id,id⟩,
   (three_readings _ _).2.1.mpr ⟨trivial,trivial⟩,
   (three_readings _ _).2.2.mpr ⟨trivial,id⟩⟩

/-- 任意读法组上的恢复问题可先消去公共读数。每种可行回答都有同一公共见证，
    所以额外给出的资料必须独自分开目标不同的两行。反向可忽略公共读数。 -/
private theorem public_recovery {A : Type} (rs : List Reading) (D : Terms → Prop)
    (side : Reading → Prop → Prop → A) (goal : Prop → Prop → Prop) :
    (∃ f : Public → A → Prop, ∀ r ∈ rs, ∀ X : Type, ∀ m : Model X,
      Fits r D m → separated m → ¬m.qiPlain m.n →
        (f (project m) (side r (m.form m.l) (m.paired m.l)) ↔ goal (m.form m.l) (m.paired m.l))) ↔
    Core.Determines (fun z : Reading × Prop × Prop => z.1 ∈ rs ∧ possible z.1 D z.2.1 z.2.2)
      (fun z => side z.1 z.2.1 z.2.2) (fun z => goal z.2.1 z.2.2) := by
  rw [← Core.recover_iff]
  simp only [eq_iff_iff]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f (common D),?_⟩
    rintro ⟨r,s,p⟩ ⟨mem,ok⟩
    obtain ⟨X,m,v,sep,quiet,vis,hs,hp⟩ := (common_answers_exact r D s p).mpr ok
    simpa only [vis,propext hs,propext hp] using h r mem X m v sep quiet
  · rintro ⟨f,h⟩
    exact ⟨fun _ => f,fun r e X m v _ _ =>
      h (r,m.form m.l,m.paired m.l) ⟨e,X,m,v,Iff.rfl,Iff.rfl⟩⟩

/-- 即使告知所指是否分开，合称外候和功用仍不能区分孙式与叶式的形体判断。 -/
theorem no_shape_decoder :
    ¬ ∃ f : Public → Bool → Prop, ∀ r ∈ [sun,ye], ∀ X : Type, ∀ m : Model X,
      Fits r samples m → separated m → ¬ m.qiPlain m.n →
        (f (project m) r.same ↔ m.form m.l) := by
  intro h
  have same := (public_recovery [sun,ye] samples (fun r _ _ => r.same) (fun s _ => s)).mp h
  exact (same (ye,True,False) (sun,False,False)
    ⟨by simp,three_witnesses.2.2⟩ ⟨by simp,three_witnesses.1⟩ rfl).mp trivial

/-- 告知《本藏》所指有形，仍不足以由合称恢复正配。 -/
theorem no_pair_decoder :
    ¬ ∃ f : Public → Prop → Prop, ∀ r ∈ [ma,ye], ∀ X : Type, ∀ m : Model X,
      Fits r samples m → separated m → ¬ m.qiPlain m.n →
        (f (project m) (m.form m.l) ↔ m.paired m.l) := by
  intro h
  have same := (public_recovery [ma,ye] samples (fun _ s _ => s) (fun _ p => p)).mp h
  exact (same (ma,True,True) (ye,True,False)
    ⟨by simp,three_witnesses.2.1⟩ ⟨by simp,three_witnesses.2.2⟩ rfl).mp trivial

/-! 由同指增加的约束。与“水道出”及“主持诸气”同词的无关结论不能单独产生转用。 -/

/-- 对两处三焦的任意职能取必要条件。只保留本处的原有依据和同指后的另一处依据。
    最小见证排除其他必然来源，任意模型仍可有额外职能。 -/
private theorem duty_transfer {r D} (ok : hasModel r D) (atN : Bool) (q : String) :
    (∀ X : Type, ∀ m : Model X, Fits r D m → m.acts (if atN then m.n else m.l) q) ↔
      ((atN = true ∨ r.same = true) ∧ q ∈ nDuties) ∨
      ((atN = false ∨ r.same = true) ∧ q ∈ swDuties "三焦") := by
  constructor
  · intro force
    obtain ⟨X,m,h⟩ := ok
    obtain ⟨a,b⟩ := restrictions h
    have v := force X _ (realize (c := m.toPlaces) h.link a b).1
    cases atN <;> simpa [assemble,m.nb,m.lb,h.link,eq_comm (a := m.l) (b := m.n)] using v
  · rintro (⟨(e|e),k⟩|⟨(e|e),k⟩) _ m h
    · simpa [e] using h.original q k
    · simpa [h.link.mpr e] using h.original q k
    · simpa [e] using h.water q k
    · simpa [h.link.mpr e] using h.water q k

theorem water_transfer_iff {r D} (ok : hasModel r D) :
    (∀ X : Type, ∀ m : Model X, Fits r D m → m.acts m.n "水道出") ↔ r.same = true := by
  simpa [show "水道出" ∉ nDuties by decide,show "水道出" ∈ swDuties "三焦" by decide]
    using duty_transfer ok true "水道出"

theorem gas_transfer_iff {r D} (ok : hasModel r D) :
    (∀ X : Type, ∀ m : Model X, Fits r D m → m.acts m.l "主持诸气") ↔ r.same = true := by
  simpa [show "主持诸气" ∉ swDuties "三焦" by decide,show "主持诸气" ∈ nDuties by decide]
    using duty_transfer ok false "主持诸气"

/-! 取四种待答组合为列。判断支集相同的两种读法是否可以用一个编码。
    保留空行以识别矛盾。 -/

abbrev Answers := List (Bool × Bool)

def columns : Answers := [(false,false),(false,true),(true,false),(true,true)]

def permits (same : Bool) (g : Gate) (yes : Bool) :=
  if yes then !(same && g.block) else !(g.each && g.bridge)

theorem permits_iff (same : Bool) (g : Gate) (yes : Bool) :
    permits same g yes = true ↔ interval same g True (yes = true) := by
  rcases g with ⟨a,b,c⟩
  cases same <;> cases a <;> cases b <;> cases c <;> cases yes <;>
    simp [permits,interval]

def supports (r : Reading) (a : Bool × Bool) :=
  permits r.same r.shape a.1 && permits r.same r.pairing a.2

def row (r : Reading) := columns.filter (supports r)

theorem cell_iff (r : Reading) (s p : Bool) :
    (s,p) ∈ row r ↔ possible r samples (s = true) (p = true) := by
  have mem : (s,p) ∈ columns := by cases s <;> cases p <;> decide
  simp [row,mem,supports,permits_iff,answers_exact,examples_trigger]

def grid :=
  [false,true].flatMap fun same => gates.flatMap fun a => gates.map fun b =>
    Reading.mk same a b

def atlas := (grid.map row).eraseDups

theorem grid_coverage (r : Reading) : r ∈ grid := by
  rcases r with ⟨same,a,b⟩
  refine List.mem_flatMap.mpr ⟨same, ?_, List.mem_flatMap.mpr ⟨a,gate_coverage a,?_⟩⟩
  · cases same <;> decide
  · exact List.mem_map.mpr ⟨b,gate_coverage b,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem atlas_exact (a : Answers) : a ∈ atlas ↔ ∃ r, row r = a := by
  have both : atlas ⊆ grid.map row ∧ grid.map row ⊆ atlas := by decide
  rw [show a ∈ atlas ↔ a ∈ grid.map row from ⟨fun h => both.1 h,fun h => both.2 h⟩]
  simp [grid_coverage]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem atlas_counts :
    grid.Nodup ∧ grid.length = 128 ∧ (grid.filter (fun r => (row r).isEmpty)).length = 15 ∧
    atlas.length = 10 ∧ (atlas.filter (fun a => !a.isEmpty)).length = 9 ∧
    atlas.Nodup := by decide

/-- 任意编码恰能恢复所有可能回答，当且仅当不合并不同的行。
    因而十行各须有代表，直接按行编码可达到。 -/
theorem exact_summary (code : Reading → X) :
    (∃ read : X → Bool → Bool → Prop, ∀ r s p,
      read (code r) s p ↔ possible r samples (s = true) (p = true)) ↔
    (∀ r t, code r = code t → row r = row t) := by
  have criterion := Core.recover_iff (fun _ => True) code
    (fun r (s p : Bool) => possible r samples (s = true) (p = true))
  simp only [Core.Determines,true_implies,funext_iff,eq_iff_iff] at criterion
  rw [criterion]
  simp only [← cell_iff]
  constructor
  · intro h r t e
    apply List.filter_congr
    rintro ⟨s,p⟩ m
    have eq := h r t e s p
    simp only [row,List.mem_filter,m,true_and] at eq
    exact Bool.eq_iff_iff.mpr eq
  · intro h r t e s p
    rw [h r t e]

/-- 三焦读法并非群码。孙式回答与未分说、不同指的读法有交，但支集不同。 -/
def openReading : Reading := ⟨false,collective,collective⟩

theorem overlapping_rows :
    row sun = [(false,false)] ∧ row ma = [(true,true)] ∧ row ye = [(true,false)] ∧
    row openReading = columns ∧ (false,false) ∈ row sun ∧
    (false,false) ∈ row openReading ∧ row sun ≠ row openReading := by decide

theorem even_fixed_reading (S P : Prop) :
    ∃ X : Type, ∃ m : Model X, Fits openReading samples m ∧ separated m ∧ ¬ m.qiPlain m.n ∧
      project m = common samples ∧
      (m.form m.l ↔ S) ∧ (m.paired m.l ↔ P) := by
  rw [common_answers_exact,answers_exact]
  simp [openReading,interval,collective]

/-! 一套读法下，去掉对象名后仍能判断两个答案是否能自由组合。 -/

theorem rectangular {r D S P S' P'} (a : possible r D S P) (b : possible r D S' P') :
    possible r D S P' ∧ possible r D S' P := by
  rw [answers_exact] at a b
  exact ⟨(answers_exact _ _ _ _).mpr ⟨a.1,b.2⟩,(answers_exact _ _ _ _).mpr ⟨b.1,a.2⟩⟩

def selected (S P : Prop) := ∃ r ∈ [sun,ma,ye], possible r samples S P

/-- 这三种特定译法的并集不再是矩形。不能从两家各取一个答案当作联合见证。 -/
theorem selected_exact (S P : Prop) : selected S P ↔ (P → S) := by
  have h := three_readings S P
  simp only [selected,List.mem_cons,List.not_mem_nil,or_false,
    or_and_right,exists_or,exists_eq_left,h.1,h.2.1,h.2.2]
  by_cases s : S <;> by_cases p : P <;> simp [s,p]

theorem mixed_reading_counterexample :
    selected False False ∧ selected True True ∧ selected True False ∧
      ¬ selected False True ∧ possible openReading samples False True := by
  simp [selected_exact,answers_exact,interval,openReading,collective]

/-! 三十六难“一”“二”两种结语，以及三十四难藏精的主体。
    使用同一对位置，以不同的入数条件核算。这些结果不裁定传本。 -/

def positions := ["左","右"]
def renalCount (keep : String → Bool) := (positions.filter keep).length
def byName (s : String) := (applyTable NJ36.sides [s]).contains "肾"

theorem kidney_count_iff (keep : String → Bool) (left : keep "左" = true) :
    (renalCount keep = 1 ↔ keep "右" = false) ∧
    (renalCount keep = 2 ↔ keep "右" = true) := by
  unfold renalCount positions
  cases right : keep "右" <;> simp [left,right]

theorem kidney_readings :
    renalCount byName = 1 ∧ renalCount positions.contains = 2 ∧
    (∀ keep, renalCount keep = 1 → renalCount keep ≠ 2) ∧
    (∀ keep, keep "左" = true → renalCount keep = 2 →
      keep "右" ≠ byName "右") := by
  refine ⟨by decide,by decide,fun keep h => by rw [h]; decide,?_⟩
  intro keep h n
  rw [(kidney_count_iff keep h).2.mp n]
  decide

def storage (left right : X) (f : Terms) (align unique : Bool) :=
  ∃ holds : X → Prop,
    (align = true → "精" ∈ applyTable NJ30.features ["肾","所藏"] → holds left) ∧
    (duty f "藏精" → holds right) ∧
    (unique = true → ∀ x y, holds x → holds y → x = y)

/-- 张介宾问“则左肾将藏何物乎”。同一个“藏精”若只许一主，
    三十四难的肾限定为左，三十六难的男子命门限定为右，两者就须同处。 -/
theorem storage_iff (left right : X) (f : Terms) (align unique : Bool) :
    storage left right f align unique ↔
      (align = true → unique = true → duty f "藏精" → left = right) := by
  constructor
  · exact fun ⟨_,l,r,u⟩ a b d => u b _ _ (l a (by decide)) (r d)
  · intro h
    refine ⟨fun x => (x = left ∧ align = true) ∨ (x = right ∧ duty f "藏精"),
      fun a _ => Or.inl ⟨rfl,a⟩,fun d => Or.inr ⟨rfl,d⟩,?_⟩
    rintro u _ _ (⟨rfl,a⟩|⟨rfl,d⟩) (⟨rfl,b⟩|⟨rfl,e⟩)
    · rfl
    · exact h a u e
    · exact (h b u d).symm
    · rfl

theorem storage_boundary :
    ¬ storage "左" "右" ["男子"] true true ∧
    storage "左" "右" ["男子"] false true ∧
    storage "左" "右" ["男子"] true false ∧
    storage "左" "右" ["女子"] true true ∧
    storage "左" "右" [] true true ∧
    storage "合指" "合指" ["男子"] true true := by
  have male : duty ["男子"] "藏精" := by unfold duty; decide
  have female : ¬ duty ["女子"] "藏精" := by unfold duty; decide
  have noSex : ¬ duty [] "藏精" := by unfold duty; decide
  simp [storage_iff,male,female,noSex]

end MedicalHarness.Unified.BodyFunction
