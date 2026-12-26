import MedicalHarness.Studies.NJ04
import MedicalHarness.Studies.NJ08
import MedicalHarness.Studies.NJ16
import MedicalHarness.Studies.NJ19
import MedicalHarness.Studies.NJ22
import MedicalHarness.Studies.NJMore
import MedicalHarness.Studies.SWMore08
import MedicalHarness.Studies.SW19
import MedicalHarness.Studies.SW63
import MedicalHarness.Studies.SH01
import MedicalHarness.Studies.SH02
import MedicalHarness.Studies.LS10
import MedicalHarness.Studies.LS47
import MedicalHarness.Studies.LSMorePartG
import MedicalHarness.Studies.Passages

/-! 脉的取法、部位和病候。每一组只对明列的查询给反向投影。
    表中无结论不作为否定。见证指文本模型，不给临床校准赋值。 -/
namespace MedicalHarness.Unified.Multiplicity
open MedicalHarness.Studies MedicalHarness.Studies.NJCore

namespace Channels

/-! 人迎取 true，脉口取 false。一、二、三盛依次编号 0、1、2。
    躁取手只用于《终始》对举的细分试读。部号依次为上、中、下。 -/
abbrev Grade := Fin 3

def group (neck : Bool) (g : Grade) : String :=
  (if neck then ["少阳","太阳","阳明"] else ["厥阴","少阴","太阴"])[g.val]?.getD ""

def channel (neck : Bool) (g : Grade) (hand : Bool) : String :=
  if !neck && g == 0 && hand then "手心主"
  else (if hand then "手" else "足") ++ group neck g

def band (g : Grade) (hand : Bool) : Grade :=
  ⟨(3 - g.val + hand.toNat) % 3, Nat.mod_lt _ (by decide)⟩

def inBand (b : Grade) : Terms := (NJ16.sections[b.val]?.map Prod.snd).getD []

def grades : List Grade := [0,1,2]
def polarities := [true,false]
def twelve := polarities.flatMap fun n => grades.flatMap fun g =>
  [false,true].map fun h => (n,g,h)

def names := twelve.map fun (n,g,h) => channel n g h

def swReading (neck : Bool) (g : Grade) :=
  SWCore.run SWMore08.cyclesRules [⟨.site, if neck then "人迎" else "寸口"⟩,
    ⟨.degree, ["一盛","二盛","三盛"][g.val]?.getD ""⟩]

set_option maxHeartbeats 900000 in
/-- 六个粗名、十二个细名、十八难三组和二十三难全环分别核对。 -/
theorem source_tables :
    (∀ n g, swReading n g = [⟨.site,group n g⟩]) ∧
    names = ["足少阳","手少阳","足太阳","手太阳","足阳明","手阳明",
      "足厥阴","手心主","足少阴","手少阴","足太阴","手太阴"] ∧
    (LSMore.ending.drop 1 |>.take 2 |>.map fun r => (r.given,r.focus,r.result)) =
      [(["人迎一盛"],"躁",("病位",channel true 0 true)),
       (["脉口三盛"],"躁",("病位",channel false 2 true))] ∧
    names.Nodup ∧ names ⊆ NJ22.loopPath.take 12 ∧ NJ22.loopPath.take 12 ⊆ names ∧
    (NJ16.sections.take 3).map Prod.fst = [["上部"],["中部"],["下部"]] ∧
    (∀ n g h b, channel n g h ∈ inBand b ↔ b = band g h) := by decide

/-- 独立列举经脉篇十二条的盛端、序级和手足，按原次序核名。
    只比较等级，不由一盛推导任何实测倍数。 -/
def routes : List (Bool × Grade × Bool) :=
  [(false,2,true),(true,2,true),(true,2,false),(false,2,false),
   (false,1,true),(true,1,true),(true,1,false),(false,1,false),
   (false,0,true),(true,0,true),(true,0,false),(false,0,false)]

/-- 《禁服》取原字，保留手心主。原表的 fast 在该题指躁。 -/
theorem forbidden_text :
    (twelve.map fun (n,g,h) => LS47.pick n h (g.val + 1)) =
     ["足少陽","手少陽","足太陽","手太陽","足陽明","手陽明",
      "足厥陰","手心主","足少陰","手少陰","足太陰","手太陰"].map some ∧
    (∀ n h, LS47.pick n h 0 = none ∧ LS47.pick n h 4 = none) := by decide

theorem routes_exact :
    routes.map (fun (n,g,h) => channel n g h) = NJ22.loopPath.take 12 ∧
    LS10.channels.map (·.label) =
     ["肺手太阴","大肠手阳明","胃足阳明","脾足太阴","心手少阴","小肠手太阳",
      "膀胱足太阳","肾足少阴","心主手厥阴心包络","三焦手少阳","胆足少阳","肝足厥阴"] ∧
    routes.Nodup ∧ (∀ n g h, (n,g,h) ∈ routes) := by decide

theorem distinguish :
    (∀ n g h n' g' h', channel n g h = channel n' g' h' ↔ n = n' ∧ g = g' ∧ h = h') ∧
    (∀ g h h', band g h = band g h' ↔ h = h') ∧
    (∀ h g g', band g h = band g' h ↔ g = g') ∧
    (∀ b h, ∃ g, band g h = b) := by decide

/-- 精确拼合只要求各表明列的对应。局部资料可全部反向嵌入同一生成式。 -/
def Local (n : Bool) (g : Grade) (h : Bool) (coarse fine : String) (b : Grade) :=
  swReading n g = [⟨.site,coarse⟩] ∧ fine = channel n g h ∧ fine ∈ inBand b

theorem joint_iff (n : Bool) (g : Grade) (h : Bool) (c f : String) (b : Grade) :
    Local n g h c f b ↔ c = group n g ∧ f = channel n g h ∧ b = band g h := by
  have src := source_tables.2.2.2.2.2.2.2
  simp only [Local,source_tables.1 n g,List.cons.injEq,SWCore.Fact.mk.injEq,true_and,and_true]
  constructor
  · rintro ⟨e,rfl,t⟩
    exact ⟨e.symm,rfl,(src _ _ _ _).mp t⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,(src _ _ _ _).mpr rfl⟩

theorem onto_each :
    (∀ n g h, Local n g h (group n g) (channel n g h) (band g h)) ∧
    (∀ b f, f ∈ inBand b → ∃ n g h, Local n g h (group n g) f b) := by
  constructor
  · exact fun n g h => (joint_iff ..).2 ⟨rfl,rfl,rfl⟩
  · have cover : ∀ b, ∀ f ∈ inBand b, ∃ n g h, f = channel n g h ∧ b = band g h := by
      decide
    intro b f hf
    obtain ⟨n,g,h,eq,hb⟩ := cover b f hf
    exact ⟨n,g,h,(joint_iff ..).2 ⟨rfl,eq,hb⟩⟩

/-- 每一类证据为是否保留这一列。给出全部包含极小组的充要判据。 -/
def Enough (site degree agitation position : Prop) :=
  ∀ (n : Bool) (g : Grade) (h n' : Bool) (g' : Grade) (h' : Bool),
    (site → n = n') → (degree → g = g') → (agitation → h = h') →
    (position → band g h = band g' h') → channel n g h = channel n' g' h'

theorem all_minimal (s d a p : Prop) :
    Enough s d a p ↔ s ∧ ((d ∧ a) ∨ (d ∧ p) ∨ (a ∧ p)) := by
  constructor
  · intro e
    have site : s := by
      apply Classical.byContradiction
      intro ns
      exact (by decide : channel true 0 true ≠ channel false 0 true)
        (e _ _ _ _ _ _ (fun x => (ns x).elim) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    have da : d ∨ a := by
      apply Classical.byContradiction
      intro neg
      exact (by decide : channel true 0 false ≠ channel true 1 true)
        (e _ _ _ _ _ _ (fun _ => rfl) (fun x => (neg (.inl x)).elim)
          (fun x => (neg (.inr x)).elim) (fun _ => rfl))
    have dp : d ∨ p := by
      apply Classical.byContradiction
      intro neg
      exact (by decide : channel true 0 false ≠ channel true 1 false)
        (e _ _ _ _ _ _ (fun _ => rfl) (fun x => (neg (.inl x)).elim)
          (fun _ => rfl) (fun x => (neg (.inr x)).elim))
    have ap : a ∨ p := by
      apply Classical.byContradiction
      intro neg
      exact (by decide : channel true 0 false ≠ channel true 0 true)
        (e _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (neg (.inl x)).elim)
          (fun x => (neg (.inr x)).elim))
    grind
  · rintro ⟨hs,hab⟩ n g h n' g' h' sn dg ah pb
    apply (distinguish.1 ..).2
    refine ⟨sn hs,?_⟩
    rcases hab with ⟨hd,ha⟩ | ⟨hd,hp⟩ | ⟨ha,hp⟩
    · exact ⟨dg hd,ah ha⟩
    · have same := dg hd
      subst g'
      exact ⟨rfl,(distinguish.2.1 ..).mp (pb hp)⟩
    · have same := ah ha
      subst h'
      exact ⟨(distinguish.2.2.1 ..).mp (pb hp),rfl⟩

/-- 只保留六个粗名时，任何重建十二个细名的中介都至少需两个值。
    不保留躁而另有部位时，两种手足可由部位区分。 -/
theorem bit_required {H : Type} (code : Bool → Grade → Bool → H)
    (decode : Bool → Grade → H → String)
    (exactly : ∀ n g h, decode n g (code n g h) = channel n g h) (n : Bool) (g : Grade) :
    code n g true ≠ code n g false := by
  intro e
  have eq := (exactly n g true).symm.trans ((congrArg (decode n g) e).trans (exactly n g false))
  exact (by decide : true ≠ false) ((distinguish.1 ..).mp eq).2.2

theorem bit_attained :
    (∀ n g h, channel n g (decide (band g h = band g true)) = channel n g h) ∧
    (∀ g, ∃ b, ∀ h, band g h ≠ b) ∧
    (∀ g h, ∃ b, b ≠ band g h ∧ (∃ h', band g h' = b) ∧ (∃ g', band g' h = b)) := by
  decide

/-- 脉口二盛时，两条“心痛”分列手少阴是动与足少阴所生病。
    并查手心主，不把相近的“心脇痛”等拆成同一个症状。 -/
def heartTokens := (routes.zip LS10.channels).filterMap fun (r,c) =>
  let moving := c.moving == "嗌乾，心痛，渴而欲飲，是為臂厥。"
  let generated := c.generated == "口熱，舌乾，咽腫，上氣，嗌乾及痛，煩心，心痛，黃疸，腸澼，脊股內後廉痛，痿厥，嗜臥，足下熱而痛" ||
    c.generated == "煩心，心痛，掌中熱"
  if moving || generated then some (r,moving,generated,c.source) else none

set_option maxRecDepth 4000 in
theorem two_roles :
    heartTokens = [((false,1,true),true,false,"心"),
      ((false,1,false),false,true,"腎"),((false,0,true),false,true,"脈")] ∧
    band 1 true = 0 ∧ band 1 false = 2 ∧
    applyTable NJ22.order ["邪在气"] = ["是动"] ∧
    applyTable NJ22.order ["邪在血"] = ["所生病"] ∧
    applyTable NJ22.order ["气留不行","血壅不濡"] =
      ["气先病","血后病","先是动后所生病"] ∧
    applyTable NJ22.order ["心痛"] = [] := by decide


/-- 弱读保留裸句的足支，并在躁时另给手支。严读把两句当作对举。
    两读都不把未记作明否。本式中的躁是补全后的值。 -/
def Branch (strict restless hand : Bool) : Bool :=
  if hand then restless else !strict || !restless

theorem alternative :
    (∀ a h, Branch true a h = true ↔ a = h) ∧
    Branch false true true ∧ Branch false true false ∧
    (∀ g b h h', b = band g h → b = band g h' → h = h') ∧
    (∀ r a, ∃ h, Branch r a h) := by decide

/-- 以经名对接两篇，额颊耳三处不改名为经。 -/
def stations := (SW19.rules.filter (fun r => r.line == 441 && r.gives.axis == .site)).map fun r =>
  (r.needs.map (·.label),r.gives.label)

theorem nine_positions :
    stations = [(["上部","天候"],"两额"),(["上部","地候"],"两颊"),
      (["上部","人候"],"耳前"),(["中部","天候"],"手太阴"),
      (["中部","地候"],"手阳明"),(["中部","人候"],"手少阴"),
      (["下部","天候"],"足厥阴"),(["下部","地候"],"足少阴"),(["下部","人候"],"足太阴")] ∧
    (stations.take 3).all (fun s => !names.contains s.2) ∧
    (stations.drop 3).map Prod.snd =
      [channel false 2 true, channel true 2 true, channel false 1 true,
       channel false 0 false, channel false 1 false,channel false 2 false] ∧
    NJ16.places = ["寸","关","尺"].flatMap (fun s => ["浮","中","沉"].map (fun d => [s,d])) := by
  decide

/-- 六个共有经名上，两种“部”的唯一共同粗化为常值。
    mid、low 分别是素问中、下部的读数。任意结果类型均成立。 -/
theorem common_trivial {A : Type} (val : Grade → A) (mid low : A)
    (mm : val (band 2 true) = mid) (ms : val (band 1 true) = mid)
    (ll : val (band 0 false) = low) (lm : val (band 2 false) = low) :
    mid = low ∧ ∀ b, val b = low := by
  have e : mid = low := ms.symm.trans ll
  refine ⟨e,?_⟩
  intro b
  have cases3 : ∀ x : Grade, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases3 b with h | h | h <;> subst b
  · exact ll
  · exact lm
  · exact mm.trans e

/-- 六处中手太阴、手阳明在两种分部上仍相撞。加阴阳即可全分。 -/
def six : List (Bool × Grade × Bool) :=
  [(false,2,true),(true,2,true),(false,1,true),(false,0,false),(false,1,false),(false,2,false)]

theorem residual :
    (six.map (fun (n,g,h) => channel n g h)) = (stations.drop 3).map Prod.snd ∧
    (six.map (fun (_,g,h) => (h,band g h))) =
      [(true,2),(true,2),(true,0),(false,0),(false,2),(false,1)] ∧
    (six.map (fun (n,g,h) => (h,band g h,n))).Nodup := by decide

end Channels

namespace Forms

/-! 输入键依次记录脏脉原称、形、程度。输出左为十难施受，右为灵枢整条病形。
    只取条内可支持的回答。none 表示该表在该键上没有条目。 -/
abbrev Pair := Option Terms × Option String

def nan := NJ08.changes.map fun r => ("心脉" :: r.1,r.2)
def ling := Passages.five.flatten.map fun c => (c.given ++ [c.focus],c.result.2)
def joined : List (Terms × Pair) :=
  (ling.map fun (k,v) => (k,nan.lookup k,some v)) ++
  ((nan.filter fun r => r.1.contains "沉").map fun (k,v) => (k,some v,none))

def left := joined.filterMap fun r => r.2.1.map (r.1,·)
def right := joined.filterMap fun r => r.2.2.map (r.1,·)
def both := joined.filter fun r => r.2.1.isSome && r.2.2.isSome

set_option maxRecDepth 4800 in
set_option maxHeartbeats 2500000 in
theorem table_projection :
    nan.length = 10 ∧ ling.length = 60 ∧ joined.length = 62 ∧
    (joined.map Prod.fst).Nodup ∧ left ⊆ nan ∧ nan ⊆ left ∧ right = ling ∧
    both.map Prod.fst = ["急","缓","大","涩"].flatMap (fun mark =>
      ["甚","微"].map fun amount => ["心脉",mark,amount]) := by decide

def fiber (y : String) := (ling.filter (fun r => r.2 == y)).map Prod.fst
def rest := (ling.filter (fun r => r.2 != "瘛疭" && r.2 != "消瘅")).map Prod.snd
def representatives := joined.filter fun r =>
  r.2.2 != some "消瘅" || r.1.head? == some "心脉"

set_option maxRecDepth 4800 in
set_option maxHeartbeats 2500000 in
theorem exact_fibers :
    fiber "瘛疭" = [["心脉","急","甚"],["脾脉","急","甚"]] ∧
    fiber "消瘅" = Passages.organNames.map (fun o => [o,"小","微"]) ∧
    rest.Nodup ∧ rest.length = 53 ∧
    representatives.length = 58 ∧ (representatives.map Prod.snd).Nodup ∧
    ((joined.filter (fun r => r.2.2 == some "消瘅")).map Prod.snd) =
      List.replicate 5 (none,some "消瘅") ∧
    (["心脉","小","微"],none,some "消瘅") ∈ representatives := by decide

theorem onto_left (k y : Terms) :
    (k,y) ∈ nan ↔ ∃ r ∈ joined, r.1 = k ∧ r.2.1 = some y := by
  have eq : (k,y) ∈ nan ↔ (k,y) ∈ left :=
    ⟨fun h => table_projection.2.2.2.2.2.1 h,fun h => table_projection.2.2.2.2.1 h⟩
  rw [eq]
  simp only [left,List.mem_filterMap]
  apply exists_congr
  rintro ⟨l,a,b⟩
  cases a <;> simp [and_comm]

theorem onto_right (k : Terms) (y : String) :
    (k,y) ∈ ling ↔ ∃ r ∈ joined, r.1 = k ∧ r.2.2 = some y := by
  rw [← table_projection.2.2.2.2.2.2.1]
  simp only [right,List.mem_filterMap]
  apply exists_congr
  rintro ⟨l,a,b⟩
  cases b <;> simp [and_comm]

/-- 任意压缩都得分开五十八个代表。达到界的表示仅在消瘅五键中略去脏名。 -/
theorem necessary {H : Type} (code : Terms → H) (decode : H → Pair)
    (faithful : ∀ r ∈ joined, decode (code r.1) = r.2) :
    (representatives.map (fun r => code r.1)).Nodup := by
  have a := exact_fibers.2.2.2.2.2.1
  have e : representatives.map Prod.snd =
      (representatives.map (fun r => code r.1)).map decode := by
    rw [List.map_map]
    exact List.map_congr_left fun r hr => (faithful r (List.mem_filter.mp hr).1).symm
  rw [e] at a
  exact a.of_map _ (fun _ _ ne eq => ne (congrArg decode eq))

theorem attainable (r : Terms × Pair) (mem : r ∈ joined) :
    ∃ s ∈ representatives, s.2 = r.2 := by
  by_cases h : r.2.2 = some "消瘅"
  · have hh : r.2 ∈ ((joined.filter (fun t => t.2.2 == some "消瘅")).map Prod.snd) :=
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr h⟩,rfl⟩
    rw [exact_fibers.2.2.2.2.2.2.1] at hh
    exact ⟨_,exact_fibers.2.2.2.2.2.2.2,((List.mem_replicate.mp hh).2).symm⟩
  · exact ⟨r,List.mem_filter.mpr ⟨mem,by simp [h]⟩,rfl⟩


/-- 次序按五难所列完整候法。末项不补菽数。 -/
theorem weights :
    (NJ04.weight.take 5).map Prod.fst =
      [["三菽","皮毛"],["六菽","血脉"],["九菽","肌肉"],["十二菽","筋"],["至骨","举指来实","正文"]] ∧
    (NJ04.weight.take 5).map Prod.snd =
      [["肺部"],["心部"],["脾部"],["肝部"],["肾部"]] ∧
    (NJ04.weight.drop 5) = [(["至骨","举指来疾","异读"],["肾部"])] ∧
    (fiber "消瘅").map List.head? = ["心脉","肺脉","肝脉","脾脉","肾脉"].map some := by decide

/-- 假设五档与五个脏脉已独立校准。只能问“是否落在第 i 道分界内”时，
    要分清全体，任何相邻两档之间的分界都不能省。 -/
theorem all_boundaries (n : Nat) (ask : Nat → Prop) :
    (∀ x y : Nat, x ≤ n → y ≤ n → (∀ i, ask i → (x ≤ i ↔ y ≤ i)) → x = y) ↔
    ∀ i, i < n → ask i := by
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro na
    have eq := h i (i+1) (by omega) hi fun j hj => by
      have ne : j ≠ i := by rintro rfl; exact na hj
      omega
    omega
  · intro h x y hx hy q
    by_cases a : x < y
    · have := (q x (h x (by omega))).mp (Nat.le_refl x)
      omega
    by_cases b : y < x
    · have := (q y (h y (by omega))).mpr (Nat.le_refl y)
      omega
    omega

theorem adaptive :
    (∀ x : Fin 5,
      (if x.val ≤ 1 then (if x.val ≤ 0 then 0 else 1)
       else if x.val ≤ 2 then 2 else if x.val ≤ 3 then 3 else 4) = x.val) ∧
    (∀ x y : Fin 5, (x.val = 1 ∨ x.val = 2) → (y.val = 1 ∨ y.val = 2) →
      (x.val ≤ 1 ↔ y.val ≤ 1) → x = y) := by decide

/-- 两个二元回答，即使第二问取决于第一问，也不能逐个区分五档。 -/
theorem two_inadequate (ask : Fin 5 → Bool × Bool) : ¬ Function.Injective ask := by
  intro h
  have somePair : ∀ a b c d e : Bool × Bool,
      a = b ∨ a = c ∨ a = d ∨ a = e ∨ b = c ∨ b = d ∨ b = e ∨ c = d ∨ c = e ∨ d = e := by
    have finite : ∀ a b c d e f g h i j : Bool,
        (a,b) = (c,d) ∨ (a,b) = (e,f) ∨ (a,b) = (g,h) ∨ (a,b) = (i,j) ∨
        (c,d) = (e,f) ∨ (c,d) = (g,h) ∨ (c,d) = (i,j) ∨
        (e,f) = (g,h) ∨ (e,f) = (i,j) ∨ (g,h) = (i,j) := by decide
    exact fun a b c d e => finite a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 e.1 e.2
  have hit := somePair (ask 0) (ask 1) (ask 2) (ask 3) (ask 4)
  rcases hit with he|he|he|he|he|he|he|he|he|he <;> have bad := h he <;> revert bad <;> decide

end Forms

namespace Side

/-! 每一观察的左右取值是病侧与取向的异或。
    同一诊法的取向跨人固定。病侧是否唯一、是否同一病位须先说明。 -/
variable {V : Type} {edges : V → V → Bool → Prop}

inductive Walk (edges : V → V → Bool → Prop) : V → V → Bool → Prop
  | refl (v) : Walk edges v v false
  | link {v w k} : edges v w k → Walk edges v w k
  | back {v w k} : Walk edges v w k → Walk edges w v k
  | join {u v w k m} : Walk edges u v k → Walk edges v w m → Walk edges u w (k ^^ m)

def Fits (edges : V → V → Bool → Prop) (a : V → Bool) :=
  ∀ u v k, edges u v k → (a u ^^ a v) = k

theorem path_value {a : V → Bool} (ok : Fits edges a) {u v k}
    (w : Walk edges u v k) : (a u ^^ a v) = k := by
  induction w with
  | refl => simp
  | link e => exact ok _ _ _ e
  | back _ h => rw [Bool.xor_comm,h]
  | @join u v w k m _ _ ih jh =>
    rw [← ih,← jh]
    cases a u <;> cases a v <;> cases a w <;> decide

def Linked (e : V → V → Bool → Prop) (u v : V) := ∃ k, Walk e u v k

private theorem same_base {u v : V} (h : Linked edges u v) :
    Linked edges u = Linked edges v := by
  obtain ⟨_,p⟩ := h
  exact funext fun _ => propext
    ⟨fun ⟨_,q⟩ => ⟨_,p.back.join q⟩,fun ⟨_,q⟩ => ⟨_,p.join q⟩⟩

/-- 人、诊法及标准点数目任意。任一闭路翻转奇数次恰是全部障碍。 -/
theorem common_iff (e : V → V → Bool → Prop) :
    (∃ a, Fits e a) ↔ ∀ u, ¬Walk e u u true := by
  constructor
  · rintro ⟨a,ok⟩ u p
    have h := path_value ok p
    simp at h
  · intro even
    let base (u : V) := Classical.choose (show ∃ w, Linked e u w from ⟨u,_,.refl u⟩)
    have reaches (u : V) : Linked e u (base u) :=
      Classical.choose_spec (show ∃ w, Linked e u w from ⟨u,_,.refl u⟩)
    let a (u : V) := Classical.choose (reaches u)
    have travel (u : V) : Walk e u (base u) (a u) := Classical.choose_spec (reaches u)
    refine ⟨a,?_⟩
    intro u v k h
    have eq : base u = base v := by
      have eqp := same_base (show Linked e u v from ⟨_,.link h⟩)
      unfold base
      congr 1
    have p := travel u
    rw [eq] at p
    have loop := (p.join (travel v).back).join (Walk.link h).back
    have no : ((a u ^^ a v) ^^ k) ≠ true := fun t => even u (t ▸ loop)
    exact (show ∀ x y : Bool, (x ^^ y) ≠ true → x = y by decide) _ _ no

/-- 闭路相容后，两点相对方向可识别，当且仅当两点被记录连通。 -/
theorem identified {a : V → Bool} (ok : Fits edges a) (u v : V) :
    (∀ b, Fits edges b → (b u ^^ b v) = (a u ^^ a v)) ↔ Linked edges u v := by
  classical
  constructor
  · intro all
    apply Classical.byContradiction
    intro no
    let b (x : V) := if Linked edges u x then !a x else a x
    have fit : Fits edges b := by
      intro x y k edge
      have l : Linked edges u x ↔ Linked edges u y :=
        ⟨fun ⟨_,p⟩ => ⟨_,p.join (.link edge)⟩,fun ⟨_,p⟩ => ⟨_,p.join (Walk.link edge).back⟩⟩
      rw [← ok _ _ _ edge]
      simp only [b,l]
      by_cases t : Linked edges u y <;> simp [t]
    have h := all b fit
    have self : Linked edges u u := ⟨_,.refl u⟩
    simp [b,self,no] at h
  · rintro ⟨_,p⟩ b f
    exact (path_value f p).trans (path_value ok p).symm


def groupInput (female femalePulse right : Bool) : Terms :=
  [if female then "女" else "男", if femalePulse then "女脉" else "男脉",
    if right then "右得" else "左得"]

def groupOut (female femalePulse right : Bool) : Terms :=
  (if female then ["申金阴","常在关下","尺恒盛"] else ["寅木阳","常在关上","尺恒弱"]) ++
  (if female = femalePulse then [] else
    (if female then ["反","太过","病在四肢"] else ["反","不足","病在内"]) ++
    [if right then "在右" else "在左"])

theorem sex_table :
    (∀ f p r, applyTable NJ19.groups (groupInput f p r) = groupOut f p r) ∧
    (∀ r : Bool, SWCore.run SW63.rules [⟨.context,"邪客经"⟩,
      ⟨.side,if r then "右盛" else "左盛"⟩] = [⟨.sign,if r then "左病" else "右病"⟩]) ∧
    applyTable NJ19.groups ["男","尺恒盛","左得"] = ["寅木阳","常在关上","尺恒弱"] ∧
    applyTable NJ19.groups ["女","男脉"] = ["申金阴","常在关下","尺恒盛","反","太过","病在四肢"] := by
  decide

/-- 第一条、第二条方向分别同侧、对侧。只有明定病侧至多一个才发生互斥。
    若用多值病位，直接取两项的并便给出反向扩充。 -/
theorem collision (first second single : Prop) (r s : Bool) :
    (∃ target : Bool → Prop, (first → target r) ∧ (second → target (!s)) ∧
      (single → ∀ x y, target x → target y → x = y)) ↔
      ¬(first ∧ second ∧ single ∧ r = s) := by
  constructor
  · rintro ⟨_,f,g,one⟩ ⟨hf,hg,hs,rfl⟩
    have contradiction := one hs _ _ (f hf) (g hg)
    cases r <;> contradiction
  · intro ok
    refine ⟨fun x => (first ∧ x = r) ∨ (second ∧ x = !s),
      fun h => .inl ⟨h,rfl⟩,fun h => .inr ⟨h,rfl⟩,?_⟩
    intro hs x y hx hy
    have equal : first → second → r = !s := by
      intro a b
      have ne : r ≠ s := fun e => ok ⟨a,b,hs,e⟩
      cases r <;> cases s <;> simp_all
    rcases hx with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases hy with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · rfl
    · exact equal a b
    · exact (equal b a).symm
    · rfl

/-- 两人两法。每人独配取向时都可解，同法跨人固定时恰多出第四格约束。 -/
theorem rectangle :
    (∀ a b c d : Bool,
      (∃ x y p q : Bool, (x ^^ p) = a ∧ (x ^^ q) = b ∧ (y ^^ p) = c ∧ (y ^^ q) = d) ↔
        (a ^^ b) = (c ^^ d)) ∧
    (∀ a b : Bool, ∃ x p q : Bool, (x ^^ p) = a ∧ (x ^^ q) = b) ∧
    (∀ a b c : Bool, ∃ d : Bool, (a ^^ b) = (c ^^ d)) := by decide

end Side

namespace Methods

def readAt (rs : List SHCore.Branch) (l : Nat) :=
  (rs.filter fun r => r.line == l).map fun r => (r.groups,r.claim)

theorem depth_source :
    readAt SH02.readings 76 =
     [([["三菽"]],"肺气"),([["六菽"]],"心气"),([["九菽"]],"脾气"),
      ([["十二菽"]],"肝气"),([["至骨"]],"肾气")] ∧
    (readAt SH02.readings 76).map Prod.fst =
      (NJ04.weight.take 5).map (fun r => [r.1.take 1]) ∧
    (NJ04.weight.take 5).all (fun r => (applyTable NJ04.weight (r.1.take 1)).isEmpty) ∧
    applyTable NJ04.weight ["至骨","举指来实","正文"] = ["肾部"] ∧
    applyTable NJ04.weight ["至骨","举指来实","异读"] = [] := by decide

/-- 只把同一取法的动作对齐。至骨时气少和举指所见分栏。
    固定读法后，三种局部回答均可恢复。 -/
def bone (alt pressed low raisedStrong raisedFast : Bool) : Bool × Bool × Bool :=
  (pressed, pressed && (if alt then raisedFast else raisedStrong), pressed && low)

theorem bone_projection :
    (∀ alt a b c : Bool,
      (∃ p l s f, bone alt p l s f = (a,b,c)) ↔ ((b → a) ∧ (c → a))) ∧
    (∀ alt, bone alt true true true true = (true,true,true)) ∧
    (∀ alt, bone alt true true false false = (true,false,true)) ∧
    bone false true true true false ≠ bone true true true true false := by decide

theorem stops_source :
    (readAt SH01.readings 33).take 2 =
      [([["缓"],["时止"],["复来"]],"结"),([["数"],["时止"],["复来"]],"促，异作纵")] ∧
    applyTable NJ16.knots ["来去时一止","无常数"] = ["结"] ∧
    applyTable NJ16.knots ["右胁积气","得肺脉结","结甚"] = ["积甚"] ∧
    applyTable NJ16.knots ["右胁积气","得肺脉结","结微"] = ["气微"] ∧
    applyTable NJ16.knots ["右胁积气","不得肺脉"] = ["右手脉当沉伏"] ∧
    applyTable NJ16.knots ["右胁积气"] = [] ∧
    applyTable NJ16.knots ["右手脉当沉伏"] = [] ∧
    applyTable NJ16.knots ["伏结","外无痼疾"] = ["不应死病"] ∧
    applyTable NJ16.knots ["浮结","外无痼疾"] = [] := by decide

/-- 时止、复来与无常数分开。缓与数只在此候法试设互斥。 -/
def stops (pause irregular returns slow rapid : Bool) : Bool × Bool × Bool :=
  (pause && irregular, pause && returns && slow, pause && returns && rapid)

theorem stops_projection :
    (∀ a b c : Bool, (∃ p i r s n : Bool, ¬(s ∧ n) ∧ stops p i r s n = (a,b,c)) ↔
       ¬(b ∧ c)) ∧
    stops true true true false true = (true,false,true) ∧
    stops true false true true false = (false,true,false) ∧
    stops true true true true false = (true,true,false) := by decide

/-- 应病、病不应脉的四项分读。d 为积聚、x 为痼疾，k 为结伏、
    v 为伏结、f 为浮结，均是补全后的原称，不由单个“结”拆合。 -/
def discord (adopt d x k v f : Bool) :=
  (k && !d) || ((if adopt then f else v) && !x) || (d && !k) || (x && !f)

theorem discord_iff :
    (∀ d x k v f, discord true d x k v f = false ↔ k = d ∧ f = x) ∧
    (∀ d x k v f, discord false d x k v f = false ↔
      k = d ∧ (v → x) ∧ (x → f)) ∧
    (∀ d x k v f, discord true d x k v f ≠ discord false d x k v f ↔
      k = d ∧ x = false ∧ v ≠ f) := by decide

theorem sequence_sources :
    applyTable NJ14.paired ["各三至","前大后小"] = ["适得病","头痛","目眩"] ∧
    applyTable NJ14.paired ["各三至","前小后大"] = ["适得病","胸满","短气"] ∧
    readAt SH01.readings 44 = [([["寸关尺"],["大小同"],["浮沉同"],["迟数同"]],"阴阳和平，虽剧当愈")] ∧
    readAt SH02.readings 77 = [([["下利"],["三部悉不见"],["尺中时小见"],["再举头"]],"肾气"),
      ([["下利"],["见损脉"]],"难治")] ∧
    applyTable NJMore.counts ["上部有脉","下部无脉"] = ["当吐"] ∧
    applyTable NJMore.counts ["上部有脉","下部无脉","不吐"] = ["当吐","死"] ∧
    applyTable NJMore.counts ["上部无脉","下部有脉"] = ["虽困无害","脉有根本","不死"] := by decide

/-- 寸关尺各有一条始末记录。这里限定大小二值；各三至、确见一大一小作外在条件。 -/
abbrev Wave := Fin 3 → Bool → Bool

def Match (temporal front : Bool) (w : Wave) :=
  w 0 false = front ∧ (if temporal then w 0 true else w 2 false) = !front

def EqualSize (w : Wave) := ∀ p t, w p t = w 0 t

/-- 每个时相三处大小相同，仍可有脉来始末不同。若前后改作寸尺便无解。 -/
theorem position_or_time (front temporal : Bool) :
    (∃ w, EqualSize w ∧ Match temporal front w) ↔ temporal = true := by
  constructor
  · rintro ⟨w,h,a,b⟩
    cases temporal
    · simp only [Bool.false_eq_true, ↓reduceIte, h 2 false,a] at b
      cases front <;> contradiction
    · rfl
  · rintro rfl
    exact ⟨fun _ t => if t then !front else front,fun _ _ => rfl,rfl,rfl⟩

theorem independent :
    ∀ front : Bool,
      (∃ w, Match false front w ∧ ¬Match true front w) ∧
      (∃ w, Match true front w ∧ ¬Match false front w) ∧
      (∃ w, Match true front w ∧ Match false front w) := by
  intro f
  refine ⟨⟨fun p _ => if p = 0 then f else !f,?_⟩,⟨fun _ t => if t then !f else f,?_⟩,
    ⟨fun p t => if p = 0 ∧ t = false then f else !f,?_⟩⟩ <;> cases f <;> unfold Match <;> decide

/-- 每例允许两种读法中的任意子集。即使人群无限，无共同读法也有至多两例作证。 -/
theorem fixed_reading {I : Type} (allow : I → Bool → Prop) :
    (∃ t, ∀ i, allow i t) ↔ ∀ i j, ∃ t, allow i t ∧ allow j t := by
  constructor
  · rintro ⟨t,h⟩ i j
    exact ⟨t,h i,h j⟩
  · intro pair
    by_cases all : ∀ i, allow i true
    · exact ⟨true,all⟩
    · have bad : ∃ i, ¬allow i true := Classical.not_forall.mp all
      obtain ⟨i,ni⟩ := bad
      refine ⟨false,fun j => ?_⟩
      obtain ⟨t,h,k⟩ := pair i j
      cases t
      · exact k
      · exact (ni h).elim

theorem individually_not_joint (front : Bool) :
    ∃ s t, (∃ r, Match r front s) ∧ (∃ r, Match r front t) ∧
      ¬∃ r, Match r front s ∧ Match r front t := by
  obtain ⟨⟨s,hs,ns⟩,⟨t,ht,nt⟩,_⟩ := independent front
  refine ⟨s,t,⟨false,hs⟩,⟨true,ht⟩,?_⟩
  rintro ⟨r,a,b⟩
  cases r
  · exact nt b
  · exact ns a

/-- 若将上下定位于寸尺，初次三部不见与后尺偶见不得强制同一瞬时。 -/
theorem intermittent :
    (∃ pulse : Bool → Fin 3 → Bool, (∀ p, pulse false p = false) ∧
      pulse true 2 = true ∧ pulse true 0 = false) ∧
    (∃ pulse : Bool → Fin 3 → Bool, (∀ p, pulse false p = false) ∧
      pulse true 2 = true ∧ pulse true 0 = true) ∧
    (¬∃ pulse : Fin 3 → Bool, (∀ p, pulse p = false) ∧ pulse 2 = true) := by
  refine ⟨⟨fun t p => t && p == 2,by decide,rfl,rfl⟩,
    ⟨fun t _ => t,by decide,rfl,rfl⟩,?_⟩
  rintro ⟨_,h,p⟩
  exact (by decide : false ≠ true) ((h 2).symm.trans p)


/-- 大小、浮沉、迟数各用两档作构造。这里的等是同项同值，未设跨项独立的医学公理。 -/
abbrev Reading := Bool × Bool × Bool
def wrist (cun guan chi : Reading) := (cun == guan && cun == chi)
def across (cun neck : Reading) := (cun.1 == neck.1 && cun.2.1 == neck.2.1)

def changeSize (x : Reading) := (!x.1,x.2)

/-- 同一寸口记录不动，两种“同等”仍有四种联合答。两个本地问题的反投影都满。 -/
theorem independent_equality (x : Reading) (a b : Bool) :
    ∃ guan chi neck, wrist x guan chi = a ∧ across x neck = b := by
  refine ⟨if a then x else changeSize x,x,if b then x else changeSize x,?_⟩
  obtain ⟨i,j,k⟩ := x
  cases i <;> cases j <;> cases k <;> cases a <;> cases b <;> decide

/-- 病虽难已和终将愈分别给困难和结局。若另加难已即不愈，两前件才相抵。 -/
theorem prognosis (peace hard exclusive : Prop) :
    (∃ future difficulty : Prop, (peace → future) ∧ (hard → difficulty) ∧
      (exclusive → difficulty → ¬future)) ↔ ¬(peace ∧ hard ∧ exclusive) := by
  constructor
  · rintro ⟨_,_,p,h,x⟩ ⟨a,b,c⟩
    exact x c (h b) (p a)
  · exact fun h => ⟨peace,hard,id,id,fun x b a => h ⟨a,b,x⟩⟩

theorem one_vessel :
    ((LSMore.techniques.filter (·.line == 2815)).map fun c => (c.given,c.focus,c.result)) =
      [(["虚邪在皮肤间"],"气往来行",("所述","痒")),
       (["虚邪在皮肤间"],"留而不去",("所述","痹")),
       (["虚邪在皮肤间"],"卫气不行",("所述","不仁"))] := by decide

/-- 仅固定“虚邪在皮肤间”，三条条件均可单独提问。欲保留三条是否有依据，
    任何表示至少要分开八组。另加相斥时须缩小定义域。 -/
theorem separate_skin {H : Type} (encode : Reading → H) (report : H → Reading)
    (itch : ∀ x, (report (encode x)).1 = x.1)
    (block : ∀ x, (report (encode x)).2.1 = x.2.1)
    (numb : ∀ x, (report (encode x)).2.2 = x.2.2) : Function.Injective encode := by
  have same : ∀ x, report (encode x) = x :=
    fun x => Prod.ext (itch x) (Prod.ext (block x) (numb x))
  exact fun x y eq => (same x).symm.trans ((congrArg report eq).trans (same y))

end Methods

namespace Channels

/-- 允许同人多次诊、任意附加限制。每个位置是事先对齐的同一次观察。
    凡要共用的病史或未知量均可通过 rest 联合限制整个族。 -/
theorem cohort_iff {I : Type} (n : I → Bool) (g b : I → Grade)
    (rest : (I → Bool) → Prop) (r : (I → Bool) → Prop) :
    (∃ h, rest h ∧ r h ∧ ∀ i, b i = band (g i) (h i)) ↔
      let h := fun i => decide (b i = band (g i) true)
      rest h ∧ r h ∧ ∀ i, b i = band (g i) (h i) ∧
        Local (n i) (g i) (h i) (group (n i) (g i)) (channel (n i) (g i) (h i)) (b i) := by
  dsimp only
  constructor
  · rintro ⟨h,t,a,e⟩
    have eq : (fun i => decide (b i = band (g i) true)) = h := by
      funext i
      simp only [e i, distinguish.2.1]
      cases h i <;> rfl
    rw [eq]
    have point : ∀ i, decide (b i = band (g i) true) = h i := fun i => congrFun eq i
    simp only [point]
    exact ⟨t,a,fun i => ⟨e i,(joint_iff ..).2 ⟨rfl,rfl,e i⟩⟩⟩
  · exact fun ⟨t,a,e⟩ => ⟨_,t,a,fun i => (e i).1⟩

/-- 有无相同分部记录，对恢复整组手足值的影响。第三部仍须检验，不能默认归足。 -/
theorem completion_profiles :
    (∀ g : Grade, ∀ b : Grade,
       ((∃ h, b = band g h) ↔ (b.val + g.val) % 3 ≠ 2)) ∧
    (∀ g h, (∀ h', band g h = band g h' → h = h')) ∧
    (∀ g, band g false ≠ band g true) := by decide

end Channels
end MedicalHarness.Unified.Multiplicity
