import MedicalHarness.Studies.SWMore25
import MedicalHarness.Studies.WBMoreNotes3
import MedicalHarness.Studies.SWMore29
import MedicalHarness.Studies.SW29
import MedicalHarness.Unified.Mechanism
import MedicalHarness.Studies.SW69
import MedicalHarness.Studies.SWMore39
import MedicalHarness.Studies.WB01F
import MedicalHarness.Studies.WB03G
import MedicalHarness.Studies.VariantChecks
import MedicalHarness.Studies.SHMore
import MedicalHarness.Studies.SH06A
import MedicalHarness.Studies.SH07C
import MedicalHarness.Studies.SH08C

/-! 病因合用、部位与时相的作用。判断有据、原文命名和病人所见分别取值。 -/
namespace MedicalHarness.Unified.Influence
open MedicalHarness.Studies MedicalHarness.Studies.SWCore
open MedicalHarness.Unified.Mechanism

/-- 对有限或无限的两个非空输入域，整数加法表示恰好等于全部矩形等式。 -/
theorem separable_iff {A B : Type} (a : A) (b : B) (f : A → B → Int) :
    (∃ (u : A → Int) (v : B → Int), ∀ i j, f i j = u i + v j) ↔
    ∀ i k j l, f i j + f k l = f i l + f k j := by
  constructor
  · rintro ⟨u,v,h⟩ i k j l
    rw [h,h,h,h]
    omega
  · intro h
    refine ⟨fun i => f i b, fun j => f a j - f a b, fun i j => ?_⟩
    have c := h i a j b
    dsimp only
    omega

def bit (b : Bool) : Int := if b then 1 else 0
def includeIf {A : Type} (p : Bool) (value : A) := if p then [value] else []

/-- 只改变可用前件，未提供仍不作明否。 -/
def mixture (wind cold damp together : Bool) : List Fact :=
  includeIf wind ⟨.context,"风"⟩ ++ includeIf cold ⟨.context,"寒"⟩ ++
  includeIf damp ⟨.context,"湿"⟩ ++ includeIf together ⟨.context,"杂至"⟩

def supported (w c d j : Bool) : Bool :=
  (run SW42.rules (mixture w c d j)).contains ⟨.kind,"痹"⟩

theorem four_inputs :
    ∀ w c d j, supported w c d j = (w && c && d && j) := by decide

theorem mixture_models (w c d j : Bool) :
    (∃ m, Valid SW42.rules (mixture w c d j) m) ∧
    ((∀ m, Valid SW42.rules (mixture w c d j) m → m ⟨.kind,"痹"⟩) ↔ w ∧ c ∧ d ∧ j) := by
  refine ⟨⟨_,coherent _ _⟩, ?_⟩
  rw [entails,← List.contains_iff_mem]
  change supported w c d j = true ↔ _
  simp [four_inputs,and_assoc]

theorem conjunction_limits :
    (¬ ∃ u v : Bool → Int, ∀ c d, bit (supported true c d true) = u c + v d) ∧
    (∀ c d, supported true c d true = true ↔ 2 ≤ bit c + bit d) := by
  constructor
  · intro h
    have r := (separable_iff false false (fun c d => bit (supported true c d true))).mp h
    exact (by decide : (0 : Int) + 1 ≠ 0 + 0) (r false true false true)
  · decide

/-- 著缓筋取真，著肠胃募原取假。饱食取真，饥取假。只问这一路文字所给的痛候。 -/
def response (s f : Bool) := LSMore.answers LSMore.deposits
  [if s then "著缓筋" else "著肠胃募原", if f then "饱食" else "饥"]

theorem reversal :
    ∀ s f, response s f = [("痛候", if s = f then "痛" else "安")] := by decide

/-- 允许每个部位各有一个任意单调读法，只要求同一顺序比较饱与饥。 -/
theorem no_common_order {A : Type} (le : A → A → Prop) (total : ∀ a b, le a b ∨ le b a)
    (score : Bool → A) (read : Bool → A → Prop)
    (mono : ∀ s a b, le a b → read s a → read s b)
    (fit : ∀ s f, ("痛候","痛") ∈ response s f ↔ read s (score f)) : False := by
  rcases total (score true) (score false) with h | h
  · have bad := (fit true false).mpr (mono true _ _ h ((fit true true).mp (by decide)))
    exact (by decide : ("痛候","痛") ∉ response true false) bad
  · have bad := (fit false true).mpr (mono false _ _ h ((fit false false).mp (by decide)))
    exact (by decide : ("痛候","痛") ∉ response false true) bad

abbrev additiveChoice (u v : Bool → Int) (s f : Bool) := 0 ≤ u s + v f

theorem no_threshold (u v : Bool → Int) :
    ¬ ∀ s f, ("痛候","痛") ∈ response s f ↔ additiveChoice u v s f :=
  no_common_order (· ≤ ·) Int.le_total v (fun s a => 0 ≤ u s + a)
    (fun _ _ _ h k => Int.le_trans k (Int.add_le_add_left h _))

/-- 舍去同值格，保留另一同值格为唯一阳性。舍去异值格，保留另一异值格为唯一阴性。 -/
def minusCell (s f : Bool) (a b : Bool) :=
  let u : Bool → Int := fun i => if i = s then 0 else (if s = f then 1 else -1)
  let v : Bool → Int := fun j => if j = f then 0 else (if s = f then 1 else -1)
  u a + v b + (if s = f then -2 else 1)

theorem deletion :
    ∀ s f a b, ((("痛候","痛") ∈ response a b ↔ 0 ≤ minusCell s f a b) ↔
      (a,b) ≠ (s,f)) := by decide

theorem threshold_criterion (w : Bool → Bool → Prop) :
    (∃ u v, ∀ s f, w s f → (("痛候","痛") ∈ response s f ↔ additiveChoice u v s f)) ↔
      ∃ s f, ¬w s f := by
  constructor
  · rintro ⟨u,v,h⟩
    exact Classical.byContradiction fun n => no_threshold u v fun s f =>
      h s f (Classical.byContradiction fun k => n ⟨s,f,k⟩)
  · rintro ⟨s,f,absent⟩
    refine ⟨fun i => if i = s then 0 else (if s = f then 1 else -1),
      fun j => (if j = f then 0 else (if s = f then 1 else -1)) +
        (if s = f then -2 else 1), fun a b present => ?_⟩
    have ne : (a,b) ≠ (s,f) := by rintro eq; cases eq; exact absent present
    simpa only [minusCell,additiveChoice,Int.add_assoc] using (deletion s f a b).mpr ne

theorem weaker_reading :
    (∀ s f, ("痛候","痛") ∈ response s f → additiveChoice (fun _ => 0) (fun _ => 0) s f) ∧
    (∀ s f, ("痛候","痛") ∈ response s f ↔ s = f) := by decide

/-- 同一人同一次感受。先得到阴受或阳受，再试用同一事件应用下一句。 -/
def reception (wind habit late : Bool) :=
  let facts : List Fact := includeIf wind ⟨.context,"犯贼风虚邪"⟩ ++
    includeIf habit ⟨.context,"食饮不节"⟩ ++ includeIf late ⟨.context,"起居不时"⟩
  run SW29.rules (run SW29.rules facts)

theorem both_routes :
    ∀ w h l, reception w h l =
      includeIf w (⟨.site,"入六府"⟩ : Fact) ++ includeIf (h && l) ⟨.site,"入五脏"⟩ := by decide

/-- “若”读作或、读作共同具备。还保留外寒本身可由另一处推出气收的路径。 -/
def ascent (either cold internal : Bool) :=
  if either then cold || internal else cold && internal

theorem scope :
    (∀ c i, ascent true c i ≠ ascent false c i ↔ c ≠ i) ∧
    (⟨.effect,"气上"⟩ : Fact) ∈ run SWMore39.responsesRules [⟨.context,"怒"⟩] ∧
    (⟨.effect,"气上"⟩ : Fact) ∉ run SWMore39.responsesRules [⟨.context,"寒"⟩] ∧
    (⟨.effect,"气收"⟩ : Fact) ∈ run SWMore39.responsesRules [⟨.context,"寒"⟩] := by decide

/-- 升降与出入取两个轴。计数是已登记的方向事件，不是气量。 -/
def net (up down : Nat) := (up : Int) - down

theorem net_fibre (a b c d : Nat) :
    net a b = net c d ↔ ∃ k : Int, (c : Int) = a + k ∧ (d : Int) = b + k := by
  unfold net
  constructor
  · intro h
    exact ⟨(c : Int) - a, by omega, by omega⟩
  · rintro ⟨k,h,j⟩
    omega

theorem total_restores (a b c d : Nat) :
    net a b = net c d ∧ a+b = c+d ↔ a=c ∧ b=d := by
  unfold net
  omega

theorem hidden_motion :
    net 1 1 = net 0 0 ∧ (1:Nat)+1 ≠ 0+0 ∧
    ([true,false] : List Bool).count true = [false,true].count true ∧
    ([true,false] : List Bool).count false = [false,true].count false ∧
    ([true,false] : List Bool) ≠ [false,true] := by decide

def heatPore (hot : Bool) :=
  (run SWMore39.responsesRules [⟨.context,if hot then "炅" else "寒"⟩]).contains
    ⟨.effect,"腠理开"⟩

theorem pore_test :
    ∀ hot, heatPore hot = hot ∧
    (⟨.effect, if hot then "腠理开" else "腠理闭"⟩ : Fact) ∈
      run SWMore39.responsesRules [⟨.context,if hot then "炅" else "寒"⟩] ∧
    LSMore.answers LSMore.techniques [if hot then "热" else "寒"] =
      [("所述",if heatPore hot then "人气在外皮肤缓腠理开" else "人气在中皮肤致腠理闭")] := by decide

/-- 在确已遇贼风且时点对齐的比较中，实际开闭由另一份证据给定。 -/
def depth (encounter : Bool) (opened : Option Bool) :=
  if encounter then opened else none

theorem pore_boundary :
    depth true none = none ∧ depth false (some true) = none ∧
    (∀ h, depth true (some (!heatPore h)) ≠ some (heatPore h)) := by decide

/-- 太过问谁受邪，不及问谁盛行。谓词与对象角色都保留。 -/
def movements (i : Site) := ["木运","火运","土运","金运","水运"][i.val]?.getD ""
def prevailing (i : Site) := ["风大行","炎火行","湿大行","燥大行","寒大行"][i.val]?.getD ""
def annual (excess : Bool) (i : Site) :=
  run SW69.rules [⟨.subject,movements i⟩,⟨.degree,if excess then "太过" else "不及"⟩]

def annualTest (d : Site) (excess : Bool) :=
  ring.all fun i => if excess then
    (annual true i).contains ⟨.relation,organ (advance d i) ++ "受邪"⟩
  else (annual false i).contains ⟨.effect,prevailing (threat d i)⟩

/-- 按至阴配脾位作一次试验。两处中间读数由旧表实际推出。 -/
def seasonName (i : Site) := if i = 2 then "至阴" else season i
def seasonalKinds (i : Site) :=
  (run SW42.rules (mixture true true true true ++ [⟨.time,seasonName i⟩])).map Fact.label

def lodging (i : Site) (persists again : Bool) :=
  let first := (seasonalKinds i).filter (· != "痹")
  let known : List Fact := (if persists then first.map (fun s => ⟨.context,s ++ "不已"⟩) else []) ++
    includeIf again ⟨.event,"复感邪"⟩
  (run SW42.rules known).map Fact.label

theorem comparison :
    (∀ d, annualTest d true ↔ d = 2) ∧ (∀ d, annualTest d false ↔ d = 2) ∧
    (∀ i p a, lodging i p a = includeIf (p && a) ("内舍" ++ organ i)) ∧
    (∀ i, seasonalKinds i = ["痹",["筋痹","脉痹","肌痹","皮痹","骨痹"][i.val]?.getD ""]) := by decide

theorem contextual_direction :
    (∃ d, blockedTest d ∧ annualTest d true ∧ annualTest d false ∧ skyTest d) ∧
    (∀ i, organ (advance 2 i) ≠ organ i ∧ organ (threat 2 i) ≠ organ i ∧
      organ (advance 2 i) ≠ organ (threat 2 i)) :=
  ⟨⟨2,(held_out.1 _).mpr rfl,(comparison.1 _).mpr rfl,(comparison.2.1 _).mpr rfl,
    (held_out.2.2 _).mpr rfl⟩, by decide⟩

theorem no_single_route (f : Site → Site) :
    ¬ ((∀ i, NJ53.overcomes.lookup (organ i) = some (organ (f i))) ∧
      (∀ i, lodging i true true = ["内舍" ++ organ (f i)])) := by
  rintro ⟨h,k⟩
  rw [(no_unseen_edges f).mp h] at k
  exact (by decide : lodging 0 true true ≠ ["内舍" ++ organ (advance 2 0)]) (k 0)

section Ferrers
variable {A B : Type}

def rowLe (r : A → B → Prop) (i j : A) := ∀ b, r i b → r j b

theorem strict_count (l : List A) (p q : A → Bool) (i : A) (hi : i ∈ l)
    (ho : ∀ a, p a → q a) (hp : p i = false) (hq : q i = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · have c : l.countP p ≤ l.countP q := List.countP_mono_left fun k _ => ho k
      rw [hp,hq]; simp; omega
    · have c := ih h
      have d := ho a
      cases e : p a
      · simp; omega
      · rw [d e]; simp; omega

theorem crossing_iff (r : A → B → Prop) :
    ¬ (∀ i j, rowLe r i j ∨ rowLe r j i) ↔
      ∃ i j a b, r i a ∧ ¬r j a ∧ r j b ∧ ¬r i b := by
  classical
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    obtain ⟨j,hj⟩ := Classical.not_forall.mp hi
    obtain ⟨a,ha⟩ := Classical.not_forall.mp (show ¬rowLe r i j from fun n => hj (.inl n))
    obtain ⟨b,hb⟩ := Classical.not_forall.mp (show ¬rowLe r j i from fun n => hj (.inr n))
    exact ⟨i,j,a,b,Classical.byContradiction fun n => ha fun t => False.elim (n t),
      fun h' => ha fun _ => h',Classical.byContradiction fun n => hb fun t => False.elim (n t),
      fun h' => hb fun _ => h'⟩
  · rintro ⟨i,j,a,b,ia,ja,jb,ib⟩ h
    exact (h i j).elim (fun l => ja (l a ia)) (fun l => ib (l b jb))

end Ferrers

section Partial
variable {A B : Type}

/-- 允许未记，只有同列明给正负时才强迫一行高于另一行。 -/
def beats (pos neg : A → B → Prop) (i j : A) := ∃ b, pos i b ∧ neg j b

inductive descends (e : A → A → Prop) : A → A → Prop where
  | edge {i j} : e i j → descends e i j
  | more {i j k} : e i j → descends e j k → descends e i k

def represents (pos neg : A → B → Prop) :=
  ∃ (u : A → Int) (v : B → Int), ∀ i b,
    (pos i b → 0 ≤ u i + v b) ∧ (neg i b → u i + v b < 0)

/-- 未记的任意补全是否有一个能由相加后取阈值实现？有限行上恰须没有严格下降回路。 -/
theorem partial_iff_acyclic (l : List A) (cover : ∀ a, a ∈ l) (pos neg : A → B → Prop) :
    represents pos neg ↔ ∀ i, ¬descends (beats pos neg) i i := by
  classical
  constructor
  · rintro ⟨u,v,h⟩
    have lower : ∀ i j, beats pos neg i j → u j < u i := by
      rintro i j ⟨b,a,c⟩
      have t := (h i b).1 a
      have s := (h j b).2 c
      omega
    have chain : ∀ i j, descends (beats pos neg) i j → u j < u i := by
      intro i j h'
      induction h' with
      | edge a => exact lower _ _ a
      | more a _ ih => exact Int.lt_trans ih (lower _ _ a)
    exact fun i c => Int.lt_irrefl _ (chain i i c)
  · intro clear
    let reach (i k : A) := i = k ∨ descends (beats pos neg) i k
    let low (b : B) (k : A) := ∃ j, neg j b ∧ reach j k
    let row (i k : A) := decide (reach i k)
    let col (b : B) (k : A) := decide (low b k)
    refine ⟨fun i => (l.countP (row i) : Int),fun b => -(l.countP (col b) : Int)-1,?_⟩
    intro i b
    dsimp only
    constructor
    · intro yes
      have inside : ∀ k, low b k → descends (beats pos neg) i k := by
        rintro k ⟨j,no,rfl | h⟩
        · exact .edge ⟨b,yes,no⟩
        · exact .more ⟨b,yes,no⟩ h
      have more := strict_count l (col b) (row i) i (cover i)
        (fun k h => decide_eq_true (Or.inr (inside k (of_decide_eq_true h))))
        (decide_eq_false (fun a => clear i (inside i a))) (decide_eq_true (Or.inl rfl))
      omega
    · intro no
      have less : l.countP (row i) ≤ l.countP (col b) :=
        List.countP_mono_left fun k _ h => decide_eq_true ⟨i,no,of_decide_eq_true h⟩
      omega

/-- 行域只需有有限覆盖，列域不限。整数分数的存在与否由四格反转完全刻画。 -/
theorem threshold_iff_nested (l : List A) (cover : ∀ a, a ∈ l) (r : A → B → Prop) :
    (∃ (u : A → Int) (v : B → Int), ∀ i b, r i b ↔ 0 ≤ u i + v b) ↔
    (∀ i j, rowLe r i j ∨ rowLe r j i) := by
  classical
  constructor
  · rintro ⟨u,v,h⟩ i j
    rcases Int.le_total (u i) (u j) with a | a
    · exact .inl fun b hb => (h j b).mpr (Int.le_trans ((h i b).mp hb) (by omega))
    · exact .inr fun b hb => (h i b).mpr (Int.le_trans ((h j b).mp hb) (by omega))
  · intro c
    let absent i b := ¬r i b
    have step (i j : A) (e : beats r absent i j) : rowLe r j i ∧ ¬rowLe r i j := by
      obtain ⟨b,yes,no⟩ := e
      have strict : ¬rowLe r i j := fun sub => no (sub b yes)
      exact ⟨(c i j).resolve_left strict,strict⟩
    have path (i j : A) (e : descends (beats r absent) i j) : rowLe r j i ∧ ¬rowLe r i j := by
      induction e with
      | edge a => exact step _ _ a
      | more a _ ih =>
        obtain ⟨sub,ne⟩ := step _ _ a
        exact ⟨fun b h => sub b (ih.1 b h),fun eq => ne fun b h => ih.1 b (eq b h)⟩
    obtain ⟨u,v,h⟩ := (partial_iff_acyclic l cover r absent).mpr
      fun i cycle => (path i i cycle).2 (fun _ h => h)
    exact ⟨u,v,fun i b => ⟨(h i b).1,fun high => Classical.byContradiction
      fun miss => Int.not_lt_of_ge high ((h i b).2 miss)⟩⟩

/-- 三行试验揭示缺测时只查四格不够。每列只给两个不同方向的证据。 -/
theorem sparse_cycle :
    (¬ represents (fun i b : Fin 3 => i = b) (fun i b => i = b+1)) ∧
    (∀ i j a b : Fin 3, ¬(i = a ∧ j = a+1 ∧ j = b ∧ i = b+1)) := by
  constructor
  · intro h
    have c := (partial_iff_acyclic [0,1,2] (by decide) _ _).mp h
    exact c 0 (.more (j := 1) ⟨0,rfl,rfl⟩ (.more (j := 2) ⟨1,rfl,rfl⟩
      (.edge ⟨2,rfl,rfl⟩)))
  · decide

end Partial

/-- 气、血两列分别标少。两者皆未标少的行限原表中明载血气盛。 -/
def quantity (q b : Bool) :=
  if q then (if b then "血气皆少" else "血多气少")
  else (if b then "血少气多" else "血气盛")

def hair (place : String) (q b : Bool) :=
  (LSMore.answers LSMore.hairAndPulse [place, quantity q b]).map Prod.snd

/-- 只对三处均有四项对照的毛发原句，取其明确出现的长、短、少、无。 -/
def lexical (s : String) : List String :=
  (["长","短","少","无"] : List String).filter (fun w => w.toList.any s.toList.contains)

def marks (place : String) (q b : Bool) := (hair place q b).flatMap lexical

def outline (q b : Bool) :=
  if q then (if b then "无" else "少") else (if b then "短" else "长")

theorem inverted_axes : ∀ q b,
    marks "足阳明上" q b = [outline q b] ∧
    marks "足少阳上" q b = [outline b q] ∧
    marks "足少阳下" q b = [outline b q] := by decide

theorem different_axes :
    (∀ q b, outline q b = outline b q ↔ q = b) ∧
    (∀ q b u v, outline q b = outline u v ↔ q = u ∧ b = v) ∧
    hair "足阳明下" false true = ["肉而善瘃"] ∧ marks "足阳明下" false true = [] := by decide

/-- 两个输入可先合成一对。摘要保真恰须同一摘要下的原表输出全同。 -/
private theorem paired_iff {A B C D : Type} [Nonempty D]
    (summary : A → B → C) (table : A → B → D) :
    (∃ f : C → D, ∀ a b, f (summary a b) = table a b) ↔
    ∀ a b i j, summary a b = summary i j → table a b = table i j := by
  simpa [Core.Determines,Function.uncurry] using
    Core.recover_iff (fun _ : A × B => True) (Function.uncurry summary) (Function.uncurry table)

theorem count_loses :
    (¬ ∃ f : Int → List String, ∀ q b, f (bit q + bit b) = marks "足阳明上" q b) ∧
    (∀ q b u v, bit q + bit b = bit u + bit v → q = u → outline q b = outline u v) := by
  constructor
  · rw [paired_iff (fun q b => bit q + bit b) (marks "足阳明上")]
    exact fun h => (by decide : marks "足阳明上" true false ≠ marks "足阳明上" false true)
      (h true false false true rfl)
  · decide

theorem retained_exact {Z : Type} (summary : Bool → Bool → Z)
    (read : Z → List String)
    (fit : ∀ q b, read (summary q b) = marks "足少阳下" q b)
    (q b u v : Bool) (h : summary q b = summary u v) : q = u ∧ b = v := by
  have c := (paired_iff summary (marks "足少阳下")).mp ⟨read,fit⟩ q b u v h
  rw [(inverted_axes q b).2.2,(inverted_axes u v).2.2] at c
  have r := (different_axes.2.1 b q v u).mp (List.cons.inj c).1
  exact r.symm

/-- 两个独立含义的跨域假设。对应只在同一次、同一适用对象、同一数量读法下试开。 -/
def malaria (link q b : Bool) :=
  let g := ["少阴三疟","久而不愈","形寒嗜卧","舌淡脉微","发时不渴"]
  WBCore.answers WB03G.paths[7] (g ++ includeIf (link && q && b) "气血两虚")

theorem malaria_transfer :
    (∀ l q b, malaria l q b = includeIf (l && q && b) "扶阳汤") ∧
    WBCore.answers WB03G.paths[7] ["气血两虚"] = [] ∧
    WBCore.answers WB03G.paths[7]
      ["少阴三疟","久而不愈","形寒嗜卧","舌淡脉微","发时不渴","血气皆少"] = [] := by decide

def humidity (ord : Ordering) :=
  let g := ["暑兼湿热",match ord with | .lt => "偏湿" | .eq => "湿热平等" | .gt => "偏热"]
  [WB01E.paths[0],WB01E.paths[1],VariantChecks.equalMix].flatMap (fun r => WBCore.answers r g)

theorem relative_strength :
    humidity .lt = ["湿温、多足太阴证而宜温"] ∧
    humidity .eq = ["两解"] ∧ humidity .gt = ["暑温、多手太阴证而宜清"] ∧
    (∀ a b : Ordering, humidity a = humidity b ↔ a = b) ∧
    WBCore.answers WB01E.paths[2] ["暑兼湿热","湿热平等"] = [] ∧
    WBCore.answers WB01E.paths[2] ["原称温热平等"] = ["两解"] := by decide

def chilled (injury pale white dry : Bool) :=
  let g := ["形寒脉缓","经络拘束"] ++ includeIf injury "寒湿伤阳" ++
    includeIf pale "舌淡" ++ includeIf white "舌白滑" ++ includeIf dry "不渴"
  WB01F.paths.any fun r => (WBCore.answers r g).contains "桂枝姜附汤"

theorem cold_scope :
    (∀ i p w d, chilled i p w d = (i && (p || w) && d)) ∧
    (WB01F.paths.any (fun r => (WBCore.answers r
      ["寒","湿","形寒脉缓","经络拘束","舌白滑","不渴"]).contains "桂枝姜附汤")) = false := by decide

/-- 同在肺，问脏的五行与问所主经的太阴配属。这里只在肺、脾两例比较。 -/
def assignment (channel : Bool) (o : Site) : Option Site :=
  if o = 3 ∨ o = 2 then some (if channel then 2 else o) else none

theorem organ_channel :
    assignment false (advance 2 1) = some 3 ∧
    assignment true 3 = some 2 ∧ assignment true 2 = some 2 ∧
    annualTest 2 true ∧ annualTest 2 false ∧
    (¬ ∃ f : Site → Option Site, ∀ c o, f o = assignment c o) := by
  refine ⟨rfl,rfl,rfl,(comparison.1 _).mpr rfl,(comparison.2.1 _).mpr rfl,?_⟩
  rw [paired_iff (fun _ o => o) assignment]
  exact fun h => (by decide : assignment true 3 ≠ assignment false 3) (h true 3 false 3 rfl)

theorem damp_block :
    (∀ long low, WBCore.answers WBMoreNotes3.notes03G[1]
      (includeIf long "湿久浊凝" ++ includeIf low "至下焦") =
        includeIf (long && low) "气伤且阻") ∧
    WBCore.answers WB03G.paths[1] ["气伤且阻","二便不通"] = [] ∧
    WBCore.answers WB03G.paths[1] ["湿凝气阻","三焦俱闭","二便不通"] = ["半硫丸"] := by decide

theorem different_paths :
    let yin := (run SWMore29.movementRules [⟨.subject,"阴气"⟩]).map Fact.label
    let yang := (run SWMore29.movementRules [⟨.subject,"阳气"⟩]).map Fact.label
    yin = ["从足至头","循臂至指端"] ∧ yang = ["从手至头","下至足"] ∧ yin ≠ yang ∧
    (⟨.effect,"上先受"⟩ : Fact) ∈ run SWMore29.movementRules [⟨.context,"伤风"⟩] ∧
    (⟨.effect,"下先受"⟩ : Fact) ∈ run SWMore29.movementRules [⟨.context,"伤湿"⟩] := by decide

/-- 独立于病名的时序试验。两处首次见证已知，在第二处仍见时评估。
初见同时、转属而前证仍在、转属而前证已罢分开。 -/
def timing (a b : Nat) (still : Bool) :=
  (decide (a = b), decide (a < b) && still, decide (a < b) && !still)

theorem time_minimum (a b c d : Nat) (s t : Bool) (h : a ≤ b) (k : c ≤ d) :
    timing a b s = timing c d t ↔
    ((a = b ↔ c = d) ∧ (a < b → s = t)) := by
  by_cases i : a = b <;> by_cases j : c = d
  · subst b; subst d; simp [timing]
  · subst b; simp [timing,j]
  · subst d; simp [timing,i]
  · have l := Nat.lt_of_le_of_ne h i
    have m := Nat.lt_of_le_of_ne k j
    simp [timing,i,j,l,m]

theorem timing_loss :
    timing 1 1 true ≠ timing 0 1 true ∧
    timing 0 1 true ≠ timing 0 1 false ∧ timing 0 1 true = timing 1 2 true := by decide

/-- 仅读取旧表中每行完整的并列与择一条件，保留处置和命名各自的结论。 -/
def localAnswers (rules : List SHCore.Branch) (g : List String) :=
  (rules.filter fun r => r.groups.all fun opts => opts.any g.contains).map (·.claim)

def pairNotes (combined : Bool) :=
  [if combined then "太阳少阳合病" else "太阳少阳并病","心下硬","颈项强","眩","自下利","呕"]

theorem composite_cases :
    localAnswers SH07C.readings (pairNotes true) = ["黄芩汤","黄芩加半夏生姜汤"] ∧
    localAnswers SH07C.readings (pairNotes false) = ["慎勿下"] ∧
    localAnswers SH07C.readings ["太阳病","少阳病","心下硬","颈项强","眩","自下利","呕"] = [] ∧
    localAnswers SH06A.readings ["二阳并病","太阳证不罢"] = ["不可下，可小发汗"] ∧
    localAnswers (SH08C.readings.filter (fun r => r.groups.contains ["二阳并病"])) ["二阳并病","太阳证罢","但潮热","手足汗出","便难","谵语"] =
      ["宜大承气汤"] := by decide

def combineTry (strict : Bool) (a b : Nat) (still diarrhea vomiting : Bool) :=
  ((timing a b still).1 && SHMore.vomiting strict diarrhea vomiting,
   (timing a b still).2.1)

theorem inherited (a b : Nat) (s d v : Bool) :
    combineTry true a b s d v ≠ combineTry false a b s d v ↔
    a = b ∧ d = false ∧ v = true := by
  by_cases h : a = b <;> cases d <;> cases v <;>
    simp [combineTry,timing,SHMore.vomiting,h]

theorem conditional_conflict :
    SHMore.joint True True True False True ∧
    (¬∃ p v n h a : Prop, SHMore.joint p v n h a ∧ n ∧ (p → h)) :=
  ⟨SHMore.bothPredictions.1,fun ⟨_,_,_,_,_,j,no,link⟩ => SHMore.exceptionConflict j no link⟩

/-- 两行经局部解释后共用手足汗出一词，整表按词查找会额外带出第208条。 -/
theorem pooling :
    localAnswers SH08C.readings ["二阳并病","太阳证罢","但潮热","手足汗出","便难","谵语"] =
      ["便已硬，大承气汤","宜大承气汤"] ∧
    localAnswers SH08C.readings ["手足汗出"] = ["便已硬，大承气汤"] ∧
    localAnswers (SH08C.readings.filter (fun r => r.groups.contains ["二阳并病"]))
      ["手足汗出"] = [] := by decide

/-- “两虚相感”与“入”各保留一项。已获及时救助与否另问。 -/
def vulnerability (body sky meet enter : Bool) :=
  let g : List Fact := includeIf body ⟨.context,"身虚"⟩ ++ includeIf sky ⟨.context,"天虚"⟩ ++
    includeIf meet ⟨.context,"两虚相感"⟩ ++ includeIf enter ⟨.event,"入"⟩
  (run SWMore25.sequenceRules g).contains ⟨.effect,"伤五脏"⟩

theorem prerequisites :
    ∀ b s m e, vulnerability b s m e = (b && s && m && e) := by decide

/-- 急救能否阻断既定后果的两读。此处“工候救之”是已发生的事件。 -/
def rescued (wait body sky meet enter help : Bool) :=
  vulnerability body sky meet enter && !(wait && help)

theorem rescue_scope :
    ∀ b s m e h, rescued true b s m e h ≠ rescued false b s m e h ↔
      b ∧ s ∧ m ∧ e ∧ h := by decide

def colour (i : Site) := ["青色","赤色","黄色","白色","黑色"][i.val]?.getD ""

def vulnerabilityTest (d i : Site) :=
  LSMore.answers LSMore.constitution ["薄皮弱肉",colour (advance d i)] ==
    [("不胜",season i ++ "之虚风")]

theorem fourth_reference :
    (∀ i, vulnerabilityTest 2 i ↔ i ≠ 2) ∧
    (∀ d, (ring.filter (vulnerabilityTest d)).length = 4 ↔ d = 2) ∧
    (∀ i, LSMore.answers LSMore.constitution [colour i] = []) ∧
    LSMore.answers LSMore.constitution ["薄皮弱肉","黑色"] = [] ∧
    LSMore.answers LSMore.constitution ["长夏虚风","皮薄肉不坚","色不一"] = [("所述","病")] ∧
    LSMore.answers LSMore.constitution ["长夏虚风","皮厚","肌肉坚"] = [("所述","不病")] := by decide

end MedicalHarness.Unified.Influence
