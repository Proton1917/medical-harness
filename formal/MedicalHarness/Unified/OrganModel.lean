import MedicalHarness.Unified.BodyFunction
import MedicalHarness.Unified.Expansion
import MedicalHarness.Unified.PhaseSynthesis
import MedicalHarness.Unified.Multiplicity
import MedicalHarness.Unified.Measurement
import MedicalHarness.Studies.LS50
import MedicalHarness.Studies.NJ69
import MedicalHarness.Studies.NJ75
import MedicalHarness.Studies.SWMore60

/-! 初始资料用各篇原表的局部地址。只有验证所藏、脏名、经名及各项有向关系以后，
    才把地址约化成一个受查脏和一个问题方向。问题方向不代表患者已经接受治疗。 -/
namespace MedicalHarness.Unified.OrganModel
open MedicalHarness.Studies NJCore Mechanism PhaseSynthesis Multiplicity.Channels
open Expansion.Tastes (five nameT taste)
open BodyFunction (swDuties)
set_option maxRecDepth 4096

/-! 一、核对本体与关系。保留《灵兰秘典论》脾胃合称和《四十二难》肾两枚合重。 -/

def weight (variant : Bool) (i : Site) :=
  (NJ42.weights (if variant then 2 else 4))[i.val]?.getD 0

def kept := five "魂" "神" "意" "魄" "志"
def stores (i : Site) := (applyTable NJ30.features [organ i,"所藏"]).drop 5
def office (i : Site) := if i = 2 then "脾胃" else organ i
def partner (i : Site) := NJ36.related[i.val]?.getD ""
def symptoms (i : Site) := NJ16.patterns[i.val]?.getD []

theorem body_tables :
    NJ36.viscera = ring.map organ ∧
    ring.map (fun i => (weight false i, weight true i, kept i)) =
      [(68,36,"魂"),(12,12,"神"),(35,35,"意"),(51,51,"魄"),(17,17,"志")] ∧
    ring.map stores = [["魂"],["神"],["意","智"],["魄"],["精","志"]] ∧
    ring.map (fun i => swDuties (office i)) =
      [["谋虑出"],["神明出"],["五味出"],["治节出"],["伎巧出"]] ∧
    swDuties "脾" = [] ∧
    (∀ i j, organ i ∈ applyTable NJ30.offices [partner j] ↔ i = j) ∧
    (∀ i j, kept i ∈ stores j ↔ i = j) ∧
    (∀ i j, (symptoms i).head? = some (organ j ++ "脉") ↔ i = j) := by decide

theorem variant_key :
    (∀ a b i j, weight a i = weight b j ↔ i = j ∧ (i ≠ 0 ∨ a = b)) ∧
    (∀ i j, swDuties (office i) = swDuties (office j) ↔ i = j) ∧
    (∀ i, stores i = [kept i] ↔ i ≠ 2 ∧ i ≠ 4) := by decide

/-- 三十三难在同一“得水”问题上直接区别脏和所象。 -/
theorem image_not_identity :
    applyTable NJ30.water ["肝","得水"] ≠ applyTable NJ30.water ["木","得水"] ∧
    applyTable NJ30.water ["肺","得水"] ≠ applyTable NJ30.water ["金","得水"] ∧
    applyTable NJ30.water ["肝","熟后"] ≠ applyTable NJ30.water ["肝","得水"] := by
  decide

/-- 脉口与人迎共用级、手足二项。第六对仍保留独立的手心主和手少阳。 -/
abbrev Slot := Grade × Bool

def seat : Option Site → Slot
  | none => (0,true)
  | some i => five ((0,false) : Slot) (1,true) (2,false) (2,true) (1,false) i

def station (i : Site) := band (seat (some i)).1 (seat (some i)).2
def title (yang : Bool) (s : Slot) := channel yang s.1 s.2
def original (yang : Bool) (s : Slot) := (LS47.pick yang s.2 (s.1.val+1)).getD ""
def ends (yang : Bool) (s : Slot) :=
  (LS50.pathways.lookup (original yang s)).getD ("","")
def entry (yang : Bool) (s : Slot) :=
  (LS10.channels[routes.idxOf (yang,s.1,s.2)]?).getD default
def source (s : Slot) := (entry false s).source

theorem six_pairs :
    (∀ s : Slot, ∃ a, seat a = s) ∧ (∀ a b, seat a = seat b ↔ a = b) ∧
    (∀ y s, (y,s) ∈ routes ∧ LS50.pathways.lookup (original y s) = some (ends y s)) ∧
    (∀ y z s t, original y s = original z t ↔ y = z ∧ s = t) ∧
    (∀ i s, source s = Expansion.Tastes.organ i ↔ s = seat (some i)) ∧
    (∀ i, (entry true (seat (some i))).label = partner i ++ title true (seat (some i))) ∧
    source (seat none) = "脈" ∧ (entry true (seat none)).label = "三焦手少阳" := by
  refine ⟨?_,?_,?_,?_,?_,by decide,by decide,by decide⟩
  · rintro ⟨g,h⟩
    have c : ∀ g h, seat none = (g,h) ∨ ∃ i, seat (some i) = (g,h) := by decide
    rcases c g h with e|⟨i,e⟩
    · exact ⟨none,e⟩
    · exact ⟨_,e⟩
  · have a : ∀ i, seat (some i) ≠ seat none := by decide
    have b : ∀ i j, seat (some i) = seat (some j) ↔ i = j := by decide
    intro x y
    cases x <;> cases y <;> simp [a,b,Ne.symm (a _)]
  · rintro y ⟨g,h⟩
    exact (by decide : ∀ y g h, (y,g,h) ∈ routes ∧
        LS50.pathways.lookup (original y (g,h)) = some (ends y (g,h))) y g h
  · rintro y z ⟨g,h⟩ ⟨k,l⟩
    exact (by decide : ∀ y z g h k l, original y (g,h) = original z (k,l) ↔
      y = z ∧ (g,h) = (k,l)) y z g h k l
  · rintro i ⟨g,h⟩
    exact (by decide : ∀ i g h, source (g,h) = Expansion.Tastes.organ i ↔
      (g,h) = seat (some i)) i g h

theorem from_channel (i : Site) (yang : Bool) :
    let s := seat (some i)
    Local yang s.1 s.2 (group yang s.1) (title yang s) (station i) := by
  exact onto_each.1 ..

theorem root_and_tip :
    (∀ i j, (ends false (seat (some i))).1 = (ends false (seat (some j))).1 ↔ i = j) ∧
    (∀ i j, (ends false (seat (some i))).2 = (ends false (seat (some j))).2 ↔
      i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
    ring.map station = [0,0,1,2,2] ∧
    (∀ i, (ends false (seat (some i))).2 = "背俞也" ↔ station i = 0) ∧
    (∀ i, station i = 2 ↔ i = 3 ∨ i = 4) ∧
    (∀ i, station i = 1 ↔ i = 2) := by decide

/-- 水病本末与足少阴标本共用肾这项指向，所问位置保留在各自的表中。 -/
theorem water_scope :
    SWCore.run SWMore60.sourceRules [⟨.subject,"少阴"⟩] =
      [⟨.relation,"冬脉"⟩,⟨.relation,"本" ++ organ 4⟩,⟨.relation,"末" ++ organ 3⟩] ∧
    (entry false (seat (some 4))).segments.flatten.contains "屬腎" ∧
    (entry false (seat (some 4))).segments.flatten.contains "入肺中" ∧
    ends false (seat (some 4)) = ("內踝下上三寸中","背俞與舌下兩脈也") ∧
    station 4 = station 3 ∧ (seat (some 4)).1 = (seat (some 1)).1 ∧
    station 4 ≠ station 1 ∧
    ends false (seat (some 4)) ≠ ends false (seat (some 1)) := by decide

theorem heart_pain :
    heartTokens =
      [((false,seat (some 1)),true,false,"心"),((false,seat (some 4)),false,true,"腎"),
       ((false,seat none),false,true,"脈")] ∧
    (∀ i, "心痛" ∈ symptoms i ↔ i = 1) ∧
    (∀ i, NJ16.verdict (symptoms i) ["心痛"] [] = none) ∧
    applyTable NJ22.order ["心痛"] = [] := by decide


/-! 二、由局部表的独立约束求共同模型。以下两种补泻只比较同向问题，
    不把经法变成服食法。待问者先给方向，虚实是否满足另查。 -/

abbrev Query := Site × Bool
def flavor (x : Query) := Expansion.Tastes.row (if x.2 then 4 else 5) x.1
def address (x : Query) := if x.2 then threat 1 x.1 else Generates x.1
def givenTaste (x : Query) (t : Site) :=
  (Expansion.Tastes.organ x.1,taste t) ∈ Expansion.Tastes.pairs (if x.2 then 4 else 5)
def byChild (x : Query) (t : Site) :=
  (if x.2 then (organ t,organ x.1) else (organ x.1,organ t)) ∈ NJ53.nourishes

def readAt (i : Site) (role : String) (j : Site) :=
  (⟨.relation,role ++ organ j⟩ : SWCore.Fact) ∈ receiving i

theorem readings :
    (∀ i j, readAt i "受" j ↔ j = Generates i) ∧
    (∀ i j, readAt i "传" j ↔ j = Controls i) ∧
    (∀ i j, readAt i "舍" j ↔ j = threat 1 i) ∧
    (∀ i j, (Expansion.Tastes.organ i,taste j) ∈ LS56.forbidden ↔ j = threat 2 i) ∧
    (∀ i d j, givenTaste (i,d) j ↔ j = flavor (i,d)) ∧
    (∀ i d j, byChild (i,d) j ↔ j = address (i,d)) := by
  unfold readAt givenTaste byChild
  decide

/-- 形体、所藏、受病假例、经脉与其余问题，先各用本表的地址。 -/
structure Ledger where
  body : Site
  duty : Site
  patient : Site
  branch : Slot
  receives : Site
  transmits : Site
  stays : Site
  avoid : Site
  supplement : Bool
  food : Site
  aim : Site
  deriving DecidableEq

/-- 对应先由原文判定。下式没有给出公共编码或任何幂次关系。 -/
def Aligned (l : Ledger) :=
  kept l.body ∈ stores l.duty ∧
  (symptoms l.patient).head? = some (organ l.duty ++ "脉") ∧
  source l.branch = Expansion.Tastes.organ l.patient ∧
  readAt l.patient "受" l.receives ∧ readAt l.patient "传" l.transmits ∧
  readAt l.patient "舍" l.stays ∧
  (Expansion.Tastes.organ l.patient,taste l.avoid) ∈ LS56.forbidden ∧
  givenTaste (l.patient,l.supplement) l.food ∧ byChild (l.patient,l.supplement) l.aim

def focus (l : Ledger) : Query := (l.patient,l.supplement)

/-- 只用一套所胜函数。受、传、舍、禁味和两种经法目标共用其幂。 -/
def project (f : Map5) (x : Query) : Ledger :=
  let (i,d) := x
  ⟨i,i,i,seat (some i), f (f (f i)), f i, f (f i), f (f (f (f i))),
    d,flavor x,if d then f (f i) else f (f (f i))⟩

def canonical (x : Query) : Ledger :=
  ⟨x.1,x.1,x.1,seat (some x.1),Generates x.1,Controls x.1,threat 1 x.1,
    threat 2 x.1,x.2,flavor x,address x⟩

theorem one_parameter (f : Map5) (law : agreesWith NJ53.overcomes f) :
    project f = canonical ∧ readback f ∧
    (∀ i j, (organ i,organ j) ∈ NJ53.nourishes ↔ j = f (f (f i))) := by
  refine ⟨?_,generated f law,?_⟩
  · rw [(no_unseen_edges _).mp law]
    funext x
    exact (by decide : ∀ i d, project Controls (i,d) = canonical (i,d)) x.1 x.2
  · rw [(no_unseen_edges _).mp law]
    decide

theorem equations (l : Ledger) : Aligned l ↔ l = canonical (focus l) := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := body_tables
  obtain ⟨_,_,_,_,c,_⟩ := six_pairs
  obtain ⟨u,v,w,t,g,h⟩ := readings
  simp only [Aligned,a,b,c,u,v,w,t,g,h]
  rcases l with ⟨i,j,k,s,r,p,m,z,d,y,e⟩
  simp [canonical,focus]
  grind

/-- 正向读回、逆向恢复。模型类、反例和任意局部问句均可逐项往返。 -/
theorem joint_exact (f : Map5) (law : agreesWith NJ53.overcomes f) :
    (∀ x, Aligned (project f x) ∧ focus (project f x) = x) ∧
    (∀ l, Aligned l ↔ l = project f (focus l)) := by
  rw [(one_parameter f law).1]
  exact ⟨fun _ => ⟨(equations _).mpr rfl,rfl⟩,equations⟩

theorem all_questions (f : Map5) (law : agreesWith NJ53.overcomes f)
    (q : Ledger → Prop) :
    (∀ l, Aligned l → q l) ↔ ∀ x, q (project f x) := by
  obtain ⟨a,b⟩ := joint_exact f law
  have rows := Core.projection Aligned (fun _ => True) (project f)
    (fun x _ => (a x).1) (fun l h => ⟨focus l,trivial,((b l).mp h).symm⟩)
  simpa only [true_implies] using Core.forall_iff rows q

/-- 对任何局部问题，只需逐一解出其投影原像。这个判据亦适用于带多项条件的问题。 -/
theorem conservative {A : Type} (f : Map5) (law : agreesWith NJ53.overcomes f)
    (view : Ledger → A) (localSet : A → Prop)
    (onto : ∀ a, localSet a ↔ ∃ x, view (project f x) = a) (q : A → Prop) :
    (∀ l, Aligned l → q (view l)) ↔ ∀ a, localSet a → q a := by
  rw [all_questions f law]
  have columns : Global.ExactProjection localSet (fun _ => True) (view ∘ project f) := by
    simpa only [Global.ExactProjection,true_and,Function.comp_apply] using onto
  simpa only [true_implies,Function.comp_apply] using (Core.forall_iff columns q).symm

/-- 形体、功能、假例、五条阴经及五个位址均可取遍。味和目标各自可连同方向恢复。
    四项相对位的投影也保留全部五值，受与舍没有颠倒。 -/
theorem onto_tables (f : Map5) (law : agreesWith NJ53.overcomes f) :
    (∀ i d, ∃ x, (project f x).body = i ∧ (project f x).duty = i ∧
      (project f x).patient = i ∧ (project f x).branch = seat (some i) ∧
      (project f x).supplement = d) ∧
    (∀ i d, ∃ j, (project f (j,d)).food = i) ∧
    (∀ i d, ∃ j, (project f (j,d)).aim = i) ∧
    (∀ i, (∃ j, (project f (j,true)).receives = i) ∧
      (∃ j, (project f (j,true)).transmits = i) ∧
      (∃ j, (project f (j,true)).stays = i) ∧
      (∃ j, (project f (j,true)).avoid = i)) := by
  rw [(one_parameter f law).1]
  exact ⟨fun i d => ⟨(i,d),rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide⟩

theorem global_parameter {I : Type} (a : I → Ledger) :
    (∃ f : Map5, agreesWith NJ53.overcomes f ∧ ∃ x : I → Query, ∀ i, a i = project f (x i)) ↔
    ∀ i, Aligned (a i) := by
  constructor
  · rintro ⟨f,h,x,e⟩ i
    rw [e i]
    exact ((joint_exact f h).1 _).1
  · intro h
    have law : agreesWith NJ53.overcomes Controls := basis.2.2.2.1
    exact ⟨Controls,law,focus ∘ a,fun i => (joint_exact _ law).2 _ |>.mp (h i)⟩


/-! 三、《难经》十八、二十四、六十四、六十九、七十九难的不同坐标。 -/

def severe (i : Site) :=
  [(YearReading.stem[stem false i]?.getD "") ++ "笃",
   (YearReading.stem[stem true i]?.getD "") ++ "死"]

def datePair (s : Slot) := (applyTable NJ22.signs [title false s ++ "气绝"]).drop 3

theorem day_key :
    (∀ i t, datePair (seat (some i)) = severe t ↔
      (Expansion.Tastes.organ i,taste t) ∈ LS56.forbidden) ∧
    (∀ i, datePair (seat (some i)) = severe (threat 2 i)) ∧
    datePair (seat none) = [] ∧
    (∀ t, severe t ≠ []) := by decide

theorem joint_days (l : Ledger) (e : Aligned l) :
    datePair l.branch = severe l.avoid ∧
    l.avoid ≠ l.transmits ∧ l.avoid ≠ l.aim ∧
    l.aim = (if l.supplement then l.stays else l.receives) ∧
    (l.avoid = l.food ↔ l.supplement = true ∧ (l.patient = 0 ∨ l.patient = 1)) := by
  rw [(equations l).mp e]
  generalize focus l = x
  rcases x with ⟨i,d⟩
  exact (by decide : ∀ i d, let m := canonical (i,d)
    datePair m.branch = severe m.avoid ∧
    m.avoid ≠ m.transmits ∧ m.avoid ≠ m.aim ∧
    m.aim = (if m.supplement then m.stays else m.receives) ∧
    (m.avoid = m.food ↔ m.supplement = true ∧ (m.patient = 0 ∨ m.patient = 1))) i d

/-- 五行是比较位置。十八难两个火位复用一项，未将手心主并成手少阴。 -/
def element := five "木" "火" "土" "金" "水"
def phase (s : Slot) : Site :=
  if s.2 then [1,1,3][s.1.val]?.getD 0 else [0,4,2][s.1.val]?.getD 0
def firstIn (b : Grade) : Site := [0,1,3][b.val]?.getD 0
def point (i : Site) := NJ62.five[i.val]?.getD ""
def indexed (yang : Bool) (i : Site) := applyTable NJ62.pairs [if yang then "阳" else "阴",point i]

theorem point_tables :
    (∀ i, phase (seat (some i)) = i) ∧ phase (seat none) = 1 ∧
    (∀ i, indexed false i = [element i] ∧ indexed true i = [element (threat 2 i)]) ∧
    (∀ i j, indexed false i = indexed false j ↔ i = j) ∧
    (∀ i j, indexed false i = indexed true j ↔ j = Controls i) ∧
    (∀ i, applyTable NJ69.times [if i = 2 then "季夏" else season i] =
      [point i,organ i]) := by decide

theorem phase_bands :
    (∀ b, (NJ16.sections[3+b.val]?.map (fun p => p.2.head?)) =
      some (some (element (firstIn b) ++ "生" ++ element (Generates (firstIn b))))) ∧
    (∀ g h b, title false (g,h) ∈ inBand b ↔ b = band g h) ∧
    (∀ g h b, title true (g,h) ∈ inBand b ↔ b = band g h) ∧
    (∀ b i, (∃ g h, band g h = b ∧ phase (g,h) = i) ↔
      i = firstIn b ∨ i = Generates (firstIn b)) ∧
    (∀ g h k l, band g h = band k l → phase (g,h) = phase (k,l) →
      g = k ∧ h = l) := by decide

/-- 补为真，泻为假。保留手心主经和井俞的原读数。 -/
def heartUse (d : Bool) (i : Site) := applyTable NJ78.meet
  ["心病",(if d then "补" else "泻") ++ title false (seat none) ++ point i]

theorem heart_example :
    (∀ d i, (heartUse d i ≠ [] ↔ i = address (1,d)) ∧
      (heartUse d i ≠ [] ↔ indexed false i = [element (address (1,d))])) ∧
    (∀ d, (applyTable NJ78.meet (heartUse d (address (1,d)))) =
      [if d then "补母" else "泻子"]) ∧
    (∀ d s, Measurement.heartAnswer d s = heartUse (!d) (if s then 2 else 0)) ∧
    (∀ d, indexed true (address (1,d)) ≠ [element (address (1,d))]) ∧
    (∀ d, seat none ≠ seat (some (address (1,d)))) ∧
    title false (seat none) ≠ title false (seat (some 1)) ∧
    phase (seat none) = phase (seat (some 1)) := by decide

/-- 一个问题可附上五行位置相同的阴经。只是比较表的参数，不推定各经临床同用。 -/
abbrev Index := Slot × Bool
def related (z : Index) : Query := (phase z.1,z.2)
def strip (z : Index) := band z.1.1 z.1.2
def asBody (x : Query) : Index := (seat (some x.1),x.2)
def answers (z : Index) := (strip z,address (related z))

theorem relation_fibres (x : Query) (z : Index) :
    related z = x ↔ z = asBody x ∨ (x.1 = 1 ∧ z = (seat none,x.2)) := by
  obtain ⟨⟨g,h⟩,d⟩ := z
  exact (by decide : ∀ i e g h d, related ((g,h),d) = (i,e) ↔
    ((g,h),d) = asBody (i,e) ∨ (i = 1 ∧ ((g,h),d) = (seat none,e))) x.1 x.2 g h d

def available (i t : Site) := t = address (i,true) ∨ t = address (i,false)

/-- 任意两相的四目的互异，恰是相邻。缺位与前相的禁味同位，反过来定出次序。 -/
theorem recover_order :
    (∀ i j, [address (i,true),address (i,false),address (j,true),address (j,false)].Nodup ↔
      j = Generates i ∨ i = Generates j) ∧
    (∀ i j, (∀ t, (available i t ∨ available j t) ↔
      (Expansion.Tastes.organ i,taste t) ∉ LS56.forbidden) ↔ j = Generates i) := by
  unfold available
  decide

/-- 手心主保留在中部。同部内用四个不同的母子位，直接还原原来的经对和问题方向。 -/
def recover (b : Grade) (t : Site) : Option Index :=
  let a := firstIn b
  let u := if b = 1 then seat none else seat (some a)
  let v := seat (some (Generates a))
  if t = threat 1 a then some (u,true)
  else if t = a then some (v,true)
  else if t = Generates a then some (u,false)
  else if t = Controls a then some (v,false)
  else none

theorem inverse (b : Grade) (t : Site) (z : Index) :
    (recover b t = some z ↔ answers z = (b,t)) ∧
    (recover b t = none ↔ (Expansion.Tastes.organ (firstIn b),taste t) ∈ LS56.forbidden) := by
  obtain ⟨⟨g,h⟩,d⟩ := z
  exact ⟨(by decide : ∀ b t g h d, recover b t = some ((g,h),d) ↔
    answers ((g,h),d) = (b,t)) b t g h d,
    (by decide : ∀ b t, recover b t = none ↔
      (Expansion.Tastes.organ (firstIn b),taste t) ∈ LS56.forbidden) b t⟩

theorem complete_image (b : Grade) (t : Site) :
    (∃ z, answers z = (b,t)) ↔ t ≠ threat 2 (firstIn b) := by
  have e := (inverse b t (asBody (0,true))).2.trans (readings.2.2.2.1 _ _)
  constructor
  · rintro ⟨z,h⟩ n
    have bad := (e.mpr n).symm.trans ((inverse _ _ _).1.mpr h)
    cases bad
  · intro n
    cases v : recover b t with
    | none => exact (n (e.mp v)).elim
    | some z => exact ⟨z,(inverse b t z).1.mp v⟩

theorem signs_unique (z w : Index) : answers z = answers w ↔ z = w := by
  constructor
  · intro h
    have e := (inverse (answers w).1 (answers w).2 z).1.mpr h
    exact Option.some.inj (e.symm.trans ((inverse _ _ w).1.mpr rfl))
  · exact congrArg answers

/-- 由两项记录重建联合账，包括所藏、形量、经脉病候、受传舍、禁味及补泻两表。
    反向保留整个问题，不止保留是否存在一个答案。 -/
theorem lift_all (f : Map5) (law : agreesWith NJ53.overcomes f) (b : Grade) (t : Site)
    (q : Ledger → Index → Prop) :
    (∃ l z, Aligned l ∧ focus l = related z ∧ answers z = (b,t) ∧ q l z) ↔
      ∃ z, recover b t = some z ∧ q (project f (related z)) z := by
  obtain ⟨a,k⟩ := joint_exact f law
  constructor
  · rintro ⟨l,z,u,v,w,h⟩
    rw [(k l).mp u,v] at h
    exact ⟨z,(inverse _ _ _).1.mpr w,h⟩
  · rintro ⟨z,e,h⟩
    exact ⟨_,z,(a _).1,(a _).2,(inverse _ _ _).1.mp e,h⟩


/-! 四、缺项与压缩。区分一个五脏问题与保留手心主的六对经脉问题。 -/

def pair (x : Query) := (flavor x,address x)
def lower (i : Site) := decide (station i = 2)
def two (i : Site) := (Expansion.Tastes.row 4 i,Expansion.Tastes.row 5 i)

/-- 十个五脏问题只给七种联合回答。两项读数都相同的异问恰为下列三对及倒序。 -/
theorem collisions :
    (∀ i j, pair (i,true) = pair (j,false) ↔
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 2)) ∧
    (∀ i j d, flavor (i,d) = flavor (j,d) ↔ i = j) ∧
    (∀ i j d, address (i,d) = address (j,d) ↔ i = j) ∧
    (((ring.map fun i => pair (i,true)) ++
      (ring.map fun i => pair (i,false))).eraseDups.length = 7) ∧
    (∀ i j, two i = two j ↔ i = j) := by decide

/-- 任意附加读数要补足缺口，必须且只须分开三对。 -/
def Separates {A : Type} (c : Site → A) :=
  ∀ x y : Query, pair x = pair y → c x.1 = c y.1 → x = y

theorem three_cuts {A : Type} (c : Site → A) :
    Separates c ↔ c 0 ≠ c 3 ∧ c 1 ≠ c 4 ∧ c 4 ≠ c 2 := by
  constructor
  · intro h
    refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
    · exact (by decide : true ≠ false) (congrArg Prod.snd (h (0,true) (3,false) rfl e))
    · exact (by decide : true ≠ false) (congrArg Prod.snd (h (1,true) (4,false) rfl e))
    · exact (by decide : true ≠ false) (congrArg Prod.snd (h (4,true) (2,false) rfl e))
  · rintro ⟨a,b,k⟩
    have cross : ∀ i j, pair (i,true) = pair (j,false) → c i = c j → False := by
      intro i j e u
      rcases (collisions.1 i j).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a u
      · exact b u
      · exact k u
    rintro ⟨i,d⟩ ⟨j,e⟩ p t
    by_cases q : d = e
    · subst e
      exact Prod.ext ((collisions.2.1 i j d).mp (congrArg Prod.fst p)) rfl
    · cases d <;> cases e
      · exact (q rfl).elim
      · exact (cross j i p.symm t.symm).elim
      · exact (cross i j p t).elim
      · exact (q rfl).elim

theorem unique_question (c : Grade → Bool) :
    Separates (c ∘ station) ↔ c 0 = c 1 ∧ c 1 ≠ c 2 := by
  rw [three_cuts]
  change (c 0 ≠ c 2 ∧ c 0 ≠ c 2 ∧ c 2 ≠ c 1) ↔ _
  cases c 0 <;> cases c 1 <;> cases c 2 <;> decide

theorem lower_is_enough :
    Separates lower ∧ ¬Separates (fun i => (seat (some i)).1) ∧
    ¬Separates (fun i => (seat (some i)).2) ∧
    (∀ z : Index, (strip z = 2) ↔ lower (related z).1 = true) ∧
    (∀ d, related (seat none,d) = related (seat (some 1),d) ∧
      (seat none,d) ≠ (seat (some 1),d)) := by
  refine ⟨(three_cuts _).mpr (by decide),?_,?_,?_,by decide⟩
  · rw [three_cuts]; decide
  · rw [three_cuts]; decide
  · rintro ⟨⟨g,h⟩,d⟩
    exact (by decide : ∀ g h d, strip ((g,h),d) = 2 ↔ lower (related ((g,h),d)).1 = true) g h d

/-- 将经对折到五行位，目标与三部同读仍可恢复；只看味与三部，手心主会新增一处碰撞。 -/
theorem channel_loss :
    (∀ i j d e, station i = station j → flavor (i,d) = flavor (j,e) → i = j ∧ d = e) ∧
    strip (seat none,false) = strip (seat (some 2),true) ∧
    flavor (related (seat none,false)) = flavor (related (seat (some 2),true)) ∧
    address (related (seat none,false)) ≠ address (related (seat (some 2),true)) ∧
    (∀ i (d : Bool), phase (seat (some i)) = 1 → (seat (some i),d) ≠ (seat none,d)) := by
  decide

/-- 单取母子位时，五个位置的冲突构成一个奇环。单取味时，心、脾、肾构成三角。
    无论如何设计一个二值的脏位读数，都有不能分开的一对。 -/
def EnoughWith {A : Type} (c : Site → A) (f : Query → Site) :=
  ∀ x y, f x = f y → c x.1 = c y.1 → x = y

theorem need_three (c : Site → Bool) :
    ¬EnoughWith c address ∧ ¬EnoughWith c flavor := by
  have bad : ∀ a b u d e : Bool, ¬(a ≠ u ∧ u ≠ e ∧ e ≠ b ∧ b ≠ d ∧ d ≠ a) := by
    decide
  have triangle : ∀ a b d : Bool, ¬(a ≠ b ∧ b ≠ d ∧ d ≠ a) := by decide
  constructor
  · intro h
    have edge (i : Site) : c i ≠ c (Controls i) := by
      intro e
      have r : ∀ j, address (j,false) = address (Controls j,true) := by decide
      exact Bool.false_ne_true (congrArg Prod.snd (h _ _ (r i) e))
    exact bad (c 0) (c 1) (c 2) (c 3) (c 4) ⟨edge 0,edge 2,edge 4,edge 1,edge 3⟩
  · intro h
    exact triangle (c 1) (c 2) (c 4)
      ⟨fun e => Bool.false_ne_true (congrArg Prod.snd (h (1,false) (2,true) rfl e)),
       fun e => Bool.false_ne_true (congrArg Prod.snd (h (2,false) (4,true) rfl e)),
       fun e => Bool.false_ne_true (congrArg Prod.snd (h (4,false) (1,true) rfl e))⟩

theorem attained_three : EnoughWith station address ∧ EnoughWith station flavor := by
  constructor
  · rintro ⟨i,d⟩ ⟨j,e⟩ a h
    exact (by decide : ∀ i d j e, address (i,d) = address (j,e) → station i = station j →
      (i,d) = (j,e)) i d j e a h
  · rintro ⟨i,d⟩ ⟨j,e⟩ a h
    exact Prod.ext (channel_loss.1 i j d e h a).1 (channel_loss.1 i j d e h a).2

/-- 若另把取本经许可作为第三问而仍不记录分支，只靠目标和脏位附加信息，
    任意两脏均可共用一个目标，故附加读数必须分开全部五脏。 -/
def within (i t : Site) := available i t ∨ i = t

theorem neutral_requires_five {A : Type} (c : Site → A) :
    (∀ i j t, within i t → within j t → c i = c j → i = j) ↔
      Function.Injective c := by
  have overlap : ∀ i j, ∃ t, within i t ∧ within j t := by
    unfold within available
    decide
  constructor
  · intro h i j e
    obtain ⟨t,a,b⟩ := overlap i j
    exact h i j t a b e
  · exact fun h _ _ _ _ _ e => h e


/-! 五、把查表带回同一份资料。原文的受病条件、经脉病候与所问虚实分别给出。 -/

structure Evidence where
  yes : Terms
  no : Terms
  weak : Option Bool
  full : Option Bool

def given (e : Evidence) (i : Site) := NJ16.verdict (symptoms i) e.yes e.no
def replies (e : Evidence) := applyTable NJ69.mother (NJ69.facts e.weak e.full)
def eligible (e : Evidence) (x : Query) :=
  given e x.1 = some true ∧ (if x.2 then "补其母" else "泻其子") ∈ replies e
def active (e : Evidence) (l : Ledger) := Aligned l ∧ eligible e (focus l)

theorem triggers (e : Evidence) :
    ("补其母" ∈ replies e ↔ e.weak = some true) ∧
    ("泻其子" ∈ replies e ↔ e.full = some true) ∧
    ("自取其经" ∈ replies e ↔ e.weak = some false ∧ e.full = some false) := by
  refine ⟨?_,?_,NJ69.explicitOnly ..⟩ <;> unfold replies <;>
    cases e.weak with
    | none =>
      cases e.full with
      | none => decide
      | some x => cases x <;> decide
    | some a =>
      cases a <;> cases e.full with
      | none => decide
      | some x => cases x <;> decide

/-- 不限制同时支持几项受病归属，也不因表中未记而补否。 -/
theorem patient_exact (f : Map5) (law : agreesWith NJ53.overcomes f) (e : Evidence)
    (l : Ledger) :
    active e l ↔ l = project f (focus l) ∧
      symptoms l.patient ⊆ e.yes ∧
      (if l.supplement then e.weak else e.full) = some true := by
  obtain ⟨w,u,_⟩ := triggers e
  simp only [active,(joint_exact f law).2,eligible,focus,given,NJ16.verdict]
  have t : ∀ b : Bool, ((if b then "补其母" else "泻其子") ∈ replies e ↔
      (if b then e.weak else e.full) = some true) := by
    intro b
    cases b
    · exact u
    · exact w
  rw [t]
  split <;> simp_all

def sample (x : Query) : Evidence := ⟨symptoms x.1,[],some x.2,some (!x.2)⟩

theorem all_active (f : Map5) (law : agreesWith NJ53.overcomes f) (x : Query) :
    active (sample x) (project f x) ∧
    (∀ j, given (sample x) j = some true ↔ j = x.1) ∧
    (∀ s ∈ symptoms x.1,
      given { sample x with yes := (symptoms x.1).erase s } x.1 = none) := by
  rw [(one_parameter f law).1, patient_exact f law,(one_parameter f law).1]
  refine ⟨⟨rfl, List.Subset.refl _,?_⟩,?_,?_⟩
  · rcases x with ⟨i,d⟩
    cases d <;> rfl
  · exact (by decide : ∀ i d j, given (sample (i,d)) j = some true ↔ j = i) x.1 x.2
  · exact (by decide : ∀ i d, ∀ s ∈ symptoms i,
      given { sample (i,d) with yes := (symptoms i).erase s } i = none) x.1 x.2

theorem patient_ambiguous :
    let e := sample (1,true)
    let u := sample (1,false)
    e.yes = u.yes ∧ e.no = u.no ∧
    (∀ i, given e i = given u i) ∧
    "心痛" ∈ e.yes ∧ "补其母" ∈ replies e ∧ "泻其子" ∈ replies u ∧
    replies {e with weak := none, full := none} = [] ∧
    (∀ d, ¬eligible {e with yes := ["心痛"]} (1,d)) := by
  unfold eligible
  decide

/-- 四十八难三种读数。只选其中明列的各一对输入，八组均是逻辑试验。 -/
def indications (p d k : Bool) := applyTable NJ48.axes
  [if p then "脉濡" else "脉紧牢", if d then "病出" else "病入", if k then "诊濡" else "诊牢"]

theorem axes :
    (∀ p d k, indications p d k =
       [if p then "脉虚" else "脉实", if d then "病虚" else "病实",
        if k then "诊虚" else "诊实"]) ∧
    (∀ p d k, NJ16.verdict (symptoms 1)
      (symptoms 1 ++ indications p d k) [] = some true) ∧
    (∀ b : Bool, applyTable NJ48.relations ["心病","饮食劳倦"] = ["实邪"] ∧
      (if b then "不欲食" else "欲食") ∈ applyTable NJ48.causes
        ["心病","饮食劳倦", if b then "虚" else "实"]) := by decide

/-- 将脉、病、诊中选定的各项都作为同一方向的决定条件。恰可保留三种单项方案及其子集。 -/
theorem directions :
    ∀ a b c : Bool,
    (∀ p d k : Bool, ∃ r : Bool, (a → r = p) ∧ (b → r = d) ∧ (c → r = k)) ↔
      ¬(a ∧ b) ∧ ¬(a ∧ c) ∧ ¬(b ∧ c) := by decide

/-- 七十五难东方实西方虚，水是木之母。若依两脏各自套六十九难，
    泻木之子与泻南相合，补金之母却不会给出补北。 -/
theorem east_west :
    applyTable NJ75.balance ["东方实","西方虚"] =
      ["肝实","肺虚","泻南火","补北水","欲令金不得平木"] ∧
    applyTable NJ78.disease ["肝实","肺虚"] = ["肝木肺金","当知金平木"] ∧
    (∀ i, address (i,false) = 1 ↔ i = 0) ∧
    (∀ i, address (i,true) = 4 ↔ i = 0) ∧
    element (address (3,true)) = "土" ∧ element (address (0,true)) = "水" ∧
    (∀ i, address (i,false) = Generates i ∧
      address (threat 2 i,true) ≠ address (i,true)) := by decide


/-! 六、把三焦模型接入六对经脉。以“正配且合肾”为强读中增加的条件。
    这项试验不把《本藏》的合称自动分配给其中每一成员。 -/

namespace Extension
open BodyFunction (Model Fits Reading Places possible)

variable {A : Type}

/-- 五组正配，以及在合肾和正配两项都给出时增列的三焦经。 -/
def joined (m : Model A) (i : Site) (s : Slot) :=
  s = seat (some i) ∨ (i = 4 ∧ s = seat none ∧ m.joinsKidney m.l ∧ m.paired m.l)

/-- 先查旧材料，再试问正配的脏位是否必须和十八难所列经的五行同位。
    用 use 指定是否要求这项额外等式。 -/
def FitsAll (m : Model A) (use : Prop) (a : Index → Ledger) :=
  (∀ z, Aligned (a z) ∧ focus (a z) = related z) ∧
  (use → ∀ i s, joined m i s → ∀ d, (a (s,d)).patient = i)

def book (f : Map5) (z : Index) := project f (related z)

theorem admissible (m : Model A) (use : Prop) (a : Index → Ledger)
    (f : Map5) (law : agreesWith NJ53.overcomes f) :
    FitsAll m use a ↔ a = book f ∧ ¬(use ∧ m.joinsKidney m.l ∧ m.paired m.l) := by
  obtain ⟨ok,unique⟩ := joint_exact f law
  constructor
  · rintro ⟨h,k⟩
    have eq : a = book f := by
      funext z
      exact ((unique _).mp (h z).1).trans (congrArg (project f) (h z).2)
    refine ⟨eq,?_⟩
    rintro ⟨v,j,p⟩
    have bad := k v 4 (seat none) (.inr ⟨rfl,rfl,j,p⟩) true
    rw [eq] at bad
    exact (by decide : (1 : Site) ≠ 4) bad
  · rintro ⟨rfl,h⟩
    refine ⟨fun z => ok _,?_⟩
    rintro u i s (rfl|⟨rfl,rfl,j,p⟩) d
    · exact point_tables.1 i
    · exact (h ⟨u,j,p⟩).elim

/-- 任一旧模型均有唯一弱扩充。五项本经问题都能逆取，心主与手少阴都属火。 -/
theorem weak (m : Model A) (f : Map5) (law : agreesWith NJ53.overcomes f) :
    (∀ a, FitsAll m False a ↔ a = book f) ∧
    (∀ x, book f (asBody x) = project f x) ∧
    (∀ l, Aligned l ↔ ∃ z, book f z = l) := by
  have h : ∀ x, book f (asBody x) = project f x :=
    fun x => congrArg (project f) ((relation_fibres x _).mpr (.inl rfl))
  refine ⟨fun a => by rw [admissible m False a f law]; simp, h,?_⟩
  intro l
  constructor
  · intro e
    exact ⟨_,(h _).trans (((joint_exact _ law).2 _).mp e).symm⟩
  · rintro ⟨z,rfl⟩
    exact ((joint_exact f law).1 _).1

theorem model_conservative (r : Reading) (D : Terms → Prop)
    (q : (X : Type) → Model X → Prop) :
    (∀ X : Type, ∀ m : Model X, Fits r D m → ∀ a, FitsAll m False a → q X m) ↔
    (∀ X : Type, ∀ m : Model X, Fits r D m → q X m) := by
  constructor
  · intro h X m e
    exact h _ m e _ (((weak m Controls basis.2.2.2.1).1 _).mpr rfl)
  · exact fun h _ m e _ _ => h _ m e

def possibleJoint (r : Reading) (D : Terms → Prop) (use S P : Prop) :=
  ∃ X : Type, ∃ m : Model X, Fits r D m ∧ (m.form m.l ↔ S) ∧
    (m.paired m.l ↔ P) ∧ ∃ a, FitsAll m use a

/-- 旧模型中的形、配两问全部保留，附加同位等式时恰好排掉下面一项。
    充分性用同一组所指、同一批外候、同一循环和全部经对构造。 -/
theorem exact (r : Reading) (D : Terms → Prop) (use S P : Prop) :
    possibleJoint r D use S P ↔
    possible r D S P ∧ ¬(use ∧ r.pairing.each = true ∧ P) := by
  have law : agreesWith NJ53.overcomes Controls := basis.2.2.2.1
  constructor
  · rintro ⟨X,m,h,s,p,a,e⟩
    exact ⟨⟨X,m,h,s,p⟩,fun ⟨u,j,t⟩ =>
      ((admissible m use a _ law).mp e).2 ⟨u,h.join j,p.mpr t⟩⟩
  · rintro ⟨good,bad⟩
    obtain ⟨s,p⟩ := (BodyFunction.answers_exact ..).mp good
    obtain ⟨X,c,v⟩ := BodyFunction.placement r.same
    obtain ⟨h,e,k⟩ := BodyFunction.realize v s p
    let m := BodyFunction.assemble c r D S P
    refine ⟨X,m,h,e,k,book Controls,(admissible m use _ _ law).mpr ⟨rfl,?_⟩⟩
    rintro ⟨u,j,w⟩
    rcases j with j | ⟨_,j⟩
    · exact c.lb j
    · exact bad ⟨u,j,k.mp w⟩

theorem examples :
    possibleJoint BodyFunction.sun BodyFunction.samples True False False ∧
    possibleJoint BodyFunction.ye BodyFunction.samples True True False ∧
    possibleJoint BodyFunction.ma BodyFunction.samples False True True ∧
    ¬∃ S P, possibleJoint BodyFunction.ma BodyFunction.samples True S P := by
  obtain ⟨a,b,c⟩ := BodyFunction.three_witnesses
  refine ⟨(exact ..).mpr ⟨a,fun h => h.2.2⟩,(exact ..).mpr ⟨c,fun h => h.2.2⟩,
    (exact ..).mpr ⟨b,fun h => h.1⟩,?_⟩
  rintro ⟨S,P,u⟩
  obtain ⟨v,w⟩ := (exact ..).mp u
  exact w ⟨trivial,rfl,((BodyFunction.three_readings S P).2.1.mp v).2⟩

/-- 不再指定两个答案时，形体原障碍不变，正配障碍扩展为强同位或原来的封锁。 -/
theorem nonempty_iff (r : Reading) (D : Terms → Prop) (use : Prop) :
    (∃ S P, possibleJoint r D use S P) ↔
      BodyFunction.hasModel r D ∧ ¬(use ∧ r.pairing.each = true ∧ r.pairing.bridge = true) := by
  have shape := BodyFunction.interval_exists r.same r.shape (BodyFunction.triggered D) False
  have pairing := BodyFunction.interval_exists r.same r.pairing True
    (use ∧ r.pairing.each = true)
  simp only [false_and,not_false_eq_true,and_true,and_assoc,and_self_left] at shape pairing
  simp only [exact,BodyFunction.answers_exact,BodyFunction.consistency_iff,and_assoc,
    exists_and_left,exists_and_right,shape,pairing]

end Extension


/-! 七、强合并要求只看味便指出目标。对任意取舍求全部极大范围。
    前两列问先走、禁味对应的来克者，后两列问补味对母、泻味对子。 -/

namespace Decoder

abbrev Kind := Fin 4
def column : Kind → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | _ => 5

def goal : Kind → Site → Site
  | 0 => id
  | 1 => threat 2
  | 2 => threat 1
  | _ => Generates

/-- 每列逐味反读出的要求。必要性和充分性回到六列中的原坐标查验。 -/
def desired : Kind → Map5
  | 0 => id
  | 1 => id
  | 2 => five 2 3 1 4 0
  | _ => five 1 3 2 4 0

theorem forced :
    (∀ r t u, desired r t = u ↔
      ∃ i, Expansion.Tastes.row (column r) i = t ∧ goal r i = u) ∧
    (∀ r s, (∀ t, desired r t = desired s t) ↔ r = s ∨ (r.val < 2 ∧ s.val < 2)) ∧
    (∀ t, desired 2 t = desired 3 t ↔ t ≠ 0 ∧ t ≠ 2) ∧
    (∀ i d, flavor (i,d) = address (i,d) ↔ i = 1 ∧ d = false) := by decide

theorem shared (l : Ledger) (h : Aligned l) :
    desired 1 l.avoid = l.avoid ∧
    desired (if l.supplement then 2 else 3) l.food = l.aim ∧
    (l.food = l.aim ↔ l.patient = 1 ∧ l.supplement = false) := by
  rw [(equations l).mp h]
  generalize focus l = x
  exact (by decide : ∀ i d, let m := canonical (i,d)
    desired 1 m.avoid = m.avoid ∧
    desired (if m.supplement then 2 else 3) m.food = m.aim ∧
    (m.food = m.aim ↔ m.patient = 1 ∧ m.supplement = false)) x.1 x.2

abbrev Mask := Kind → Site → Prop
def FitsMask (k : Mask) (f : Map5) := ∀ r t, k r t → f t = desired r t
def feasible (k : Mask) := ∃ f, FitsMask k f
def contains (k l : Mask) := ∀ r t, l r t → k r t
def maximal (k : Mask) :=
  feasible k ∧ ∀ l, feasible l → contains l k → contains k l
def graph (f : Map5) : Mask := fun r t => f t = desired r t
def covers (f : Map5) := ∀ t, ∃ r, f t = desired r t

/-- 任意数量的要求只在同味不同目的两项上发生极小冲突。 -/
theorem local_iff (k : Mask) :
    feasible k ↔ ∀ r s t, k r t → k s t → desired r t = desired s t := by
  have criterion := Core.recover_iff (fun z : Kind × Site => k z.1 z.2)
    Prod.snd (fun z => desired z.1 z.2)
  simp only [Core.Determines,Prod.forall] at criterion
  unfold feasible FitsMask
  rw [criterion]
  exact ⟨fun h r s t a b => h r t s t a b rfl,by rintro h r _ s t a b rfl; exact h r s _ a b⟩

theorem maximal_iff (k : Mask) :
    maximal k ↔ ∃ f, covers f ∧ k = graph f := by
  constructor
  · rintro ⟨⟨f,h⟩,m⟩
    have eq : k = graph f := funext fun r => funext fun t => propext
      ⟨h r t,m _ ⟨f,fun _ _ a => a⟩ h r t⟩
    refine ⟨f,?_,eq⟩
    intro t
    apply Classical.byContradiction
    intro no
    have empty : ∀ r, ¬k r t := fun r a => no ⟨r,h r t a⟩
    let l : Mask := fun r u => k r u ∨ (r = 0 ∧ u = t)
    have valid := (local_iff _).mp (show feasible k from ⟨f,h⟩)
    have extra : feasible l := (local_iff l).mpr (by unfold l; grind)
    exact empty 0 (m l extra (fun _ _ => Or.inl) 0 t (.inr ⟨rfl,rfl⟩))
  · rintro ⟨f,c,rfl⟩
    refine ⟨⟨f,fun _ _ a => a⟩,?_⟩
    intro l ok u r t a
    obtain ⟨s,b⟩ := c t
    exact b.trans ((local_iff l).mp ok s r t (u s t b) a)

theorem unique_graph (f g : Map5) (h : covers f) :
    graph f = graph g ↔ f = g := by
  constructor
  · intro e
    funext t
    obtain ⟨r,z⟩ := h t
    have y : graph g r t := e ▸ (show graph f r t from z)
    exact z.trans (Eq.symm y)
  · exact congrArg graph

def choices (t : Site) : List Site := ([0,1,2,3].map (fun r => desired r t)).eraseDups

theorem all_choices :
    (∀ t i, i ∈ choices t ↔ ∃ r, i = desired r t) ∧
    ring.map choices = [[0,2,1],[1,3],[2,1],[3,4],[4,0]] ∧
    (ring.map (fun t => (choices t).length)).foldr Nat.mul 1 = 48 ∧ (∀ t, (choices t).Nodup) := by
  decide

/-- 每列必须整列采用时的三种极大范围。 -/
theorem full_columns (p : Kind → Prop) :
    feasible (fun r _ => p r) ↔
      (∀ r, p r → r.val < 2) ∨ (∀ r, p r → r = 2) ∨ (∀ r, p r → r = 3) := by
  rw [local_iff]
  have all : ∀ r : Kind, r.val < 2 ∨ r = 2 ∨ r = 3 := by decide
  constructor
  · intro h
    by_cases a : p 2
    · exact .inr (.inl fun r e => ((forced.2.1 r 2).mp
        (fun t => h _ _ _ e a)).resolve_right (fun j => (by decide : ¬(2 : Kind).val < 2) j.2))
    by_cases b : p 3
    · exact .inr (.inr fun r e => ((forced.2.1 r 3).mp
        (fun t => h _ _ _ e b)).resolve_right (fun j => (by decide : ¬(3 : Kind).val < 2) j.2))
    left
    intro r e
    rcases all r with k|rfl|rfl
    · exact k
    · exact (a e).elim
    · exact (b e).elim
  · rintro (h|h|h) r s t a b
    · exact (forced.2.1 r s).mpr (.inr ⟨h _ a,h _ b⟩) _
    · rw [h _ a,h _ b]
    · rw [h _ a,h _ b]

def points (t i : Site) := ([0,1,2,3].filter fun r => desired r t == i).length
def count (f : Map5) := (ring.map fun t => points t (f t)).sum

theorem wins :
    (∀ t i, points t i ≤ (if t = 2 then 3 else 2)) ∧
    (∀ t i, points t i = (if t = 2 then 3 else 2) ↔
      i = t ∨ (t ≠ 0 ∧ t ≠ 2 ∧ i = desired 2 t)) ∧
    count id = 11 := by decide

/-- 允许任意重命名或多味共位，上界仍为十一。要求不同味不同位时，
    达到上界的标定唯一。 -/
theorem most (f : Map5) :
    count f ≤ 11 ∧ (Function.Injective f → (count f = 11 ↔ f = id)) := by
  have a : points 0 (f 0) ≤ 2 := wins.1 0 _
  have b : points 1 (f 1) ≤ 2 := wins.1 1 _
  have c : points 2 (f 2) ≤ 3 := wins.1 2 _
  have d : points 3 (f 3) ≤ 2 := wins.1 3 _
  have e : points 4 (f 4) ≤ 2 := wins.1 4 _
  have sum : count f =
      points 0 (f 0) + (points 1 (f 1) + (points 2 (f 2) + (points 3 (f 3) + points 4 (f 4)))) := by
    simp [count,ring]
  refine ⟨by omega,fun n => ⟨?_,fun h => h.symm ▸ wins.2.2⟩⟩
  intro h
  have f0 := (wins.2.1 0 (f 0)).mp (by simp; omega)
  have f1 := (wins.2.1 1 (f 1)).mp (by simp; omega)
  have f2 := (wins.2.1 2 (f 2)).mp (by simp; omega)
  have f3 := (wins.2.1 3 (f 3)).mp (by simp; omega)
  have f4 := (wins.2.1 4 (f 4)).mp (by simp; omega)
  have h0 : f 0 = 0 := f0.resolve_right (fun p => p.1 rfl)
  have h2 : f 2 = 2 := f2.resolve_right (fun p => p.2.1 rfl)
  have h4 : f 4 = 4 := f4.resolve_right (fun p =>
    (by decide : (4 : Site) ≠ 0) (n (p.2.2.trans h0.symm)))
  have h3 : f 3 = 3 := f3.resolve_right (fun p =>
    (by decide : (3 : Site) ≠ 4) (n (p.2.2.trans h4.symm)))
  have h1 : f 1 = 1 := f1.resolve_right (fun p =>
    (by decide : (1 : Site) ≠ 3) (n (p.2.2.trans h3.symm)))
  funext i
  rcases Cycles.five i with rfl|rfl|rfl|rfl|rfl <;> assumption

end Decoder


/-! 八、取两个独立读者。只共用一个中间值时，允许同一记录有多个编码。
    甲取部和母子位，乙取经本和味。二者都不直接记录补泻方向或受查脏名。 -/
def secondView (z : Index) :=
  ((ends false z.1).1,taste (flavor (related z)))

theorem other_unique (z w : Index) : secondView z = secondView w ↔ z = w := by
  obtain ⟨⟨g,h⟩,d⟩ := z
  obtain ⟨⟨i,j⟩,k⟩ := w
  exact (by decide : ∀ g h d i j k, secondView ((g,h),d) = secondView ((i,j),k) ↔
    ((g,h),d) = ((i,j),k)) g h d i j k

def jointly (a : Grade × Site) (b : String × String) :=
  ∃ z, answers z = a ∧ secondView z = b

theorem sharp_interface {A : Type} (left : A → Grade × Site → Prop)
    (right : A → String × String → Prop)
    (correct : ∀ a b, jointly a b ↔ ∃ k, left k a ∧ right k b) :
    ∃ f : Index → A, Function.Injective f := by
  let R := fun z k => left k (answers z) ∧ right k (secondView z)
  have live (z : Index) : ∃ k, R z k := (correct _ _).mp ⟨z,rfl,rfl⟩
  have unique : ∀ z w k, R z k → R w k → z = w := by
    intro z w k a b
    obtain ⟨y,u,v⟩ := (correct _ _).mpr ⟨k,a.1,b.2⟩
    exact ((signs_unique y z).mp u).symm.trans ((other_unique y w).mp v)
  obtain ⟨f,h,_⟩ := Core.matching R live unique
  exact ⟨f,h⟩

theorem interface_attained :
    (∀ a b, jointly a b ↔ ∃ k : Index, answers k = a ∧ secondView k = b) ∧
    (∀ i : Site, (∀ x : Query, x.1 = i → x.2 = true →
      secondView (asBody x) ≠ secondView (asBody (i,false)))) ∧
    (∀ d, answers (seat none,d) ≠ answers (seat (some 1),d)) := by
  refine ⟨fun _ _ => Iff.rfl,?_,by decide⟩
  rintro i ⟨j,d⟩ e h
  change j = i at e
  change d = true at h
  subst j d
  rw [ne_eq,other_unique]
  exact fun b => (by decide : true ≠ false) (congrArg Prod.snd b)

/-! 九、全部输入共用一个三焦模型与一套传变参数。可以对整族而非每人分别提问。 -/
namespace Extension

variable {I : Type}

def Whole (r : BodyFunction.Reading) (D : Terms → Prop) (use S P : Prop)
    (e : I → Evidence) (givenPair : I → Grade × Site)
    (q : (I → Ledger) → (I → Index) → Prop) :=
  ∃ f, agreesWith NJ53.overcomes f ∧ ∃ X : Type, ∃ m : BodyFunction.Model X,
    BodyFunction.Fits r D m ∧ (m.form m.l ↔ S) ∧ (m.paired m.l ↔ P) ∧
    FitsAll m use (book f) ∧ ∃ z : I → Index,
      (∀ i, answers (z i) = givenPair i ∧ active (e i) (book f (z i))) ∧ q (book f ∘ z) z

theorem simultaneous (r : BodyFunction.Reading) (D : Terms → Prop) (use S P : Prop)
    (e : I → Evidence) (givenPair : I → Grade × Site)
    (q : (I → Ledger) → (I → Index) → Prop) :
    Whole r D use S P e givenPair q ↔
      BodyFunction.possible r D S P ∧ ¬(use ∧ r.pairing.each = true ∧ P) ∧
      ∃ z : I → Index, (∀ i, recover (givenPair i).1 (givenPair i).2 = some (z i) ∧
        eligible (e i) (related (z i))) ∧ q (canonical ∘ related ∘ z) z := by
  constructor
  · rintro ⟨f,h,X,m,u,s,p,a,z,t,w⟩
    obtain ⟨b,c⟩ := (exact ..).mp ⟨X,m,u,s,p,_,a⟩
    refine ⟨b,c,z,?_,?_⟩
    · intro i
      have v := (t i).2.2
      rw [book,((joint_exact _ h).1 _).2] at v
      exact ⟨(inverse _ _ _).1.mpr (t i).1,v⟩
    · unfold book at w
      rw [(one_parameter f h).1] at w
      exact w
  · rintro ⟨b,c,z,t,w⟩
    have h : agreesWith NJ53.overcomes Controls := basis.2.2.2.1
    obtain ⟨X,m,u,s,p,a,v⟩ := (exact ..).mpr ⟨b,c⟩
    rw [(admissible _ _ _ _ h).mp v |>.1] at v
    refine ⟨_,h,X,m,u,s,p,v,z,?_,?_⟩
    · intro i
      obtain ⟨d,k⟩ := (joint_exact _ h).1 (related (z i))
      exact ⟨(inverse _ _ _).1.mp (t i).1,d,k.symm ▸ (t i).2⟩
    · unfold book
      rw [(one_parameter _ h).1]
      exact w

/-- 同一批输入中十二种问题均有例。不同的两对经脉在火位共享心的整条假例，
    不据重复投影多算一项受病依据。 -/
theorem simultaneous_trials :
    Whole BodyFunction.sun BodyFunction.samples True False False
      (sample ∘ related) answers (fun a z => ∀ i, z i = i ∧ (a i).patient = phase i.1) := by
  rw [simultaneous]
  refine ⟨BodyFunction.three_witnesses.1,fun h => h.2.2,id,?_,fun i => ⟨rfl,rfl⟩⟩
  intro i
  exact ⟨(inverse _ _ _).1.mpr rfl,
    (all_active Controls basis.2.2.2.1 (related i)).1.2⟩

def compatible (r : BodyFunction.Reading) (strong : Bool) :=
  (!r.same || (decide (r.shape ≠ BodyFunction.allThree) &&
    decide (r.pairing ≠ BodyFunction.allThree))) &&
    !(strong && r.pairing.each && r.pairing.bridge)

theorem choices_exact (r : BodyFunction.Reading) (strong : Bool) :
    compatible r strong = true ↔
      ∃ S P, possibleJoint r BodyFunction.samples (strong = true) S P := by
  rw [nonempty_iff,BodyFunction.simultaneous_repair]
  simp [compatible]
  grind

set_option maxHeartbeats 800000 in
theorem counts :
    (BodyFunction.grid.filter (fun r => compatible r false)).length = 113 ∧
    (BodyFunction.grid.filter (fun r => compatible r true)).length = 90 ∧
    (BodyFunction.grid.filter (fun r => compatible r false && !compatible r true)).length = 23 := by
  decide

end Extension

end MedicalHarness.Unified.OrganModel

