import MedicalHarness.Unified.Mechanism
import MedicalHarness.Unified.Influence
import MedicalHarness.Unified.Cycles
import MedicalHarness.Unified.PreventionTransfer
import MedicalHarness.Unified.CourseMatching
import MedicalHarness.Unified.Chronology
import MedicalHarness.Studies.SWMore19
import MedicalHarness.Studies.SWMore21
import MedicalHarness.Studies.SWMore31
import MedicalHarness.Studies.NJ48
import MedicalHarness.Unified.WarmCourse
import MedicalHarness.Studies.WB01G

/-! 生与胜共用五位。只合并位置函数。经文谓词、时间、传入与不受、行动和预断另查。 -/
namespace MedicalHarness.Unified.PhaseSynthesis
open Mechanism MedicalHarness.Studies MedicalHarness.Studies.SWCore

abbrev Map5 := Site → Site
abbrev Generates := advance 1
abbrev Controls := advance 2

/-- 只保留任一条有向边。两种边都在时，所胜恰为亦可用两条边到达的直接邻点。 -/
abbrev Edge (i j : Site) := j = Generates i ∨ j = Controls i

theorem recover_edges : ∀ i j : Site,
    (Edge i j ∧ (∃ k : Site, Edge i k ∧ Edge k j) ↔ j = Controls i) ∧
    (Edge i j ∧ j ≠ Controls i ↔ j = Generates i) ∧
    (Edge i j ∨ Edge j i ↔ i ≠ j) := by decide

theorem powers : ∀ i : Site, Generates (Generates i) = Controls i ∧
    Controls (Controls (Controls i)) = Generates i ∧
    Controls (Controls i) = threat 1 i ∧ Generates (Controls i) = threat 2 i := by decide

/-- 不必预设保边函数单射。依次从肝沿所胜走到脾、肾、心、肺。 -/
theorem centralizer (f : Map5) :
    (∀ i, f (Controls i) = Controls (f i)) ↔ f = advance (f 0) := by
  constructor
  · intro e
    have a : f 2 = Controls (f 0) := e 0
    have b : f 4 = Controls (Controls (f 0)) := (e 2).trans (congrArg Controls a)
    have c : f 1 = Controls (Controls (Controls (f 0))) := (e 4).trans (congrArg Controls b)
    have d : f 3 = Controls (Controls (Controls (Controls (f 0)))) :=
      (e 1).trans (congrArg Controls c)
    have k : ∀ p : Site, p = advance p 0 ∧ Controls p = advance p 2 ∧
        Controls (Controls p) = advance p 4 ∧ Controls (Controls (Controls p)) = advance p 1 ∧
        Controls (Controls (Controls (Controls p))) = advance p 3 := by decide
    obtain ⟨k₀,k₂,k₄,k₁,k₃⟩ := k (f 0)
    funext i
    rcases Cycles.five i with rfl|rfl|rfl|rfl|rfl
    · exact k₀
    · exact c.trans k₁
    · exact a.trans k₂
    · exact d.trans k₃
    · exact b.trans k₄
  · intro e i
    have k : ∀ p i, advance p (Controls i) = Controls (advance p i) := by decide
    exact (congrFun e _).trans ((k _ _).trans (congrArg Controls (congrFun e _).symm))

theorem automorphisms (f : Map5) :
    (∀ i j, Edge i j → Edge (f i) (f j)) ↔ ∃ d, f = advance d := by
  constructor
  · intro e
    refine ⟨f 0,(centralizer f).mp fun i => ?_⟩
    obtain ⟨a,k,b,c⟩ := (recover_edges i (Controls i)).1.mpr rfl
    exact (recover_edges _ _).1.mp ⟨e _ _ a,f k,e _ _ b,e _ _ c⟩
  · rintro ⟨d,rfl⟩
    exact (by decide : ∀ d i j, Edge i j → Edge (advance d i) (advance d j)) d

theorem anchor (f : Map5) (a b : Site) :
    ((∀ i j, Edge i j → Edge (f i) (f j)) ∧ f a = b) ↔ f = advance (b-a) := by
  rw [automorphisms]
  constructor
  · rintro ⟨⟨d,rfl⟩,e⟩
    exact congrArg advance ((by decide : ∀ d i j, advance d i = j → d = j-i) _ _ _ e)
  · rintro rfl
    exact ⟨⟨_,rfl⟩,(by decide : ∀ i j : Site, advance (j-i) i = j) _ _⟩

theorem reverse_test :
    (∀ i j : Site, (Edge i j ∨ Edge j i) ↔ (Edge (0-i) (0-j) ∨ Edge (0-j) (0-i))) ∧
    Edge 0 1 ∧ ¬ Edge (0-0) (0-1) := by decide

/-- 十干同字的两个语境。某脏的首干或次干若改问主岁，查到的运位。 -/
def stem (second : Bool) (i : Site) := 2*i.val + (if second then 1 else 0)
def movement (n : Nat) : Site := ⟨(n+2)%5,by omega⟩
def onYear (second : Bool) (i : Site) := movement (stem second i)

abbrev Group5 := Map5 → Prop
def inside (a b : Group5) := ∀ f, a f → b f
def core (f : Map5) := ∃ d, f = advance d
def hot (f : Map5) := f = advance 0 ∨ f = Cycles.transfer true
def scope (f : Map5) := core f ∨ (∃ h, f = Cycles.transfer h) ∨ (∃ b, f = onYear b)

/-- 所有保留的函数必须用同一双射改坐标，每种函数各有自己的常位移。 -/
def realized (w : Group5) :=
  ∃ t : Map5, (∀ i j, t i = t j → i = j) ∧ ∀ f, w f → ∃ d, ∀ i, t (f i) = advance d (t i)

theorem obstruction (w : Group5) (r : realized w) :
    (∀ f, w f → ∀ i j, f i = f j → i = j) ∧
    (∀ f, w f → ∀ i j, f i = i → f j = j) ∧
    ∀ f g, w f → w g → ∀ i, f (g i) = g (f i) := by
  obtain ⟨t,inj,act⟩ := r
  refine ⟨?_,?_,?_⟩
  · intro f h i j e
    obtain ⟨d,l⟩ := act f h
    have k : ∀ d i j, advance d i = advance d j → i = j := by decide
    exact inj _ _ (k d _ _ ((l i).symm.trans ((congrArg t e).trans (l j))))
  · intro f h i j e
    obtain ⟨d,l⟩ := act f h
    have k : ∀ d i j, advance d i = i → advance d j = j := by decide
    exact inj _ _ ((l j).trans (k d _ _ ((l i).symm.trans (congrArg t e))))
  · intro f g h k i
    obtain ⟨a,fa⟩ := act f h
    obtain ⟨b,gb⟩ := act g k
    apply inj
    rw [fa,gb,gb,fa]
    exact (by decide : ∀ a b j, advance a (advance b j) = advance b (advance a j)) _ _ _

theorem one_chart (w : Group5) (ref : w Controls) :
    realized w ↔ inside w core := by
  constructor
  · intro r f h
    exact ⟨_,(centralizer f).mp ((obstruction _ r).2.2 f Controls h ref)⟩
  · intro h
    refine ⟨id,fun _ _ e => e,?_⟩
    intro f a
    obtain ⟨d,rfl⟩ := h f a
    exact ⟨d,fun _ => rfl⟩

theorem attained : realized core ∧ realized hot := by
  refine ⟨(one_chart core ⟨2,rfl⟩).mpr (fun _ => id),?_⟩
  obtain ⟨t,i,a⟩ := Cycles.heat_alone
  refine ⟨t,i,?_⟩
  rintro f (rfl|rfl)
  · refine ⟨0,fun j => ?_⟩
    have k : ∀ j, advance 0 j = j := by decide
    rw [k,k]
  · exact ⟨1,a⟩

theorem restricted (a b : Group5) (r : realized a) (k : inside b a) : realized b := by
  obtain ⟨t,i,h⟩ := r
  exact ⟨t,i,fun f e => h f (k f e)⟩

/-- 即使不指定主表，全部九种完整位置函数中，恰有两套按包含关系极大的可合并族。 -/
theorem all_families (w : Group5) (bound : inside w scope) :
    realized w ↔ inside w core ∨ inside w hot := by
  constructor
  · intro r
    obtain ⟨inj,fix,comm⟩ := obstruction _ r
    have cold : ¬w (Cycles.transfer false) := fun h =>
      (show (2 : Site) ≠ 4 by decide) (inj _ h 2 4 rfl)
    have yr : ∀ b, ¬w (onYear b) := by
      intro b h
      have k : ∀ b, ∃ i j, onYear b i = i ∧ onYear b j ≠ j := by decide
      obtain ⟨i,j,e,n⟩ := k b
      exact n (fix _ h i j e)
    by_cases a : w (Cycles.transfer true)
    · right
      intro f h
      rcases bound f h with ⟨d,rfl⟩|⟨b,rfl⟩|⟨b,rfl⟩
      · have k : ∀ d, (∀ i, advance d (Cycles.transfer true i) =
            Cycles.transfer true (advance d i)) → d = 0 := by decide
        exact .inl (congrArg advance (k d (comm _ _ h a)))
      · cases b
        · exact False.elim (cold h)
        · exact .inr rfl
      · exact False.elim (yr b h)
    · left
      intro f h
      rcases bound f h with k|⟨b,rfl⟩|⟨b,rfl⟩
      · exact k
      · cases b
        · exact False.elim (cold h)
        · exact False.elim (a h)
      · exact False.elim (yr b h)
  · exact fun h => h.elim (restricted core _ attained.1) (restricted hot _ attained.2)

def shapes (fs : List Map5) := fs.map fun f => ring.map f

theorem incomparable :
    ¬inside core hot ∧ ¬inside hot core ∧
    (shapes (ring.map advance ++ [Cycles.transfer true,Cycles.transfer false,
      onYear false,onYear true])).Nodup := by
  refine ⟨?_,?_,by decide⟩
  · intro h
    rcases h Controls ⟨2,rfl⟩ with a|a
    · exact (by decide : Controls 0 ≠ advance 0 0) (congrFun a 0)
    · exact (by decide : Controls 0 ≠ Cycles.transfer true 0) (congrFun a 0)
  · intro h
    obtain ⟨d,k⟩ := h _ (.inr rfl)
    exact (by decide : ∀ d, Cycles.transfer true 0 = advance d 0 →
      Cycles.transfer true 1 ≠ advance d 1) _ (congrFun k 0) (congrFun k 1)

/-- 认证传子、传所胜两类边只用五十三难。由其中任意一类恢复另一类。 -/
def agreesWith (law : NJ53.Edges) (f : Map5) :=
  ∀ i, law.lookup (organ i) = some (organ (f i))

theorem derive (f : Map5) (e : agreesWith NJ53.overcomes f) :
    agreesWith NJ53.nourishes (f ∘ f ∘ f) ∧ (∀ i, f (f i) = threat 1 i) ∧
    ∀ i, f (f (f (f i))) = threat 2 i := by
  rw [(no_unseen_edges _).mp e]
  exact ⟨by unfold agreesWith; decide, by decide, by decide⟩

def letters (i : Site) :=
  (YearReading.stem[stem false i]?.getD "") ++ (YearReading.stem[stem true i]?.getD "")

/-- 只在干名上对齐。长夏与季夏各从本表读回。 -/
theorem names :
    (∀ i, run SWMore21.tasteRules [⟨.subject,organ i⟩] =
      [⟨.relation,"主" ++ season i⟩,⟨.time,letters i⟩]) ∧
    (∀ i, calendar i = (if i = 2 then "季夏" else season i) ++ letters i) ∧
    (∀ b i, run SW66.rules [⟨.subject,YearReading.stem[stem b i]?.getD ""⟩] =
      [⟨.relation,Influence.movements (onYear b i)⟩]) ∧
    (∀ i j, letters i = letters j ↔ i = j) := by decide

/-- 各列依原文角色标识。“死于”五处依《玉机真藏论》五例另取，未将“死”用作本次事件。 -/
def endSite (i : Site) := ["肺","肾","肝","心","脾"][i.val]?.getD ""
def receiving (i : Site) := run SWMore19.prognosisRules [⟨.subject,organ i⟩]
def seasonal : List (String × String × String × String) :=
  [("夏","秋","冬","春"),("长夏","冬","春","夏"),("秋","春","夏","长夏"),
   ("冬","夏","长夏","秋"),("春","长夏","秋","冬")]

def roles (f : Map5) (i : Site) := (i, f (f (f i)), f i, f (f (f (f i))), f (f i))

def readback (f : Map5) := ∀ i,
  let (p,c,k,t,m) := roles f i
  receiving p = [⟨.relation,"受" ++ organ c⟩,⟨.relation,"传" ++ organ k⟩,
    ⟨.relation,"舍" ++ organ m⟩] ∧ endSite p = organ t ∧
  seasonal[p.val]? = some (season c,season t,season m,season p) ∧
  (NJ53.entries[p.val]?.map (fun r => r.take 3 ++ [r.getLast?.getD ""])) =
    some [organ t,organ p,organ k,calendar k] ∧
  Cycles.triple 2 p = (p,k,t) ∧
  Influence.lodging p true true = ["内舍" ++ organ p]

theorem generated (f : Map5) (e : agreesWith NJ53.overcomes f) : readback f := by
  rw [(no_unseen_edges _).mp e]
  unfold readback
  decide

theorem separates :
    (∀ i, organ (Generates i) ≠ organ (threat 2 i) ∧
      organ (threat 1 i) ≠ organ (Generates i) ∧ season (threat 1 i) ≠ season (Generates i)) ∧
    (∀ i, [i,Generates i,Controls i,threat 2 i,threat 1 i].Nodup) := by decide

/-- 直接按五十难相对位置取类，和四十九难心病五种病因所给的来处核对。 -/
def cause (i : Site) := ["中风","伤暑","饮食劳倦","伤寒","中湿"][i.val]?.getD ""
def directionName (p i : Site) :=
  ["自病","从前","从所胜","从所不胜","从后"][(i-p).val]?.getD ""

theorem heart :
    (∀ i, (organ i ++ "邪") ∈ NJCore.applyTable NJ48.causes ["心病",cause i] ∧
      NJCore.applyTable NJ48.relations ["心病",cause i] =
        NJCore.applyTable NJ48.relations [directionName 1 i]) ∧
    (ring.map fun i => NJCore.applyTable NJ48.relations [directionName 1 i]) =
      [["虚邪"],["正邪"],["实邪"],["微邪"],["贼邪"]] ∧
    (ring.filter fun i => Controls i = 1) = [4] ∧
    (Generates 1 = 2 ∧ threat 2 1 = 4) := by decide

/-- 从五个位置的脏热病读出预期。气逆为本段独立条件，肾条保留戊已原形。 -/
def heatDays (i : Site) (reverse : Bool) :=
  ((run SWMore31.remainderRules ([⟨.subject,organ i ++ "热病"⟩] ++
    Influence.includeIf reverse ⟨.context,"气逆"⟩)).filter fun a => a.axis == .expected).map Fact.label

def deathDay (readStem : Bool) (i : Site) :=
  if !readStem && i == 4 then "戊已" else letters (threat 2 i)

theorem fever :
    (∀ i r, heatDays i r =
      [letters (threat 2 i) ++ "甚",letters i ++ "大汗"] ++
        Influence.includeIf r (deathDay false i ++ "死")) ∧
    (∀ i, deathDay true i = deathDay false i ↔ i ≠ 4) ∧
    (∀ i, letters (Controls i) ++ "大汗" ∉ heatDays i false) ∧
    (∀ i, deathDay false i ++ "死" ∉ heatDays i false) := by decide

/-- 病位相同只承诺位置判断。换一任意共同参数仍须能恢复同步列。
u、v、w 依次标记受气来源、当传去处、甚日的干位。 -/
abbrev Joint (u v w : Site) :=
  ∃ i : Site, u = Generates i ∧ v = Controls i ∧ w = threat 2 i

theorem joint_iff (u v w : Site) :
    Joint u v w ↔ v = Generates u ∧ w = Controls u := by
  exact (by decide : ∀ u v w, Joint u v w ↔ v = Generates u ∧ w = Controls u) u v w

/-- 每一列可独立取遍五位，而共同输入只容许五组。 -/
theorem conservative :
    (∀ u, ∃ v w, Joint u v w) ∧ (∀ v, ∃ u w, Joint u v w) ∧
    (∀ w, ∃ u v, Joint u v w) ∧ ¬Joint 1 2 1 ∧ Joint 1 2 3 ∧
    (∀ u v w v' w', Joint u v w → Joint u v' w' → v = v' ∧ w = w') := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro u v w v' w' h k
  obtain ⟨a,b⟩ := (joint_iff _ _ _).mp h
  obtain ⟨c,d⟩ := (joint_iff _ _ _).mp k
  exact ⟨a.trans c.symm,b.trans d.symm⟩

/-- 无论用何种共享值，若左右独立补全且精确产生所有合法组合，每个值至多服务一行。 -/
theorem least_interface {A : Type} (left : A → Site → Prop) (right : A → Site → Site → Prop)
    (exactly : ∀ u v w, Joint u v w ↔ ∃ a, left a u ∧ right a v w) :
    ∃ encode : Site → A, ∀ i j, encode i = encode j → i = j := by
  have point : ∀ i, ∃ a, left a i ∧ right a (Generates i) (Controls i) :=
    fun i => (exactly ..).mp ((joint_iff ..).mpr ⟨rfl,rfl⟩)
  let f := fun i => Classical.choose (point i)
  refine ⟨f,fun i j h => ?_⟩
  have li : left (f i) i := (Classical.choose_spec (point i)).1
  have rj : right (f j) (Generates j) (Controls j) := (Classical.choose_spec (point j)).2
  rw [h] at li
  have e := (joint_iff ..).mp ((exactly ..).mpr ⟨_,li,rj⟩)
  exact (by decide : ∀ i j, Generates j = Generates i → i = j) _ _ e.1

namespace Years

/-- 六位先据纪年取司天。少阴、少阳分列到查病本之时。 -/
def sky (n : Nat) : Fin 6 := ⟨n%6,by omega⟩
def qi (s : Fin 6) := ["热","湿","火","燥","寒","风"][s.val]?.getD ""
def phase (s : Fin 6) : Site := [1,2,1,3,4,0][s.val]?.getD 0
def strong (s : Fin 6) := s.val % 2 == 0
def notice (s : Fin 6) (p : Site) := if strong s then Controls p else threat 2 p
def pair (s : Fin 6) (p : Site) := (notice s p, Controls (phase s))
def read (n : Nat) := pair (sky n) (movement n)

/-- 首项按太过、或不及的相应条件分别取受邪之脏位、盛行之气位。次项只问司天淫胜病本。 -/
theorem texts :
    (∀ s, ((Chronology.seat s).label,qi s,phase s) ∈ skies ∧
      roots (Chronology.seat s).label (qi s) = ["病本" ++ organ (Controls (phase s))]) ∧
    (∀ s p, (if strong s then
        (⟨.relation,organ (notice s p) ++ "受邪"⟩ : Fact)
      else ⟨.effect,Influence.prevailing (notice s p)⟩) ∈ Influence.annual (strong s) p) ∧
    (∀ n : Fin 10, YearReading.middles[n.val]? =
      some ((if strong (sky n.val) then "太" else "少") ++
        ["角木","徵火","宫土","商金","羽水"][(movement n.val).val]?.getD "")) := by decide

/-- 可直接生成全部同岁组合。位置可自由选，起刻在本组只能再选两种。 -/
def residue (s : Fin 6) (p : Site) := (6*(p.val+3)+25*s.val)%30

theorem realization (s : Fin 6) (p : Site) (c : Fin 4) :
    (∃ n : Nat, n < 60 ∧ sky n = s ∧ movement n = p ∧ n%4 = c.val) ↔
    c.val%2 = s.val%2 := by
  have crt : ∀ s p, sky (residue s p) = s ∧ movement (residue s p) = p := by decide
  obtain ⟨k,l⟩ := crt s p
  have h : residue s p < 30 := Nat.mod_lt _ (by decide)
  constructor
  · rintro ⟨n,_,rfl,_,e⟩
    unfold sky
    simp only
    omega
  · intro e
    have z : (residue s p)%2 = c.val%2 := by
      have a := congrArg Fin.val k
      unfold sky at a
      simp only at a
      omega
    obtain ⟨n,hn,m,q⟩ := (Chronology.possible_iff h c.isLt).mpr z
    refine ⟨n,hn,?_,?_,q⟩
    · rw [← k]
      apply Fin.ext
      change n%6 = residue s p%6
      omega
    · rw [← l]
      apply Fin.ext
      change (n+2)%5 = (residue s p+2)%5
      omega

theorem fibres : ∀ s t i j,
    pair s i = pair t j ↔ i = j ∧ (s = t ∨ (s = 0 ∧ t = 2) ∨ (s = 2 ∧ t = 0)) := by
  have k : ∀ s t, Controls (phase s) = Controls (phase t) ↔
      (s = t ∨ (s = 0 ∧ t = 2) ∨ (s = 2 ∧ t = 0)) := by decide
  have p : ∀ s t, Controls (phase s) = Controls (phase t) →
      ∀ i j, notice s i = notice t j ↔ i = j := by decide
  intro s t i j
  simp only [pair,Prod.mk.injEq,← k]
  by_cases e : Controls (phase s) = Controls (phase t)
  · rw [p s t e]
  · simp [e]

theorem recover_year (x y : Nat) :
    (read x = read y ∧ (sky x = 0 ↔ sky y = 0) ∧ SW68.start x = SW68.start y) ↔
      x%60 = y%60 := by
  have t : read x = read y ∧ (sky x = 0 ↔ sky y = 0) ↔ x%30 = y%30 := by
    rw [← (Chronology.year_fibres x y).1,read,read,fibres]
    have k : movement x = movement y ↔ x%5 = y%5 := by
      unfold movement
      simp only [Fin.mk.injEq]
      omega
    have m : sky x = sky y ↔ x%6 = y%6 := by simp [sky]
    rw [k,← m]
    constructor
    · rintro ⟨⟨a,e|⟨u,v⟩|⟨u,v⟩⟩,b⟩
      · exact ⟨a,e⟩
      · exact False.elim ((by decide : (0:Fin 6) ≠ 2) ((b.mp u).symm.trans v))
      · exact False.elim ((by decide : (0:Fin 6) ≠ 2) ((b.mpr v).symm.trans u))
    · rintro ⟨a,b⟩
      exact ⟨⟨a,.inl b⟩,by rw [b]⟩
  rw [← and_assoc,t,(Chronology.year_fibres x y).2.2]

/-- 不看纪名。从两项位置恢复同天化。逆向一项必须先折回。 -/
def sameSky (a : Site × Site) :=
  a.1 == (if a.2 = 1 ∨ a.2 = 3 then a.2 else Generates a.2)

def sameEarth (s : Fin 6) (p : Site) := p == phase (s+3)

theorem same_iff : ∀ s p, sameSky (pair s p) ↔ p = phase s := by decide

def years := List.range 60
def compareNames (tag : String) (judge : Nat → Bool) :=
  years.all fun n => judge n == (SW71B.named tag).contains (YearReading.year n)

set_option maxHeartbeats 1500000 in
theorem held_out_years :
    compareNames "天符" (fun n => sameSky (read n)) ∧
    compareNames "同天符" (fun n => strong (sky n) && sameEarth (sky n) (movement n)) ∧
    compareNames "同岁会" (fun n => !strong (sky n) && sameEarth (sky n) (movement n)) ∧
    (years.filter fun n => sameSky (read n)) = [14,21,22,23,24,25,44,51,52,53,54,55] ∧
    (years.filter fun n => (read n).1 == (read n).2) = [14,15,17,19,22,24,44,45,47,49,52,54] ∧
    ((years.map read).eraseDups).length = 25 := by decide

/-- 同地化还需要在哪几格补问是否少阴？任意补问安排下的充要条件。 -/
def enough (ask : Site × Site → Prop) :=
  ∀ s t i j, pair s i = pair t j → (ask (pair s i) → (s = 0 ↔ t = 0)) →
    sameEarth s i = sameEarth t j

theorem minimal (ask : Site × Site → Prop) :
    enough ask ↔ ask (0,3) ∧ ask (2,3) := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro k
      exact (by decide : sameEarth 0 3 ≠ sameEarth 2 3)
        (h 0 2 3 3 rfl (fun e => (k e).elim))
    · apply Classical.byContradiction
      intro k
      exact (by decide : sameEarth 0 0 ≠ sameEarth 2 0)
        (h 0 2 0 0 rfl (fun e => (k e).elim))
  · intro a s t i j e more
    have test : ∀ s t i, pair s i = pair t i → sameEarth s i ≠ sameEarth t i →
        (pair s i = (0,3) ∨ pair s i = (2,3)) ∧ ¬(s = 0 ↔ t = 0) := by decide
    obtain ⟨rfl,_⟩ := (fibres ..).mp e
    apply Classical.byContradiction
    intro n
    obtain ⟨k,b⟩ := test _ _ _ e n
    exact b (more (k.elim (fun g => g.symm ▸ a.1) (fun g => g.symm ▸ a.2)))

theorem ambiguous_years :
    (years.filter fun n => read n == (0,3)) = [6,26,36,56] ∧
    (years.filter fun n => read n == (2,3)) = [8,18,38,48] ∧
    (read 6 = read 26 ∧ sameEarth (sky 6) (movement 6) ≠ sameEarth (sky 26) (movement 26)) ∧
    (read 8 = read 18 ∧ sameEarth (sky 8) (movement 8) ≠ sameEarth (sky 18) (movement 18)) := by
  decide

end Years

namespace Arrival
open MedicalHarness.Prevention PreventionTransfer CourseMatching

abbrev Plan := Nat → Liver.Act
abbrev Histories := Plan → History Bool
abbrev Report := Plan → Nat → Prop

/-- 取累计首次传入。精确日以 d 表示，明确未入的观察窗含端点。 -/
def atDay (r : Response Liver.Act) (u : Plan) (d : Nat) :=
  ∀ t, r ⟨u,t⟩ ↔ d ≤ t

def marked (p n : Report) (r : Response Liver.Act) :=
  (∀ u d, p u d → atDay r u d) ∧ ∀ u t, n u t → ¬r ⟨u,t⟩

def accepts (c s : Prop) (h : Histories) :=
  ∃ j, Prevention.Exception j ∧ Liver.FamilyAt j c s h

/-- 在脾旺例外已独立给定时，每份可行旧响应都能扩充，不用根据结局改变动作词义。 -/
theorem extension (c s : Prop) (r : Response Liver.Act) :
    (∃ h, accepts c s h ∧ Liver.project h = r) ↔ ¬(c ∧ s) ∧ Liver.Initial r ∧ Law r := by
  constructor
  · rintro ⟨h,⟨j,e,y⟩,eq⟩
    obtain ⟨⟨_,b,u,v⟩,a⟩ := (Liver.exact_advice none j c s r).mpr ⟨h,y,eq⟩
    exact ⟨fun k => b e (v k.2 (u k.1 nanjing_model.2.1)),a⟩
  · rintro ⟨k,x⟩
    let j : JinAdvice := ⟨True,True,True,fun a => a = fortifySpleen ∧ c⟩
    have e : Prevention.Exception j := ⟨trivial,trivial,trivial⟩
    have v : supplementSpleen ≠ fortifySpleen := by decide
    have a : Liver.Advice j c s := ⟨fun z => (z e).elim,fun _ b => v b.1,
      fun q _ => ⟨rfl,q⟩,fun q b => (k ⟨b.2,q⟩).elim⟩
    obtain ⟨h,y,z⟩ := (Liver.exact_advice none j c s r).mp ⟨a,x⟩
    exact ⟨h,⟨j,e,y⟩,z⟩

/-- 可有任意多个安排。若到较早发病日为止的行动前缀相同，则首次入脾日相同。 -/
def Compatible (p n : Report) :=
  ∀ u d, p u d → 0 < d ∧
    (∀ v e, p v e → Earlier ⟨u,d⟩ ⟨v,e⟩ → d = e) ∧
    ∀ v t, n v t → ¬Earlier ⟨u,d⟩ ⟨v,t⟩

def firstPossible (p : Report) (x : Cut Liver.Act) :=
  ∃ u d, p u d ∧ Earlier ⟨u,d⟩ x

theorem realizing (p n : Report) (h : Compatible p n) :
    (Liver.Initial (firstPossible p) ∧ Law (firstPossible p)) ∧ marked p n (firstPossible p) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro u ⟨v,d,t,e⟩
    exact Nat.not_le_of_lt (h v d t).1 e.1
  · rintro x y e ⟨v,d,t,j⟩
    exact ⟨v,d,t,chain j e⟩
  · intro u d a t
    constructor
    · rintro ⟨v,e,b,r⟩
      by_cases k : e ≤ d
      · have j : Earlier ⟨v,e⟩ ⟨u,d⟩ := ⟨k,r.2⟩
        exact (h v e b).2.1 u d a j ▸ (show e ≤ t from r.1)
      · exact Nat.le_trans (Nat.le_of_not_ge k) r.1
    · intro k
      exact ⟨u,d,a,k,fun _ _ => rfl⟩
  · rintro u t z ⟨v,e,b,r⟩
    exact (h v e b).2.2 _ _ z r

theorem schedule (p n : Report) (c s : Prop) :
    (∃ h, accepts c s h ∧ marked p n (Liver.project h)) ↔ ¬(c ∧ s) ∧ Compatible p n := by
  constructor
  · rintro ⟨h,j,yes,no⟩
    obtain ⟨k,a,l⟩ := (extension ..).mp ⟨h,j,rfl⟩
    refine ⟨k,fun u d b => ?_⟩
    have hit := (yes u d b d).mpr (Nat.le_refl d)
    refine ⟨Nat.lt_of_not_ge fun z => a u ((yes u d b 0).mpr z),?_,?_⟩
    · intro v e r g
      have z : Earlier ⟨u,d⟩ ⟨v,d⟩ := ⟨Nat.le_refl d,g.2⟩
      exact Nat.le_antisymm g.1 ((yes v e r d).mp (l _ _ z hit))
    · exact fun v t f g => no v t f (l _ _ g hit)
  · rintro ⟨k,b⟩
    obtain ⟨z,a⟩ := realizing p n b
    obtain ⟨h,j,g⟩ := (extension c s _).mpr ⟨k,z⟩
    exact ⟨h,j,g.symm ▸ a⟩

/-- u 上指定首达日，v 上另给阻断窗。预断时点沿用原试验，是否必在一日内到达另设。 -/
def scenario (u v : Plan) (d w : Nat) (c s certain block : Prop) :=
  ∃ h, accepts c s h ∧ atDay (Liver.project h) u d ∧
    (certain → (h u).expects true .liver .spleen 1 2 → Liver.project h ⟨u,1⟩) ∧
    (block → ¬ Liver.project h ⟨v,w⟩)

theorem exact_window (u v : Plan) (d w : Nat) (c s z b : Prop) :
    scenario u v d w c s z b ↔
    ¬(c ∧ s) ∧ 0 < d ∧ (z → d ≤ 1) ∧ (b → ¬ Earlier ⟨u,d⟩ ⟨v,w⟩) := by
  constructor
  · rintro ⟨h,j,a,x,y⟩
    obtain ⟨k,init,l⟩ := (extension ..).mp ⟨h,j,rfl⟩
    obtain ⟨j',_,f⟩ := j
    have pred := ((Liver.separate_advice none _ _ _ _).mp f).1.1 u
    exact ⟨k,Nat.lt_of_not_ge fun q => init u ((a 0).mpr q),
      fun q => (a 1).mp (x q pred.2),fun t e => y t (l _ _ e ((a d).mpr (Nat.le_refl _)))⟩
  · rintro ⟨k,h,f,l⟩
    let p : Report := fun x t => x = u ∧ t = d
    let n : Report := fun x t => x = v ∧ t = w ∧ b
    have ok : Compatible p n := by
      rintro x t ⟨rfl,rfl⟩
      refine ⟨h,fun _ _ g _ => g.2.symm,?_⟩
      rintro y i ⟨rfl,rfl,z'⟩
      exact l z'
    obtain ⟨hist,j,a,r⟩ := (schedule p n c s).mpr ⟨k,ok⟩
    have t := a u d ⟨rfl,rfl⟩
    exact ⟨hist,j,t,fun q _ => (t 1).mpr (f q),fun q => r v w ⟨rfl,rfl,q⟩⟩

theorem same_course (u : Plan) (d w : Nat) (c s z b : Prop) :
    scenario u u d w c s z b ↔ ¬(c ∧ s) ∧ 0 < d ∧ (z → d ≤ 1) ∧ (b → w < d) := by
  have e : Earlier ⟨u,d⟩ ⟨u,w⟩ ↔ d ≤ w := ⟨And.left,fun l => ⟨l,fun _ _ => rfl⟩⟩
  rw [exact_window,e,Nat.not_le]

/-- 旧表全部二十一次转变，只按前站选。未用期望目的地、症状和日数筛行。 -/
def outgoing (i : Site) := rows.filter (fun r => r.prior == organ i)
def inbound (i : Site) (r : Visit) :=
  X18.matched.any fun p =>
    let vs := visits p
    (vs.zip vs.tail).any fun (a,b) =>
      b == r && a.prior == organ (threat 2 i) && a.site == organ i

theorem timings :
    outgoing 0 = [⟨"心","肝",5,"閉塞不通，身痛體重","脾"⟩,
      ⟨"肺","肝",1,"身重體痛","脾"⟩,⟨"肝","肝",3,"體重身痛","脾"⟩] ∧
    ((outgoing 0).filter (inbound 0)).map Visit.gap = [5,1] ∧
    ((outgoing 0).map Visit.site).eraseDups = [organ (Controls 0)] ∧
    blockedRow 2 0 = ["肺","肝","脾","季夏戊己"] ∧
    (NJ53.entries[0]?.map (·.take 3)) = some ["肺","肝","脾"] := by decide

/-- 肥气例只取已见来传的一段。两种校时都放在同一分组下，条内不省略末候。 -/
theorem full_pairs (b : Bool) :
    ∃ f : String → String, ∀ p ∈ X18.matched, ∀ r ∈ visits p, r ∈ outgoing 0 →
      ∀ adopt, both p (fun s t => f s = Grouped.secondary b t) adopt := by
  obtain ⟨f,y⟩ := simultaneous _ (realization false b true).1 (realization false b true).2
  refine ⟨f,fun p k r a z adopt => (y p k adopt).mpr ?_⟩
  obtain ⟨_,prior⟩ := List.mem_filter.mp z
  have ok : X18.matched.all fun p => (visits p).all fun r =>
      r.prior != organ 0 || (p.1.origin != "胃" && p.1.origin != "肾") := by decide
  have g := List.all_eq_true.mp (List.all_eq_true.mp ok _ k) _ a
  rw [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at g
  have e := g.resolve_left (fun n => n (beq_iff_eq.mp prior))
  exact ⟨e.1,.inl e.2⟩

/-- 同源病邪、同一人、同一诊次和同一处置路径都作为试设。优先使用明确来路。 -/
def fromLung (u : Plan) (w : Nat) (c s z b : Prop) (d : Nat) :=
  (∃ r ∈ outgoing 0, inbound 0 r ∧ r.site = organ (Controls 0) ∧ r.gap = d) ∧
    scenario u u d w c s z b

theorem possible_days (u : Plan) (w : Nat) (c s z b : Prop) (d : Nat) :
    fromLung u w c s z b d ↔
      ¬(c ∧ s) ∧ ((d = 1 ∧ (b → w = 0)) ∨ (d = 5 ∧ ¬z ∧ (b → w < 5))) := by
  have paths : (outgoing 0).filter (inbound 0) =
      [⟨"心","肝",5,"閉塞不通，身痛體重","脾"⟩,⟨"肺","肝",1,"身重體痛","脾"⟩] := by decide
  have options : (∃ r ∈ outgoing 0, inbound 0 r ∧ r.site = organ (Controls 0) ∧ r.gap = d) ↔
      d = 1 ∨ d = 5 := by
    have h : ∀ r, r ∈ outgoing 0 ∧ inbound 0 r ↔
        r ∈ (outgoing 0).filter (inbound 0) := fun _ => List.mem_filter.symm
    simp only [← and_assoc, h, paths, List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨r,⟨rfl|rfl,_⟩,rfl⟩
      · exact .inr rfl
      · exact .inl rfl
    · rintro (rfl|rfl)
      · exact ⟨_,⟨.inr rfl,rfl⟩,rfl⟩
      · exact ⟨_,⟨.inl rfl,rfl⟩,rfl⟩
  rw [fromLung,options,same_course]
  constructor
  · rintro ⟨rfl|rfl,a,_,k,l⟩
    · exact ⟨a,.inl ⟨rfl,fun t => by have := l t; omega⟩⟩
    · exact ⟨a,.inr ⟨rfl,fun t => by have := k t; omega,l⟩⟩
  · rintro ⟨a,⟨rfl,l⟩|⟨rfl,n,l⟩⟩
    · exact ⟨.inl rfl,a,by decide,fun _ => Nat.le_refl _,fun t => by rw [l t]; decide⟩
    · exact ⟨.inr rfl,a,by decide,fun t => (n t).elim,l⟩

end Arrival

namespace Windows
open CourseMatching CourseMatching.Grouped MedicalHarness.Global.Books.NJ
open MedicalHarness.Unified.Trajectories.Timed

/-- 对一个已有投影，取相邻三位及中位到末位所历的日数。末候等待不另作一次传变。 -/
abbrev Triple := List String × Nat
def triples : List String → List Nat → List Triple
  | a::b::c::xs, _::d::ds => ([a,b,c],d) :: triples (b::c::xs) (d::ds)
  | _,_ => []

def segments (π : String → String) (r : LS42.Course) :=
  triples (spine π r) ((profile π r).map Prod.snd)

def allowedPair (adopt : Bool) (p : Pair) :=
  p.1.origin != "胃" && (p.1.origin != "肾" || adopt)

theorem permitted (π : String → String) (fix : fixed π) (h : weak NJ53.overcomes π) :
    ∃ f : String → String, ∀ p ∈ X18.matched, ∀ adopt,
      both p (fun s t => f s = π t) adopt ↔ allowedPair adopt p := by
  obtain ⟨f,k⟩ := simultaneous π fix h
  refine ⟨f,fun p t a => ?_⟩
  simpa only [allowedPair,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] using k p t a

def sample (π : String → String) (adopt : Bool) :=
  (X18.matched.filter (allowedPair adopt)).flatMap fun p => segments π p.2

def column (all : List Triple) (i : Site) :=
  (all.filter fun t => t.1 == (blockedRow 2 i).take 3).map Prod.snd

def counts (all : List Triple) := ring.map (column all)

/-- 第三十五难作归属旁证前，先穷尽病传本身准许的三项二选。 -/
abbrev Choice := Bool × Bool × Bool
def view (x : Choice) := reading x.1 x.2.1 x.2.2
def expected (x : Choice) : List (List Nat) :=
  [[5,1],[],if x.1 then [5,5] else [8],[3],
   (if x.2.1 then [if x.1 then 5 else 3] else []) ++ (if x.2.2 then [] else [1])]

set_option maxHeartbeats 2500000 in
theorem tables : ∀ x : Choice, ∀ b,
    let xs := sample (view x) b
    counts xs = expected x ∧ (counts xs).flatten.length = xs.length := by
  rintro ⟨a,b,c⟩
  revert a b c
  decide

/-- 把读法空间限制到九个真正出现的部位，不用外部字符串的任意取值区分模型。 -/
def sites := ["肝","心","脾","肺","肾","胃","膂膀胱","膀胱","小肠"]
def bits (π : String → String) := (π "胃" == "肾",π "膂膀胱" == "心",π "膀胱" == "肾")

theorem equivalent (π : String → String) (h : fixed π) (w : weak NJ53.overcomes π) :
    ∀ s ∈ sites, π s = view (bits π) s := by
  obtain ⟨g,b,u,a⟩ := (all_projections _ h).mp w
  obtain ⟨c,l,m,p,k⟩ := h
  intro s e
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact m
  · exact c
  · exact p
  · exact l
  · exact k
  · rcases g with g|g <;> simp [view,bits,reading,g]
  · rcases b with b|b <;> simp [view,bits,reading,b]
  · rcases u with u|u <;> simp [view,bits,reading,u]
  · exact a

theorem transport (π ρ : String → String) (e : ∀ s ∈ sites, π s = ρ s)
    (r : LS42.Course) (h : r ∈ LS42.routes) : segments π r = segments ρ r := by
  have ok : LS42.routes.all fun v =>
    sites.contains (Routes.site v.start) && v.visits.all (fun d => sites.contains (Routes.site d.2)) :=
    by decide
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok _ h)
  have eq := e _ (List.contains_iff_mem.mp a)
  have aux : ∀ vs : List (Nat × String),
      (vs.all fun d => sites.contains (Routes.site d.2)) → ∀ l ds,
      blocks π l ds r.waits vs = blocks ρ l ds r.waits vs := by
    intro vs
    induction vs with
    | nil => intros; rfl
    | cons v vs ih =>
      intro supp l ds
      rw [List.all_cons,Bool.and_eq_true] at supp
      rcases v with ⟨d,t⟩
      have tEq := e _ (List.contains_iff_mem.mp supp.1)
      rw [blocks,blocks]
      simp only [tEq,ih supp.2]
  simp only [segments,spine,profile,eq,aux _ b]

theorem complete (π : String → String) (h : fixed π) (w : weak NJ53.overcomes π) (b : Bool) :
    counts (sample π b) = expected (bits π) ∧
      (counts (sample π b)).flatten.length = (sample π b).length := by
  have e : sample π b = sample (view (bits π)) b := by
    have aux : ∀ xs : List Pair, (∀ p ∈ xs, p ∈ X18.matched) →
        xs.flatMap (fun p => segments π p.2) = xs.flatMap (fun p => segments (view (bits π)) p.2) := by
      intro xs
      induction xs with
      | nil => intro; rfl
      | cons p xs ih =>
        intro k
        have r := (X18.match_iff.mp (k p (.head _))).2.1
        rw [List.flatMap_cons,List.flatMap_cons,transport _ _ (equivalent _ h w) _ r,
          ih (fun _ t => k _ (.tail _ t))]
    exact aux _ fun _ k => (List.mem_filter.mp k).1
  rw [e]
  exact tables _ b

theorem realized_choices (x : Choice) :
    fixed (view x) ∧ weak NJ53.overcomes (view x) ∧ bits (view x) = x ∧
    (ascribed (view x) ↔ x.1 = false ∧ x.2.2 = true) := by
  refine ⟨(realization ..).1,(realization ..).2,?_⟩
  obtain ⟨a,b,c⟩ := x
  revert a b c
  unfold ascribed
  decide

/-- 只问“含此段且后半段为某个日数吗”。不读起病处，不读未分组的细站。 -/
abbrev Key := Site × Nat
def fields (xs : List (List Nat)) : List Key :=
  (ring.zip xs).flatMap fun p => p.2.map (fun d => (p.1,d))
def asks (x : Choice) (k : Key) := (fields (expected x)).contains k
def identifies (ask : Key → Prop) :=
  ∀ x y, (∀ k, ask k → asks x k = asks y k) → x = y

theorem tests (x : Choice) :
    asks x (2,5) = x.1 ∧ asks x (2,8) = !x.1 ∧
    asks x (4,3) = (!x.1 && x.2.1) ∧ asks x (4,5) = (x.1 && x.2.1) ∧
    asks x (4,1) = !x.2.2 := by
  obtain ⟨a,b,c⟩ := x
  revert a b c
  decide

private theorem force (ask : Key → Prop) (h : identifies ask)
    (x y : Choice) (ne : x ≠ y) (k : Key) (u : List Key)
    (a : fields (expected x) = u) (b : fields (expected y) = u ++ [k]) : ask k := by
  apply Classical.byContradiction
  intro n
  apply ne
  apply h
  intro w e
  have m : k ≠ w := fun eq => n (eq.symm ▸ e)
  simp [asks,a,b,Ne.symm m]

/-- 对所有固定提问集合的必要充分条件，包含关系下恰两组极小解。 -/
theorem stationary (ask : Key → Prop) :
    identifies ask ↔ (ask (2,5) ∨ ask (2,8)) ∧ ask (4,3) ∧ ask (4,5) ∧ ask (4,1) := by
  constructor
  · intro h
    refine ⟨?_,force ask h (false,false,true) (false,true,true) (by decide) _
      [(0,5),(0,1),(2,8),(3,3)] rfl rfl,
      force ask h (true,false,true) (true,true,true) (by decide) _
      [(0,5),(0,1),(2,5),(2,5),(3,3)] rfl rfl,
      force ask h (false,false,true) (false,false,false) (by decide) _
      [(0,5),(0,1),(2,8),(3,3)] rfl rfl⟩
    apply Classical.byContradiction
    intro n
    apply (by decide : (false,false,true) ≠ (true,false,true))
    apply h
    intro k e
    have a : (2,5) ≠ k := fun eq => n (.inl (eq.symm ▸ e))
    have b : (2,8) ≠ k := fun eq => n (.inr (eq.symm ▸ e))
    have l : fields (expected (false,false,true)) = [(0,5),(0,1),(2,8),(3,3)] := rfl
    have r : fields (expected (true,false,true)) = [(0,5),(0,1),(2,5),(2,5),(3,3)] := rfl
    simp [asks,l,r,Ne.symm a,Ne.symm b]
  · rintro ⟨a,b,c,d⟩ x y e
    have i : x.1 = y.1 := by
      rcases a with a|a
      · simpa only [(tests x).1,(tests y).1] using e _ a
      · simpa [(tests x).2.1,(tests y).2.1] using e _ a
    have j : x.2.2 = y.2.2 := by
      simpa [(tests x).2.2.2.2,(tests y).2.2.2.2] using e _ d
    have p := e _ b
    have q := e _ c
    rw [(tests x).2.2.1,(tests y).2.2.1,i] at p
    rw [(tests x).2.2.2.1,(tests y).2.2.2.1,i] at q
    have g : x.2.1 = y.2.1 := by
      cases t : y.1
      · simpa [t] using p
      · simpa [t] using q
    exact Prod.ext i (Prod.ext g j)

/-- 先问痞气对应的五日格，再据答复选择贲豚对应的三日或五日格。 -/
def adaptive (xs : List (List Nat)) : Choice :=
  let answers := fields xs
  let stomach := answers.contains (2,5)
  (stomach,answers.contains (4,if stomach then 5 else 3),!answers.contains (4,1))

theorem recovers (π : String → String) (h : fixed π) (w : weak NJ53.overcomes π) (b : Bool) :
    adaptive (counts (sample π b)) = bits π := by
  have k : ∀ a d e, adaptive (expected (a,d,e)) = (a,d,e) := by decide
  rw [(complete π h w b).1]
  exact k _ _ _

theorem two_fail (code : Choice → Bool × Bool) :
    ¬∀ x y, code x = code y → x = y := by
  intro e
  let choices : List Choice :=
    [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
     (true,false,false),(true,false,true),(true,true,false),(true,true,true)]
  let words := [(false,false),(false,true),(true,false),(true,true)]
  have n : (choices.map code).Nodup := (show choices.Nodup by decide).map code
    (fun i j ne z => ne (e i j z))
  have r := Cycles.subset_bound _ words n fun ⟨a,b⟩ _ =>
    (by decide : ∀ a b, (a,b) ∈ words) a b
  rw [List.length_map] at r
  exact (show ¬ choices.length ≤ words.length by decide) r

/-- 三十五难的归属成立时，只需追问肾位的三日格。 -/
theorem assigned (π : String → String) (h : fixed π) (w : weak NJ53.overcomes π)
    (a : ascribed π) (b : Bool) :
    counts (sample π b) = [[5,1],[],[8],[3],if π "膂膀胱" = "心" then [3] else []] := by
  rw [(complete π h w b).1]
  rcases (remaining π h a).mp w with c|c <;> simp [expected,bits,c,a.2.1,a.2.2]

end Windows
namespace Windows
open CourseMatching Arrival

/-- 仅按五积当传者的干对检索，不预填受病脏。是否真在当令时、是否不受仍须另给。 -/
def byDay (f : Map5) (π : String → String) (adopt : Bool) (token : String) (d : Nat) :=
  ∃ i, letters (f i) = token ∧ (i,d) ∈ fields (counts (sample π adopt))

theorem inverse_lookup (f : Map5) (law : agreesWith NJ53.overcomes f)
    (π : String → String) (fix : fixed π) (w : weak NJ53.overcomes π)
    (b : Bool) (p : Site) (d : Nat) :
    byDay f π b (letters p) d ↔ asks (bits π) (threat 2 p,d) := by
  rw [byDay,(complete π fix w b).1,(no_unseen_edges _).mp law, asks,List.contains_iff_mem]
  constructor
  · rintro ⟨i,r,a⟩
    have k := (direction 2 i p).mp ((names.2.2.2 _ _).mp r)
    exact k.symm ▸ a
  · intro a
    exact ⟨_,congrArg letters ((direction 2 _ _).mpr rfl),a⟩

/-- 任一准许的九部位投影都有同一答案。经问日干、病传日差和预防试验进入同一判定。 -/
theorem liver_window (f : Map5) (law : agreesWith NJ53.overcomes f)
    (π : String → String) (fix : fixed π) (w : weak NJ53.overcomes π)
    (a : Bool) (u : Plan) (t d : Nat) (c s z b : Prop) :
    (byDay f π a "戊己" d ∧ scenario u u d t c s z b) ↔
      ¬(c ∧ s) ∧ ((d = 1 ∧ (b → t = 0)) ∨ (d = 5 ∧ ¬z ∧ (b → t < 5))) := by
  have column0 : ∀ x : Choice, asks x (threat 2 2,d) ↔ d = 1 ∨ d = 5 := by
    rintro ⟨i,j,k⟩
    have eq : threat 2 2 = 0 := rfl
    rw [eq,asks,List.contains_iff_mem]
    cases i <;> cases j <;> cases k <;>
      simp [fields,expected,ring,List.zip,or_comm]
  rw [show "戊己" = letters 2 from rfl, inverse_lookup _ law _ fix w,column0, same_course]
  constructor
  · rintro ⟨rfl|rfl,h,_,q,l⟩
    · exact ⟨h,.inl ⟨rfl,fun x => by have := l x; omega⟩⟩
    · exact ⟨h,.inr ⟨rfl,fun x => by have := q x; omega,l⟩⟩
  · rintro ⟨h,⟨rfl,l⟩|⟨rfl,n,l⟩⟩
    · exact ⟨.inl rfl,h,by decide,fun _ => Nat.le_refl _,fun x => by rw [l x]; decide⟩
    · exact ⟨.inr rfl,h,by decide,fun x => (n x).elim,l⟩

theorem preserve (f : Map5) (law : agreesWith NJ53.overcomes f)
    (π : String → String) (fix : fixed π) (w : weak NJ53.overcomes π)
    (a : Bool) (u : Plan) (t d : Nat) (c s z b : Prop) :
    (byDay f π a "戊己" d ∧ scenario u u d t c s z b) ↔ fromLung u t c s z b d :=
  (liver_window _ law _ fix w ..).trans (possible_days ..).symm

/-- 只在本支试设截至首日确实未传。此时有余下病程，且只余五日一支。 -/
theorem narrows (u : Plan) :
    (fromLung u 0 True False False True 1 ∧ fromLung u 0 True False False True 5) ∧
    (∀ d, fromLung u 1 True False False True d ↔ d = 5) ∧
    (¬∃ d, fromLung u 1 True False True True d) ∧
    (¬∃ d, fromLung u 1 True True False True d) ∧
    ¬∃ d, fromLung u 5 True False False True d := by
  simp [possible_days]

end Windows

/-- 注家适用域的对照。虚实二分试验中把尤氏“治肝实”限作这一枝的依据，
不把未列其余情形当成禁止。李氏通节说按既有宽读。 -/
def you (deficient exception : Bool) := !deficient && !exception

theorem commentaries : ∀ deficient exception,
    (X01.indicated true deficient exception ≠ you deficient exception ↔ exception = false) ∧
    (X01.indicated false deficient exception =
      (X01.indicated true deficient exception || you deficient exception)) ∧
    ¬(X01.indicated true deficient exception ∧ you deficient exception) := by decide

/-- 《金匮悬解》所列剋向；三家温病书直连字串见正文，后三类对象保留各自语境。 -/
theorem external_edges :
    (NJ53.walk NJ53.overcomes "肝" 5 = ["肝","脾","肾","心","肺","肝"]) ∧
    ([((1:Site),3), (1,3),(0,2),(4,1),(4,1)] : List (Site × Site)).all
      (fun z => Controls z.1 == z.2) ∧
    (∀ i, organ i ≠ "心包") ∧ Controls 3 ≠ 1 := by decide

namespace Affine

def line (a b x : Site) := a*x+b
def chart (t g : Map5) := ∃ a b, ∀ i, t (g i) = line a b (t i)
def fifth (f : Map5) (i : Site) := f (f (f (f (f i))))

/-- 仿射放宽下，保留所胜仍迫使其在任何单一坐标中为平移。 -/
theorem forces_shift (t : Map5) (inj : ∀ i j, t i = t j → i = j) (k : chart t Controls) :
    ∃ b, ∀ i, t (Controls i) = advance b (t i) := by
  obtain ⟨a,b,h⟩ := k
  have loop : fifth (line a b) (t 0) = t 0 := by
    unfold fifth
    rw [← h,← h,← h,← h,← h]
    rfl
  have ne : line a b (t 0) ≠ t 0 := fun e =>
    (by decide : Controls 0 ≠ 0) (inj _ _ ((h 0).trans e))
  have short : ∀ a b i, fifth (line a b) i = i → line a b i ≠ i → a = 1 := by decide
  have u := short _ _ _ loop ne
  subst a
  exact ⟨b,fun i => (h i).trans ((by decide : ∀ b i, line 1 b i = advance b i) _ _)⟩

/-- 取两条同位移输入。移寒、移热均把它们送到方向相反的两对。
即使允许一次函数中的系数为零也行不通。 -/
theorem fails (t : Map5) (inj : ∀ i j, t i = t j → i = j) (k : chart t Controls)
    (hot : Bool) : ¬ chart t (Cycles.transfer hot) := by
  obtain ⟨d,r⟩ := forces_shift t inj k
  rintro ⟨a,b,h⟩
  have derivative : ∀ a b d x : Site,
      line a b (advance d x) - line a b x = a*d := by decide
  have eq : ∀ i, t (Cycles.transfer hot (Controls i)) - t (Cycles.transfer hot i) = a*d := by
    intro i
    rw [h,h,r,derivative]
  have y : t 0 - t 1 = t 4 - t 3 := (eq 0).trans (eq 1).symm
  have symmetric : ∀ x y d, advance d x - advance d y = y-x → x = y := by decide
  have i : t 0 = advance d (t 3) := r 3
  have j : t 1 = advance d (t 4) := r 4
  rw [i,j] at y
  exact (by decide : (3:Site) ≠ 4) (inj _ _ (symmetric _ _ _ y))

def extended (f : Map5) := core f ∨ ∃ b, f = onYear b

theorem maximal (g : Map5) (bound : scope g) :
    (∃ t : Map5, (∀ i j, t i = t j → i = j) ∧ chart t Controls ∧ chart t g) ↔ extended g := by
  constructor
  · rintro ⟨t,i,a,b⟩
    rcases bound with k|⟨u,rfl⟩|k
    · exact .inl k
    · exact (fails _ i a u b).elim
    · exact .inr k
  · intro k
    refine ⟨id,fun _ _ h => h,⟨1,2,by decide⟩,?_⟩
    rcases k with ⟨d,rfl⟩|⟨u,rfl⟩
    · exact ⟨1,d,(by decide : ∀ d i, advance d i = line 1 d i) d⟩
    · exact ⟨2,if u then 3 else 2,(by decide : ∀ b i,
        onYear b i = line 2 (if b then 3 else 2) i) u⟩

end Affine

namespace PartialRows

/-- 每列可单独选位移，但坐标重排对全表只有一个。 -/
def catalogue := ring.map advance ++ [Cycles.transfer true,Cycles.transfer false,
  onYear false,onYear true]
def hits (t f : Map5) (d : Site) :=
  (ring.filter fun i => t (f i) == advance d (t i)).length
def best (t f : Map5) := (ring.map (hits t f)).foldr max 0
def total (t : Map5) := (catalogue.map (best t)).sum

theorem best_iff (t f : Map5) (n : Nat) : best t f ≤ n ↔ ∀ d, hits t f d ≤ n := by
  change max (hits t f 0) (max (hits t f 1) (max (hits t f 2)
    (max (hits t f 3) (max (hits t f 4) 0)))) ≤ n ↔ _
  constructor
  · intro k d
    rcases Cycles.five d with rfl|rfl|rfl|rfl|rfl <;> omega
  · intro h
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    have e := h 4
    omega

def normalize (t : Map5) (i : Site) := (t i - t 0) * inverse (t 1 - t 0)

theorem normalized (t : Map5) (n : ∀ i j, t i = t j → i = j) :
    normalize t 0 = 0 ∧ normalize t 1 = 1 ∧
    (∀ i j, normalize t i = normalize t j → i = j) ∧
    total t ≤ total (normalize t) := by
  have e : t 1 ≠ t 0 := fun z => (show (1:Site) ≠ 0 by decide) (n _ _ z)
  have a : ∀ x y : Site, y ≠ x →
      (x-x)*inverse (y-x) = 0 ∧ (y-x)*inverse (y-x) = 1 ∧ inverse (y-x) ≠ 0 := by decide
  obtain ⟨b,c,k⟩ := a _ _ e
  have j : ∀ x y z u : Site, u ≠ 0 → (x-z)*u = (y-z)*u → x = y := by decide
  refine ⟨b,c,fun i l h => n _ _ (j _ _ _ _ k h),?_⟩
  have diff : ∀ x y z u d : Site, u ≠ 0 → x = advance d y →
      (x-z)*u = advance (d*u) ((y-z)*u) := by decide
  have col : ∀ f, best t f ≤ best (normalize t) f := by
    intro f
    apply (best_iff ..).mpr
    intro d
    apply Nat.le_trans _ ((best_iff ..).mp (Nat.le_refl (best (normalize t) f))
      (d * inverse (t 1 - t 0)))
    unfold hits
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro i _ h
    exact beq_iff_eq.mpr (diff _ _ _ _ _ k (beq_iff_eq.mp h))
  unfold total
  generalize catalogue = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (col _) ih

def candidate (a b c i : Site) := ([0,1,a,b,c] : List Site)[i.val]?.getD 0

set_option maxHeartbeats 2000000 in
theorem six :
    ∀ a b c : Site, [(0:Site),1,a,b,c].Nodup → total (candidate a b c) ≤ 32 ∧
      (total (candidate a b c) = 32 ↔ a = 2 ∧ b = 3 ∧ c = 4) := by decide

theorem maximum (t : Map5) (n : ∀ i j, t i = t j → i = j) :
    total t ≤ 32 ∧ (total t = 32 → normalize t = id) := by
  obtain ⟨b,c,h,e⟩ := normalized t n
  let u := normalize t
  have repr : normalize t = candidate (u 2) (u 3) (u 4) := by
    funext i
    rcases Cycles.five i with rfl|rfl|rfl|rfl|rfl
    · exact b
    · exact c
    all_goals rfl
  have k : (ring.map (normalize t)).Nodup :=
    (show ring.Nodup by decide).map _ (fun i j ne z => ne (h i j z))
  change [normalize t 0,normalize t 1,u 2,u 3,u 4].Nodup at k
  rw [b,c] at k
  obtain ⟨bound,tight⟩ := six _ _ _ k
  rw [repr] at e
  refine ⟨Nat.le_trans e bound,fun eq => ?_⟩
  obtain ⟨a,b',c'⟩ := tight.mp (Nat.le_antisymm bound (eq ▸ e))
  rw [repr,a,b',c']
  funext i
  exact (show ∀ j, candidate 2 3 4 j = id j by decide) i

theorem witness : total id = 32 ∧ catalogue.map (best id) = [5,5,5,5,5,2,3,1,1] ∧
    (catalogue.zip [0,1,2,3,4,1,1,0,0]).map (fun p => hits id p.1 p.2) =
      catalogue.map (best id) := by decide

end PartialRows

namespace Reverse
open WarmCourse

/-- 王按所引“從所勝來”取受者看来源。有据的五邪分类本身不设深浅。 -/
def byOrigin (recipient donor : Site) :=
  NJCore.applyTable NJ48.relations [directionName recipient donor]

theorem orientation :
    (∀ i j, "微邪" ∈ byOrigin i j ↔ Controls i = j) ∧
    (∀ i j, "贼邪" ∈ byOrigin i j ↔ Controls j = i) ∧
    byOrigin 1 3 = ["微邪"] ∧ byOrigin 3 1 = ["贼邪"] ∧
    WBCore.answers WB01G.paths[9] ["微邪"] = [] ∧
    WBCore.answers WB01G.paths[10] ["心疟","微邪"] = [] ∧
    WBCore.answers WB01G.paths[10] ["心疟","兼秽","舌浊","口气重"] = ["安宫牛黄丸"] := by decide

/-- 四个试设分别为初受处给出邪源、心包按心位求来向、采徐氏排除深入、
所取入营事件足以判为深入。所有项只就本病程的同一次相传。 -/
def joined (p : Process) (source target xu depth : Prop) :=
  ∃ weiClass deep : Times,
    (∀ u, p.lung 0 → p.sac u → source → target → "微邪" ∈ byOrigin 1 3 → weiClass u) ∧
    (∀ u, xu → weiClass u → ¬deep u) ∧
    ∀ u, depth → (layers p).ying u → deep u

theorem scope_iff (p : Process) (h : Common p) (s t x d : Prop) :
    joined p s t x d ↔ (s ∧ t ∧ x ∧ d → ∀ u, ¬(layers p).ying u) := by
  constructor
  · rintro ⟨_,_,a,b,c⟩ ⟨s',t',x',d'⟩ u y
    exact b u x' (a u h.onset y s' t' (by decide)) (c u d' y)
  · intro z
    refine ⟨fun u => s ∧ t ∧ p.sac u,fun u => d ∧ (layers p).ying u,?_,?_,?_⟩
    · exact fun _ _ a b c _ => ⟨b,c,a⟩
    · exact fun u a b c => z ⟨b.1,b.2.1,a,c.1⟩ u c.2
    · exact fun _ a b => ⟨a,b⟩

theorem image (w : Positions) (y : Layers) (s t x d : Prop) :
    (∃ p, Common p ∧ places p = w ∧ layers p = y ∧ joined p s t x d) ↔
    (Located w ∧ Phased y ∧ Link w y) ∧ (s ∧ t ∧ x ∧ d → ∀ u, ¬y.ying u) := by
  constructor
  · rintro ⟨p,h,rfl,rfl,k⟩
    exact ⟨(joint_image ..).mp ⟨p,h,rfl,rfl⟩,(scope_iff p h ..).mp k⟩
  · rintro ⟨base,k⟩
    obtain ⟨p,h,rfl,rfl⟩ := (joint_image ..).mpr base
    exact ⟨p,h,rfl,rfl,(scope_iff p h ..).mpr k⟩

/-- 不限定总时长。四项全开排除任何逆传标志，但尚有未传实例。
少开任何一项，原来每一条病程都能扩充。 -/
theorem sharp (s t x d : Prop) :
    (∃ p, Common p ∧ joined p s t x d) ∧
    ((∃ p, Common p ∧ joined p s t x d ∧ ∃ i, p.conditions.reverse i) ↔ ¬(s ∧ t ∧ x ∧ d)) ∧
    ((∀ p, Common p → joined p s t x d) ↔ ¬(s ∧ t ∧ x ∧ d)) := by
  have every : ¬(s ∧ t ∧ x ∧ d) → ∀ p, Common p → joined p s t x d :=
    fun k p h => (scope_iff p h ..).mpr fun z => (k z).elim
  have obstruction : ∀ p, Common p → joined p s t x d →
      ∀ i, p.conditions.reverse i → ¬(s ∧ t ∧ x ∧ d) := by
    intro p h a i r z
    obtain ⟨u,_,y⟩ := (cross_time h i).1 r
    exact (scope_iff p h ..).mp a z u y
  have a := (direct_ok False).1
  have b := (direct_ok True).1
  have r : (direct True).conditions.reverse 0 := ⟨rfl,trivial⟩
  exact ⟨⟨_,a,(scope_iff _ a ..).mpr (fun _ _ y => y.2)⟩,
    ⟨fun ⟨_,h,k,i,v⟩ => obstruction _ h k i v,fun k => ⟨_,b,every k _ b,0,r⟩⟩,
    ⟨fun k => obstruction _ b (k _ b) 0 r,every⟩⟩

end Reverse
end MedicalHarness.Unified.PhaseSynthesis
