import MedicalHarness.Studies.JG02B
import MedicalHarness.Studies.NJ57
import MedicalHarness.Studies.WB01E
import MedicalHarness.Studies.WB01F
import MedicalHarness.Studies.WB02E
import MedicalHarness.Studies.WB02H
import MedicalHarness.Studies.WB02I
import MedicalHarness.Global.Interpretation.ActionDomains
import MedicalHarness.Unified.Core

/-! 病名的有据路径、异传、合证和处置。各次只接同一人同次已对齐的记录。
    布尔值用于记录有没有本题所列依据。没有依据不作医学否定。 -/
namespace MedicalHarness.Unified.Dampness

open MedicalHarness.Studies
open MedicalHarness.Studies.WBCore
open MedicalHarness.Global MedicalHarness.Global.Interpretation
open ActionDomains Regions

namespace Routes

/-- 每项只问指定来源的证据。暑兼湿热与湿聚热蒸只向同见湿热投影。 -/
structure Six where
  family : Bool
  headCold : Bool
  wind : Bool
  summer : Bool
  moistHeat : Bool
  warm : Bool
  deriving DecidableEq

/-- 《金匮》湿家第十五条正文的两个表现接第二十一条。 -/
def extend (j : List String) :=
  if JGCore.check JG02B.branches[4] j then "一身尽疼" :: "发热" :: j else j

def read (short : Bool) (j w : List String) : Six :=
  ⟨j.contains "湿家", JGCore.check (if short then JG02B.branches[15]
      else JG02B.branches[14]) j, JGCore.check JG02B.branches[17] (extend j),
    w.contains "暑兼湿热",
    w.contains "暑兼湿热" || w.contains "湿聚热蒸" || w.contains "湿热上焦未清",
    matchesPath WB01E.paths[1] w || matchesPath WB01F.paths[0] w⟩

def possible (short : Bool) (a : Six) : Bool :=
  (short || !a.headCold || a.family) && (!a.summer || a.moistHeat)

/-- 给出诊候见证。只用病程、原始证据槽和已给的湿家，不预填风湿、湿温、头中寒湿。 -/
def supply (b : Bool) (g : List String) := if b then g else []

def jin (short family cold wind : Bool) :=
  supply family ["湿家"] ++
  supply cold (if short then JG02B.branches[15].needs else JG02B.branches[14].needs.tail) ++
  supply wind JG02B.branches[17].needs

def wu (summer heat warm : Bool) :=
  supply summer ["暑兼湿热"] ++ supply heat ["湿聚热蒸"] ++ supply warm WB01F.paths[0].needs

theorem attainable (short : Bool) (a : Six) (h : possible short a = true) :
    read short (jin short a.family a.headCold a.wind) (wu a.summer a.moistHeat a.warm) = a := by
  have left : ∀ s f c v : Bool, (s || !c || f) = true →
      let j := jin s f c v
      j.contains "湿家" = f ∧
      JGCore.check (if s then JG02B.branches[15] else JG02B.branches[14]) j = c ∧
      JGCore.check JG02B.branches[17] (extend j) = v := by decide
  have right : ∀ s t w : Bool, (!s || t) = true →
      let g := wu s t w
      g.contains "暑兼湿热" = s ∧
      (g.contains "暑兼湿热" || g.contains "湿聚热蒸" || g.contains "湿热上焦未清") = t ∧
      (matchesPath WB01E.paths[1] g || matchesPath WB01F.paths[0] g) = w := by decide
  obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨l₁,l₂,l₃⟩ := left short a.family a.headCold a.wind p
  obtain ⟨r₁,r₂,r₃⟩ := right a.summer a.moistHeat a.warm q
  unfold read
  rw [l₁,l₂,l₃,r₃,r₂,r₁]

/-- 任意长度的局部资料只受这两项限制。反向构造同时实现整组六项。 -/
theorem exact_image (short : Bool) (a : Six) :
    (∃ j w, read short j w = a) ↔ possible short a = true := by
  constructor
  · rintro ⟨j,w,rfl⟩
    have hh : JGCore.check JG02B.branches[14] j = true → j.contains "湿家" = true := by
      intro h
      exact List.contains_iff_mem.mpr ((JGCore.exact_check _ _).mp h "湿家" (by decide))
    rw [possible, Bool.and_eq_true]
    constructor
    · cases short <;> simp [read] <;> grind
    · simp [read]; grind
  · exact fun h => ⟨_,_,attainable short a h⟩

/-- 六项中的任一项都不能由另外五项确定。以下每行只改变该项。
    前三项按《金匮》，后三项按吴氏。两种读法都使用同一组见证。 -/
def pair (short : Bool) (a b : Six) := possible short a && possible short b

theorem six_necessary (short : Bool) :
    pair short ⟨false,false,false,false,false,false⟩ ⟨true,false,false,false,false,false⟩ ∧
    pair short ⟨true,false,false,false,false,false⟩ ⟨true,true,false,false,false,false⟩ ∧
    pair short ⟨true,false,false,false,false,false⟩ ⟨true,false,true,false,false,false⟩ ∧
    pair short ⟨false,false,false,false,true,false⟩ ⟨false,false,false,true,true,false⟩ ∧
    pair short ⟨false,false,false,false,false,false⟩ ⟨false,false,false,false,true,false⟩ ∧
    pair short ⟨false,false,false,false,true,false⟩ ⟨false,false,false,false,true,true⟩ := by
  cases short <;> decide

theorem calibration :
    JG02B.branches[4].conclusion = "一身尽疼，发热，身色如熏黄" ∧
    JG02B.branches[14].conclusion = JG02B.branches[15].conclusion ∧
    (read true JG02B.branches[15].needs []).headCold ∧
    !(read false JG02B.branches[15].needs []).headCold ∧
    (read false ["湿家","日晡所剧"] []).wind ∧
    !(read false ["湿家"] []).wind ∧
    (read false [] WB01E.paths[1].needs).warm ∧
    !(read false [] WB01E.paths[0].needs).warm ∧
    (read false [] WB02I.paths[0].needs).moistHeat ∧
    !(read false [] WB02I.paths[0].needs).warm := by decide

end Routes

namespace Recipes
open Routes

/-- 中焦五种正气散，依次读回第五十八至六十二条。 -/
abbrev Five := Bool × Bool × Bool × Bool × Bool

def get (g : List String) : Five :=
  (matchesPath WB02H.paths[4] g, matchesPath WB02H.paths[5] g,
   matchesPath WB02H.paths[6] g, matchesPath WB02H.paths[7] g,
   matchesPath WB02H.paths[8] g)

def give (m : Five) : List String :=
  supply m.1 WB02H.paths[4].needs ++ supply m.2.1 WB02H.paths[5].needs ++
  supply m.2.2.1 WB02H.paths[6].needs ++ supply m.2.2.2.1 WB02H.paths[7].needs ++
  supply m.2.2.2.2 WB02H.paths[8].needs

/-- 白与白滑均不与本次同处纯黄同录的附加试验。只在这三个原槽上用。 -/
def coherent (g : List String) :=
  ¬("舌黄脘闷" ∈ g ∧ ("舌白" ∈ g ∨ "舌白滑" ∈ g))

def allowed (m : Five) := !(m.2.2.1 && (m.2.1 || m.2.2.2.1))

set_option maxHeartbeats 1400000 in
theorem synthesize :
    ∀ a b c d e : Bool,
    let m : Five := (a,b,c,d,e)
    get (give m) = m ∧
    (!( (give m).contains "舌黄脘闷" &&
      ((give m).contains "舌白" || (give m).contains "舌白滑"))) = allowed m := by decide

theorem recover (m : Five) : get (give m) = m ∧ (coherent (give m) ↔ allowed m = true) := by
  obtain ⟨a,b,c,d,e⟩ := m
  obtain ⟨p,q⟩ := synthesize a b c d e
  exact ⟨p,by rw [← q]; simp [coherent]; grind⟩

theorem exact_restriction (m : Five) :
    (∃ g, coherent g ∧ get g = m) ↔ allowed m = true := by
  refine (Core.projection (fun z => allowed z = true) coherent get ?_
    (fun z h => ⟨_,(recover z).2.mpr h,(recover z).1⟩) m).symm
  intro g h
  unfold allowed get
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro p
  replace p := (Bool.and_eq_true _ _).mp p
  replace p := And.intro p.1 ((Bool.or_eq_true _ _).mp p.2)
  rcases p with ⟨c,b | d⟩
  · exact h ⟨(matches_iff _ _).mp c _ (by decide), .inl ((matches_iff _ _).mp b _ (by decide))⟩
  · exact h ⟨(matches_iff _ _).mp c _ (by decide), .inr ((matches_iff _ _).mp d _ (by decide))⟩

theorem same_method :
    get WB02H.paths[7].needs = (false,false,false,true,false) ∧
    get WB02H.paths[8].needs = (false,false,false,false,true) ∧
    WB02H.paths[7].options = ["四加减正气散"] ∧
    WB02H.paths[8].options = ["五加减正气散"] ∧
    get ["秽湿着里"] = (false,false,false,false,false) := by decide

end Recipes

namespace Transfer

/-- 病人和事件对齐、采纳吴氏风湿释、汗多降为汗出、杨说、虞说、
    沈说、阳脉读浮、脉位脉义对齐各自可撤。 -/
structure Reading where
  same : Prop
  toWind : Prop
  toSweat : Prop
  yang : Prop
  yu : Prop
  shen : Prop
  variant : Bool
  toFloat : Prop

/-- 直接所见留有独立来源。头部多汗不能由“汗多”补。 -/
structure Record where
  j : List String
  w : List String
  headProfuse : Prop

def joint (r : Reading) (s : Record) :=
  r.same ∧ matchesPath WB02I.paths[2] s.w = true

def floating (v : Bool) :=
  "阳浮" ∈ NJCore.applyTable NJ57.pulses ["湿温", if v then "异读" else "正文"]

theorem pulse_read (v : Bool) : floating v ↔ v = true := by unfold floating; cases v <;> decide

def named (r : Reading) (s : Record) :=
  (joint r s ∧ r.yang) ∨ (s.headProfuse ∧ r.yu) ∨
  (JGCore.Applies JG02B.branches[0] s.j ∧ r.shen)

/-- 《难经》阳弱、阴小急仍在。仅“阳浮”可能接本题目标。 -/
theorem old_terms :
    WB02I.paths[2].needs = ["湿郁经脉","身热身痛","汗多自利","胸腹白疹","内外合邪"] ∧
    JG02B.branches[18].needs = ["风湿","脉浮","身重","汗出","恶风"] ∧
    JG02B.branches[18].conclusion = "防己黄耆汤主之" ∧
    NJCore.applyTable NJ57.pulses ["湿温","正文"] = ["阳弱","阴小急","阳濡"] ∧
    NJCore.applyTable NJ57.pulses ["湿温","异读"] = ["阳弱","阴小急","阳浮"] := by decide

structure State where
  wind : Prop
  sweat : Prop
  wetWarm : Prop
  floatingPulse : Prop
  formula : Prop

def rules (r : Reading) (s : Record) (m : State) :=
  (("风湿" ∈ s.j ∨ JGCore.Applies JG02B.branches[17] (Routes.extend s.j) ∨
    (joint r s ∧ r.toWind)) → m.wind) ∧
  (("汗出" ∈ s.j ∨ (joint r s ∧ r.toSweat)) → m.sweat) ∧
  (named r s → m.wetWarm) ∧
  (("脉浮" ∈ s.j ∨ (m.wetWarm ∧ floating r.variant ∧ r.toFloat)) → m.floatingPulse) ∧
  (m.wind → m.floatingPulse → "身重" ∈ s.j → m.sweat → "恶风" ∈ s.j → m.formula)

def lower (r : Reading) (s : Record) : State :=
  let a := "风湿" ∈ s.j ∨ JGCore.Applies JG02B.branches[17] (Routes.extend s.j) ∨
    (joint r s ∧ r.toWind)
  let b := "汗出" ∈ s.j ∨ (joint r s ∧ r.toSweat)
  let c := "脉浮" ∈ s.j ∨ (named r s ∧ floating r.variant ∧ r.toFloat)
  ⟨a,b,named r s,c,a ∧ c ∧ "身重" ∈ s.j ∧ b ∧ "恶风" ∈ s.j⟩

theorem consistent (r : Reading) (s : Record) : rules r s (lower r s) :=
  ⟨id,id,id,id,fun a b c d e => ⟨a,b,c,d,e⟩⟩

theorem necessary (r : Reading) (s : Record) :
    (∀ m, rules r s m → m.formula) ↔ (lower r s).formula := by
  constructor
  · exact fun h => h _ (consistent r s)
  · rintro ⟨a,b,c,d,e⟩ m ⟨p,q,t,u,v⟩
    exact v (p a) (u (b.imp_right (fun ⟨i,j,k⟩ => ⟨t i,j,k⟩))) c (q d) e

theorem open_when_missing (r : Reading) (s : Record) (h : ¬(lower r s).formula) :
    Underdetermined (rules r s) State.formula := by
  exact ⟨⟨⟨True,True,True,True,True⟩,⟨fun _ => trivial,fun _ => trivial,fun _ => trivial,
    fun _ => trivial,fun _ _ _ _ _ => trivial⟩,trivial⟩,⟨_,consistent r s,h⟩⟩

/-- 只补身重、恶风，未另给风湿、脉浮、汗出、头多汗、湿痹。 -/
def trial (w : List String) : Record := ⟨["身重","恶风"],w,False⟩

theorem only_route (r : Reading) (w : List String) :
    (∀ m, rules r (trial w) m → m.formula) ↔
    (∀ x ∈ WB02I.paths[2].needs, x ∈ w) ∧ r.same ∧ r.toWind ∧ r.toSweat ∧
      r.yang ∧ r.variant = true ∧ r.toFloat := by
  have h₁ : ¬JGCore.Applies JG02B.branches[17] (Routes.extend ["身重","恶风"]) :=
    fun h => by have := (JGCore.exact_check _ _).mpr h; revert this; decide
  have h₂ : ¬JGCore.Applies JG02B.branches[0] ["身重","恶风"] :=
    fun h => by have := (JGCore.exact_check _ _).mpr h; revert this; decide
  rw [necessary, ← matches_iff]
  simp [lower,trial,named,joint,h₁,h₂,pulse_read]
  grind

def adopted : Reading := ⟨True,True,True,True,False,False,true,True⟩

theorem added_evidence :
    (∀ m, rules adopted (trial WB02I.paths[2].needs) m → m.formula) ∧
    Underdetermined (rules { adopted with variant := false } (trial WB02I.paths[2].needs))
      State.formula ∧
    Underdetermined (rules { adopted with yang := False, yu := True }
      (trial WB02I.paths[2].needs)) State.formula ∧
    (∀ m, rules { adopted with variant := false, yang := False }
      ⟨["身重","恶风","脉浮"],WB02I.paths[2].needs,False⟩ m → m.formula) := by
  refine ⟨(only_route _ _).mpr ⟨fun _ => id,trivial,trivial,trivial,trivial,rfl,trivial⟩,
    open_when_missing _ _ ?_,open_when_missing _ _ ?_,(necessary _ _).mpr ?_⟩
  · rw [← necessary, only_route]; simp
  · rw [← necessary, only_route]; simp
  · exact ⟨.inr (.inr ⟨⟨trivial,by decide⟩,trivial⟩),.inl (by decide),by decide,
      .inr ⟨⟨trivial,by decide⟩,trivial⟩,by decide⟩

end Transfer

namespace Mixture

/-- 只比较九项强读。不把同一门下的编次作病名，也不把病名与当前病机同义化。 -/
structure Reading where
  allHot : Prop
  byMonth : Prop
  byMix : Prop
  noSummer : Prop
  byLower : Prop
  split : Prop
  byHeading : Prop
  separate : Prop
  toWu : Prop

/-- 所有试例均涉及湿。同一人局部所受之寒单列。 -/
structure Evidence where
  heatTitle : Prop
  notHeated : Prop
  lowerCold : Prop
  noSplit : Prop
  cold : Prop
  summerMonth : Prop
  notSummerIllness : Prop
  fourMixed : Prop
  warmHeading : Prop

structure Account where
  heated : Prop
  cold : Prop
  summerIllness : Prop
  upperHotLowerCold : Prop
  warm : Prop

def model (r : Reading) (e : Evidence) (m : Account) :=
  (e.notHeated → ¬ m.heated) ∧ (e.noSplit → ¬ m.upperHotLowerCold) ∧
  (e.cold → m.cold) ∧ (e.notSummerIllness → ¬ m.summerIllness) ∧
  (r.allHot → e.heatTitle → m.heated) ∧
  (r.byMonth → e.summerMonth → m.summerIllness) ∧
  (r.byMix → e.fourMixed → m.summerIllness) ∧
  (r.noSummer → m.cold → ¬ m.summerIllness) ∧
  (r.byLower → e.heatTitle → e.lowerCold → m.cold) ∧
  (r.split → e.heatTitle → m.cold → m.upperHotLowerCold) ∧
  (r.byHeading → e.warmHeading → m.warm) ∧
  (r.separate → m.cold → ¬ m.warm) ∧
  (r.toWu → m.summerIllness → m.warm)

def extension (r : Reading) (e : Evidence) : Account :=
  let c := e.cold ∨ (r.byLower ∧ e.heatTitle ∧ e.lowerCold)
  let s := (r.byMonth ∧ e.summerMonth) ∨ (r.byMix ∧ e.fourMixed)
  ⟨r.allHot ∧ e.heatTitle,c,s,r.split ∧ e.heatTitle ∧ c,
   (r.byHeading ∧ e.warmHeading) ∨ (r.toWu ∧ s)⟩

/-- 对任意给证，最小补全被排除就没有其他补全。其余情况下有同一套构造。 -/
theorem extend_iff (r : Reading) (e : Evidence) :
    (∃ m, model r e m) ↔ model r e (extension r e) := by
  constructor
  · rintro ⟨m,h⟩
    simp only [model,extension] at h ⊢
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> grind
  · exact fun h => ⟨_,h⟩

def early : Evidence := ⟨True,True,False,False,False,False,False,False,False⟩
def localCold : Evidence := ⟨True,False,True,True,False,False,False,False,False⟩
def season : Evidence := ⟨False,False,False,False,True,True,True,False,False⟩
def mixed : Evidence := ⟨False,False,False,False,True,False,False,True,True⟩

/-- 四份给证共用 r，补全是同一张表。每行另有允许的病机取值。 -/
def group (r : Reading) :=
  ∃ m : {e // e ∈ [early,localCold,season,mixed]} → Account, ∀ i, model r i.val (m i)

def obstructed (r : Reading) :=
  r.allHot ∨ r.byMonth ∨ (r.byMix ∧ r.noSummer) ∨ (r.byLower ∧ r.split) ∨
    (r.byHeading ∧ r.separate) ∨ (r.byMix ∧ r.toWu ∧ r.separate)

/-- 同一读法用于四例。最后一项三方转用不能只用两两试验检出。 -/
theorem four_iff (r : Reading) : group r ↔ ¬obstructed r := by
  rw [group,Core.fixed (fun i : {e // e ∈ [early,localCold,season,mixed]} => model r i.val)]
  simp only [Subtype.forall,extend_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq]
  simp [model,extension,early,localCold,season,mixed,obstructed]
  grind

/-- 极大可保留集合。局部客寒的两项恰取其一。其余按是否承认杂感为暑病、
    是否从编次命名分四类。 -/
def row (l p t : Bool) : Reading :=
  ⟨False,False,p,!p,l,!l,t,!t,(!p || t)⟩

def sub (r q : Reading) :=
  (r.allHot → q.allHot) ∧ (r.byMonth → q.byMonth) ∧
  (r.byMix → q.byMix) ∧ (r.noSummer → q.noSummer) ∧
  (r.byLower → q.byLower) ∧ (r.split → q.split) ∧
  (r.byHeading → q.byHeading) ∧ (r.separate → q.separate) ∧ (r.toWu → q.toWu)

theorem maximal (l p t : Bool) :
    group (row l p t) ∧ ∀ r, group r → sub (row l p t) r → sub r (row l p t) := by
  cases l <;> cases p <;> cases t <;>
    simp [four_iff,sub,row,obstructed] <;> grind

/-- 若另给中暑兼寒湿，必须关掉排暑、避免转入湿温后再排斥它。
    此时可直接选保留杂感属暑的极大组。四例、五例用同一次扩充。 -/
private theorem envelope (r : Reading) (extra : Prop) :
    (group r ∧ (extra → ¬r.noSummer ∧ ¬(r.toWu ∧ r.separate))) ↔
      ∃ l p, (extra → p = true) ∧ ∃ t, sub r (row l p t) := by
  rw [four_iff]
  constructor
  · rintro ⟨a,d⟩
    classical
    refine ⟨decide r.byLower,decide (r.byMix ∨ extra),by simp; grind,
      decide (¬r.separate),?_⟩
    simp [sub,row]
    unfold obstructed at a
    grind
  · rintro ⟨l,p,k,t,h⟩
    have a := (four_iff _).mp (maximal l p t).1
    simp [row,sub] at h
    unfold obstructed at a ⊢
    simp [row] at a
    grind

theorem covered (r : Reading) :
    group r ↔ ∃ l p t, sub r (row l p t) := by
  simpa using envelope r False

end Mixture

namespace Course

/-- “转黑”是否须先有乾黄起刺，注文是否承认此次演变的前段。 -/
structure Reading where
  independent : Prop
  countEarlier : Prop

/-- 同次发作，按就诊先后附上此前乾黄起刺的逐次判定。这里是完整补全。
    未记时须分别检验两种取值，不能在输入时直接置为假。 -/
structure Tongue where
  earlier : List Bool
  dry : Bool
  turnedBlack : Bool

def before (t : Tongue) := true ∈ t.earlier

def endorsed (r : Reading) (t : Tongue) :=
  t.dry = true ∨ (t.turnedBlack = true ∧ (r.independent ∨ before t))

def barred (r : Reading) (t : Tongue) :=
  ¬(t.dry = true ∨ (r.countEarlier ∧ t.turnedBlack = true ∧ before t))

def clash (r : Reading) (t : Tongue) :=
  t.dry = false ∧ t.turnedBlack = true ∧
    ((r.independent ∧ ¬ before t) ∨ (before t ∧ ¬ r.countEarlier))

theorem conflict (r : Reading) (t : Tongue) :
    endorsed r t ∧ barred r t ↔ clash r t := by
  simp [endorsed,barred,clash]
  grind

/-- 任意长度前史只需补一项。这一位可以逐次更新，不取病名作替代。 -/
theorem append (xs ys : List Bool) :
    true ∈ (xs ++ ys) ↔ true ∈ xs ∨ true ∈ ys := List.mem_append

def result (r : Reading) (xs : List Bool) (d b : Bool) :=
  (endorsed r ⟨xs,d,b⟩, barred r ⟨xs,d,b⟩)

theorem minimum (xs ys : List Bool) :
    (∀ r d b, result r xs d b = result r ys d b) ↔
      (true ∈ xs ↔ true ∈ ys) := by
  constructor
  · intro h
    have p := congrArg Prod.fst (h ⟨False,True⟩ false true)
    simpa [result,endorsed,before] using p
  · intro h r d b
    simp [result,endorsed,barred,before,h]

variable {X : Type}

/-- 在共同的非舌候前件下，先分验这条的宜、禁。 -/
def accepted (r : Reading) (t : Tongue) (a b : X) (exclusive : Prop) :=
  Possible (Valid (Requires a (endorsed r t)) (fun _ => False)
    (Requires b (barred r t)) exclusive False)

theorem pointwise (r : Reading) (t : Tongue) (a b : X) (exclusive : Prop) :
    accepted r t a b exclusive ↔ ¬(exclusive ∧ a = b ∧ clash r t) := by
  unfold accepted
  rw [valid_iff, ← conflict]
  constructor
  · rintro ⟨h,_⟩ ⟨e,eq,p,n⟩
    exact h e a ⟨p,rfl⟩ ⟨n,eq⟩
  · exact fun h => ⟨fun e _ p n => h ⟨e,p.2.symm.trans n.2,p.1,n.1⟩,False.elim⟩

/-- 允许任意长前史。转黑而当前明确不具乾黄起刺，前段有与无分别构成必要试验。 -/
theorem all_histories (r : Reading) (a b : X) (exclusive : Prop) :
    (∀ t, accepted r t a b exclusive) ↔
      (exclusive → a = b → ¬r.independent ∧ r.countEarlier) := by
  constructor
  · intro h e q
    have x := (pointwise r ⟨[false],false,true⟩ a b exclusive).mp (h _)
    have y := (pointwise r ⟨[true],false,true⟩ a b exclusive).mp (h _)
    simp [clash,before,e,q] at x y
    exact ⟨x,y⟩
  · intro h t
    rw [pointwise]
    rintro ⟨e,q,_,_,u⟩
    exact u.elim (fun v => (h e q).1 v.1) (fun v => v.2 (h e q).2)

def strong : Reading := ⟨True,False⟩
def linked : Reading := ⟨False,True⟩

theorem both_reached :
    endorsed linked ⟨[true],false,true⟩ ∧ ¬barred linked ⟨[true],false,true⟩ ∧
    barred linked ⟨[false],false,true⟩ ∧ ¬endorsed linked ⟨[false],false,true⟩ ∧
    clash strong ⟨[true],false,true⟩ ∧ clash strong ⟨[false],false,true⟩ := by
  simp [endorsed,barred,clash,before,linked,strong]

/-- 外篇只补原表没有的局部证据，不从章题推症状。保持原条的合取与条件性。
    第六条取承前读，第三十五条只问加药许可。 -/
def sixth := ["湿热证","发痉","神昏笑妄","脉洪数有力","开泄不效","大便数日不通"]
def thirtyFive := ["湿热证","口渴","苔黄起刺","脉弦缓","囊缩舌硬","谵语昏不知人",
  "两手搐搦","脉有力","大便不通"]
def thirtySix := ["湿热证","发痉","撮空","神昏笑妄","大便不通"]

structure Actions (X : Type) where
  gentle : X
  addDrug : X
  purge : X
  smaller : X
  stop : X
  attack : X

def positive (r : Reading) (t : Tongue) (x w : List String) (a : Actions X) : Region X :=
  fun z => (sixth ⊆ x ∧ z = a.gentle) ∨
    (thirtySix ⊆ x ∧ endorsed r t ∧ z = a.purge) ∨
    (matchesPath WB02E.paths[3] w = true ∧ z = a.smaller)

def negative (r : Reading) (t : Tongue) (x w : List String) (a : Actions X) : Region X :=
  fun z => (thirtySix ⊆ x ∧ barred r t ∧ z = a.stop) ∨
    ((matchesPath WB02H.paths[9] w = true ∨ matchesPath WB02H.paths[10] w = true) ∧
      z = a.attack)

def laws (r : Reading) (t : Tongue) (x w : List String) (a : Actions X) (adv perm : Prop) :=
  Valid (positive r t x w a) (Requires a.addDrug (thirtyFive ⊆ x))
    (negative r t x w a) adv perm

/-- 三处宜、一处可、两处禁，全组分别检查行动同一性和语气。
    任一相撞即阻断。没有相撞则可同时给出全部正负判断。 -/
theorem joint_iff (r : Reading) (t : Tongue) (x w : List String) (a : Actions X)
    (adv perm : Prop) :
    Possible (laws r t x w a adv perm) ↔
      (adv → ((sixth ⊆ x → ¬negative r t x w a a.gentle) ∧
        (thirtySix ⊆ x → endorsed r t → ¬negative r t x w a a.purge) ∧
        (matchesPath WB02E.paths[3] w = true → ¬negative r t x w a a.smaller))) ∧
      (perm → thirtyFive ⊆ x → ¬negative r t x w a a.addDrug) := by
  unfold laws
  rw [valid_iff]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨fun h => ⟨fun k => p h _ (.inl ⟨k,rfl⟩),
      fun k l => p h _ (.inr (.inl ⟨k,l,rfl⟩)),fun k => p h _ (.inr (.inr ⟨k,rfl⟩))⟩,
      fun h k => q h _ ⟨k,rfl⟩⟩
  · rintro ⟨p,q⟩
    refine ⟨?_,?_⟩
    · rintro h _ (⟨k,rfl⟩ | ⟨k,l,rfl⟩ | ⟨k,rfl⟩)
      · exact (p h).1 k
      · exact (p h).2.1 k l
      · exact (p h).2.2 k
    · rintro h _ ⟨k,rfl⟩
      exact q h k

def distinguished : Actions Nat := ⟨0,1,2,3,2,4⟩

theorem recovered (t : Tongue) (x w : List String) :
    Possible (laws linked t x w distinguished True True) := by
  rw [joint_iff]
  have h : ¬ (endorsed linked t ∧ barred linked t) := by
    rw [conflict]
    simp [clash,linked]
  simp [negative,distinguished]
  grind

theorem implementation_open (t : Tongue) (x w : List String) (z : Nat) :
    Underdetermined (laws linked t x w distinguished True True) (fun m => m.done z) :=
  actual_open _ _ _ _ _ z (recovered t x w)

/-- 反例只需本条。正面转黑，另明给本诊非乾黄起刺。 -/
theorem counterexample :
    ¬ Possible (laws strong ⟨[true],false,true⟩ thirtySix [] distinguished True True) := by
  intro h
  have k := ((joint_iff _ _ _ _ _ _ _).mp h).1 trivial |>.2.1
  exact k (fun _ => id) (.inr ⟨rfl,.inl trivial⟩)
    (.inl ⟨fun _ => id,by simp [barred,strong],rfl⟩)

end Course

namespace Transfer

theorem no_mixed_edition (r : Reading) (w : List String)
    (coherent : r.yang → r.variant = false) :
    Underdetermined (rules r (trial w)) State.formula := by
  apply open_when_missing
  rw [← necessary, only_route]
  grind

theorem withdraw_given :
    Underdetermined (rules adopted ⟨["身重"],WB02I.paths[2].needs,False⟩) State.formula ∧
    Underdetermined (rules adopted ⟨["恶风"],WB02I.paths[2].needs,False⟩) State.formula := by
  constructor
  · exact open_when_missing _ _ fun h => (by decide : "恶风" ∉ ["身重"]) h.2.2.2.2
  · exact open_when_missing _ _ fun h => (by decide : "身重" ∉ ["恶风"]) h.2.2.1

end Transfer

namespace Citation
open Routes

/-- 单独试验“疼重”在本例蕴含“疼痛”及是否将《金匮》解释交给吴氏前件。
    “身热疼重”四字整体按原表保留。 -/
def fill (pain cause : Bool) (j : List String) :=
  j ++ supply (pain && j.contains "身热疼重") ["身热疼痛"] ++
    supply (cause && JGCore.check JG02B.branches[31] j) ["夏月伤冷水"]

theorem actual_rows :
    JG02B.branches[31].needs = ["太阳中暍","身热疼重","脉微弱"] ∧
    JG02B.branches[31].conclusion = "夏月伤冷水，水行皮中，一物瓜蒂汤主之" ∧
    WB01F.paths[10].needs = ["太阳中暍","身热疼痛","脉微弱","夏月伤冷水"] ∧
    WB01F.paths[10].options = ["一物瓜蒂汤"] := by decide

theorem forward :
    ∀ pain cause : Bool,
      matchesPath WB01F.paths[10] (fill pain cause JG02B.branches[31].needs) =
      (pain && cause) := by decide

theorem no_reverse :
    matchesPath WB01F.paths[10] WB01F.paths[10].needs ∧
    !JGCore.check JG02B.branches[31] WB01F.paths[10].needs ∧
    JGCore.check JG02B.branches[31] ("身热疼重" :: WB01F.paths[10].needs) ∧
    answers WB01F.paths[11] ["一物瓜蒂汤"] = [] ∧
    answers WB01F.paths[12] ["一物瓜蒂汤"] = [] ∧
    answers WB01F.paths[11] ["一物瓜蒂汤","不吐"] = ["再服"] ∧
    answers WB01F.paths[12] ["一物瓜蒂汤","吐"] = ["停后服"] := by decide

end Citation

namespace Summer

/-! 尤氏中暑可兼湿或明说无湿。吴氏条文中的暑必兼湿。
    广称和兼湿均限同一比较域，未将暑温整条辨证简化成兼湿。 -/
variable {X : Type}

/-- 在任意广称范围内，能认同为狭义暑的部分至多是广称和兼湿之交。
    若只给两个必要条件，该交本身可取。 -/
theorem greatest (y wet narrow : Region X) :
    (Included narrow y ∧ Included narrow wet) ↔ Included narrow (Intersect y wet) :=
  included_intersection.symm

/-- 广称与兼湿取交后可实现整段区间。域外的兼湿判断只补已有肯定。 -/
private theorem wet_projection (y : Region X) (e : Evidence X) (ok : Disjoint e.negative e.positive) :
    ExactProjection (fun w => Included (Intersect y e.positive) w ∧
      Included w (fun i => y i ∧ ¬e.negative i)) e.Fits (Intersect y) := by
  apply Core.projection
  · exact fun _ h => ⟨fun i k => ⟨k.1,h.1 i k.2⟩,fun i k =>
      ⟨k.1,fun n => h.2 i n k.2⟩⟩
  · rintro w ⟨lo,hi⟩
    refine ⟨fun i => e.positive i ∨ w i,⟨fun _ => .inl,?_⟩,?_⟩
    · exact fun i n p => p.elim (ok i n) (fun v => (hi i v).2 n)
    · exact funext fun i => propext ⟨fun ⟨a,b⟩ => b.elim (fun p => lo i ⟨a,p⟩) id,
        fun v => ⟨(hi i v).1,.inr v⟩⟩

/-- 进一步试取上界。给定若干病例的整组窄义判断，恰在两界之间时可还原兼湿赋值。
    广称域外仍须符合原有肯否证据。 -/
theorem projection (y narrow : Region X) (e : Evidence X) (ok : Disjoint e.negative e.positive) :
    (∃ wet, e.Fits wet ∧ ∀ i, narrow i ↔ y i ∧ wet i) ↔
    Included (Intersect y e.positive) narrow ∧
    Included narrow (fun i => y i ∧ ¬e.negative i) := by
  simpa only [funext_iff,eq_iff_iff,Intersect,iff_comm] using (wet_projection y e ok narrow).symm

/-- 同一赋值要同时解释任意多笔。可能同指和在所有补全中都能同指的最大域。 -/
theorem scopes (y r : Region X) (e : Evidence X) (ok : Disjoint e.negative e.positive) :
    ((∃ wet, e.Fits wet ∧ Included r (Intersect y wet)) ↔
      Included r (fun i => y i ∧ ¬e.negative i)) ∧
    ((∀ wet, e.Fits wet → Included r (Intersect y wet)) ↔ Included r (Intersect y e.positive)) := by
  have range := wet_projection y e ok
  have lo : Included (Intersect y e.positive) (fun i => y i ∧ ¬e.negative i) :=
    fun i v => ⟨v.1,fun n => ok i n v.2⟩
  refine ⟨(projection_reachable range (Included r)).symm.trans ?_,
    (Core.forall_iff range (Included r)).symm.trans ?_⟩
  · exact ⟨fun ⟨_,k,h⟩ => included_trans h k.2,fun h => ⟨_,⟨lo,fun _ => id⟩,h⟩⟩
  · exact ⟨fun h => h _ ⟨fun _ => id,lo⟩,fun h _ k => included_trans h k.1⟩

/-- 一条明否足够排除所有要求广称全送入吴氏暑义且保留兼湿义的候选。
    不依赖是否把每个兼湿的广称都送入。 -/
theorem impossible (y narrow wet : Region X) (i : X)
    (a : y i) (n : ¬wet i) (f : Included y narrow) (g : Included narrow wet) : False :=
  n (g i (f i a))

/-- 依第二十五、二十六、二十七条顺序。只采尤氏对三条的有无湿判断。 -/
def you : Evidence (Fin 3) := ⟨fun i => i = 0 ∨ i = 2, fun i => i = 1⟩

theorem three :
    Disjoint you.negative you.positive ∧
    Strict you.positive (fun _ => True) ∧
    (∀ i, ¬you.negative i ↔ you.positive i) ∧
    (∀ wet, you.Fits wet → ∀ i, wet i ↔ you.positive i) := by
  have h : ∀ i, ¬you.negative i ↔ you.positive i := by unfold you; decide
  refine ⟨fun i n p => (h i).mpr p n,⟨fun _ _ => trivial,1,trivial,?_⟩,h,?_⟩
  · exact fun p => (h 1).mpr p rfl
  · exact fun _ fit i => ⟨fun p => (h i).mp (fun n => fit.2 i n p),fit.1 i⟩

/-- 固定明否后，保留尤氏中暑、全称转用、吴氏必兼湿三项的任一真子集都可补全。
    明否也可另作独立开关。 -/
theorem minimum (yes no transfer must : Prop) :
    (∃ y w d : Prop, (yes → y) ∧ (no → ¬d) ∧
      (transfer → y → w) ∧ (must → w → d)) ↔ ¬(yes ∧ no ∧ transfer ∧ must) := by
  constructor
  · rintro ⟨_,_,_,a,b,c,f⟩ ⟨p,q,u,v⟩
    exact b q (f v (c u (a p)))
  · intro ok
    exact ⟨yes,transfer ∧ yes,must ∧ transfer ∧ yes,id,
      fun n v => ok ⟨v.2.2,n,v.2.1,v.1⟩,fun x y => ⟨x,y⟩,fun x y => ⟨x,y⟩⟩

/-- 同有中暑与兼湿两个取值不能分清姜附、瓜蒂等处置。这里只问两条的先决证据。
    湿字取值和中暑取值均相同，太阳中暍的身热疼重、脉微弱不能自动取得。 -/
theorem not_a_prescription :
    JGCore.check JG02B.branches[31] ["太阳中暍","身热疼重","脉微弱"] ∧
    !JGCore.check JG02B.branches[31] ["太阳中暍","发热恶寒","身重而疼痛","脉弦细芤迟"] ∧
    !matchesPath WB01F.paths[14] ["太阳中暍","身热疼重","脉微弱"] := by decide

end Summer

namespace Mixture

/-- 独立加入尤释《金匮》第二十五条的中暑和吴氏第二十三条的兼寒湿。
    两项同指是本轮的条件，仍不推定暑月或发病经过。 -/
def combined : Evidence := ⟨False,False,False,False,True,False,False,False,False⟩

def enriched (r : Reading) :=
  group r ∧ ∃ m, model r combined m ∧ m.summerIllness

theorem five_iff (r : Reading) :
    enriched r ↔ group r ∧ ¬r.noSummer ∧ ¬(r.toWu ∧ r.separate) := by
  constructor
  · rintro ⟨a,m,h,s⟩
    simp [model,combined] at h
    exact ⟨a,by grind⟩
  · rintro ⟨a,d,k⟩
    refine ⟨a,⟨False,True,True,False,r.toWu⟩,?_,trivial⟩
    simp [model,combined,d]
    grind

/-- C 不再有额外代价。四个极大组都开 C，由 E 和 G 各一位选出。 -/
theorem five_covered (r : Reading) :
    enriched r ↔ ∃ l t, sub r (row l true t) := by
  rw [five_iff]
  simpa using envelope r True

theorem five_maximal (l t : Bool) :
    enriched (row l true t) ∧
    ∀ r, enriched r → sub (row l true t) r → sub r (row l true t) := by
  refine ⟨(five_covered _).mpr ⟨l,t,?_⟩,fun r h => (maximal l true t).2 r h.1⟩
  simp [sub]

end Mixture

end MedicalHarness.Unified.Dampness
