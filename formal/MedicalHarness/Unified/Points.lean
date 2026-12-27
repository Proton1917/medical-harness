import MedicalHarness.Unified.VolumeGeometry
import MedicalHarness.Studies.LS01
import MedicalHarness.Studies.LS11
import MedicalHarness.Studies.LSMorePartB
import MedicalHarness.Studies.NJ62

/-! 足阳明及股。穴名、部位、方向、分、呼和壮分别比较，数表不表示实际操作。 -/
namespace MedicalHarness.Unified.Points
open MedicalHarness.Studies

/-- 刺深用分，留呼未记为 none，本篇灸法只见三壮和禁灸两种明记。 -/
structure Entry where
  name : String
  depth : Nat
  breaths : Option Nat
  moxa : Option Nat
  deriving DecidableEq

def wen : List Entry := [
  ⟨"厲兌",1,some 1,some 3⟩,⟨"內庭",3,some 20,some 3⟩,
  ⟨"陷谷",5,some 7,some 3⟩,⟨"衝陽",3,some 10,some 3⟩,
  ⟨"解谿",5,some 5,some 3⟩,⟨"豐隆",3,none,some 3⟩,
  ⟨"巨虛下廉",3,none,some 3⟩,⟨"條口",8,none,some 3⟩,
  ⟨"巨虛上廉",8,none,some 3⟩,⟨"三里",15,some 7,some 3⟩,
  ⟨"犢鼻",6,none,some 3⟩,⟨"梁丘",3,none,some 3⟩,
  ⟨"陰市",3,some 7,none⟩,⟨"伏兔",5,none,none⟩,⟨"髀關",6,none,some 3⟩]

def cm : List Entry := [
  ⟨"厲兌",1,some 1,some 3⟩,⟨"內庭",3,some 20,some 3⟩,
  ⟨"陷谷",5,some 7,some 3⟩,⟨"沖陽",3,some 10,some 3⟩,
  ⟨"解溪",5,some 5,some 3⟩,⟨"豐隆",3,none,some 3⟩,
  ⟨"三里",15,some 7,some 3⟩,⟨"巨虛上廉",8,none,some 3⟩,
  ⟨"巨虛下廉",3,none,some 3⟩,⟨"條口",8,none,some 3⟩,
  ⟨"犢鼻",6,none,some 3⟩,⟨"梁丘",3,none,some 3⟩,
  ⟨"陰市",3,some 7,none⟩,⟨"伏兔",5,none,none⟩,⟨"髀關",6,none,some 3⟩]

def fromCM (p : Entry) : Entry :=
  {p with name := match p.name with
    | "沖陽" => "衝陽"
    | "解溪" => "解谿"
    | s => s}

def sides (names : List String) := names.flatMap fun n => [(n,true),(n,false)]

set_option maxHeartbeats 1000000 in
theorem editions :
    (cm.map fromCM).length = 15 ∧ wen.length = 15 ∧
    (wen.map Entry.name).Nodup ∧ (cm.map Entry.name).Nodup ∧
    (∀ p ∈ cm, fromCM p ∈ wen) ∧ (∀ p ∈ wen, p ∈ cm.map fromCM) ∧
    (sides (wen.map Entry.name)).Nodup ∧ (sides (wen.map Entry.name)).length = 30 ∧
    (sides ["巨虛上廉","巨虛下廉"]).length = 4 ∧
    (sides ["氣街","三里","巨虛上廉","巨虛下廉"]).length = 8 := by decide

def trio := [("胃","三里"),("大肠","巨虚上廉"),("小肠","巨虚下廉")]

/-- 原与合是不同问题；只在本输胃的末项对读下陵与三里。 -/
theorem roles :
    ("胃",((wen.take 5).map Entry.name ++ ["下陵"])) ∈ LS01.channels ∧
    NJCore.applyTable NJ62.sources ["胃"] = ["冲阳"] ∧
    (∀ p ∈ trio, LSMore.answers LSMore.fuAndPulse [p.1] = [("合",p.2)]) ∧
    ("足陽明",6,10) ∈ LS11.feet := by decide

/-- 膝下为正，以分为整数格。膝以上另作反向距离。足背从内庭起，
前提是“上”与“後”取同一走向，陷骨在此处对读陷谷。 -/
structure Axis where
  san : Nat
  upper : Nat
  lower : Nat
  strip : Nat
  hollow : Nat
  source : Nat
  stream : Nat

def located (x : Axis) (a b j : Nat) :=
  x.san = 30*a ∧ x.upper = x.san + 30*a ∧ x.lower = x.upper + 30*a ∧
  x.san = 30*b ∧ x.upper = x.san + 30*b ∧ x.lower = x.upper + 30*b ∧
  x.lower = x.strip + 10*b ∧ x.hollow = 20*b ∧
  x.source = x.hollow + 30*b ∧ x.stream = x.source + 15*a ∧
  x.stream = x.source + j*b

def layout (b : Nat) : Axis := ⟨30*b,60*b,90*b,80*b,20*b,50*b,65*b⟩

theorem locate_iff (x : Axis) (a b j : Nat) (hb : 0 < b) :
    located x a b j ↔ a = b ∧ j = 15 ∧ x = layout b := by
  constructor
  · intro h
    unfold located at h
    have same : a = b := by omega
    have gap : j*b = 15*b := by omega
    have hj := Nat.eq_of_mul_eq_mul_right hb gap
    refine ⟨same,hj,?_⟩
    cases x
    simp only [layout,Axis.mk.injEq] at *
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    simp [located,layout]
    omega

/-- 只凭各经统一尺度，能与六分十呼同时对齐的每个明载数值。 -/
def depthMatches := (wen.filter fun p => p.depth == 6).map Entry.name
def breathMatches := (wen.filter fun p => p.breaths == some 10).map Entry.name
def missing := (wen.filter fun p => p.breaths.isNone).map Entry.name

theorem exact_ranges :
    depthMatches = ["犢鼻","髀關"] ∧ breathMatches = ["衝陽"] ∧
    missing.length = 8 ∧ (∀ p ∈ wen, p.depth = 6 → p.breaths = none) ∧
    (∀ p ∈ wen, p.breaths = some 10 → p.depth = 3) := by decide

/-- 已载的留呼必须保留。未记处可补值，要求对齐时须补为十呼。 -/
private def fitAt (a b : Nat) (D T : Entry → Prop) (p : Entry) (n : Nat) :=
  p ∈ wen → (∀ t, p.breaths = some t → n = t) ∧
    (D p → p.depth*b = 6*a) ∧ (T p → n = 10)

def fit (a b : Nat) (D T : Entry → Prop) (time : Entry → Nat) :=
  ∀ p, fitAt a b D T p (time p)

theorem strongest (a b : Nat) (hb : 0 < b) (D T : Entry → Prop) (j : Nat) :
    (∃ x time, located x a b j ∧ fit a b D T time) ↔
    a = b ∧ j = 15 ∧ ∀ p ∈ wen, (D p → p.depth = 6) ∧
      (T p → p.breaths = none ∨ p.breaths = some 10) := by
  -- 坐标先确定共用尺度。固定后，各穴只剩本穴的呼数待补。
  have one (p : Entry) : (∃ n, fitAt a b D T p n) ↔ p ∈ wen →
      (D p → p.depth*b = 6*a) ∧ (T p → p.breaths = none ∨ p.breaths = some 10) := by
    by_cases hp : p ∈ wen
    · cases e : p.breaths <;> simp [fitAt,hp,e]
      exact fun _ => ⟨10,fun _ => rfl⟩
    · simp [fitAt,hp]
  simp only [exists_and_left,exists_and_right,fit,Core.fixed (fitAt a b D T),one,
    locate_iff _ _ _ _ hb]
  simp [and_assoc]
  rintro rfl _
  simp [Nat.mul_right_cancel_iff hb]

/-- 不依赖线性尺度。任意保留不同读数的映射都不能将两种不同量变成同一经值。 -/
theorem obstruction {A : Type} {f : Nat → A}
    (faithful : ∀ m n, f m = f n → m = n) (z : A) {x y : Nat} (ne : x ≠ y) :
    ¬(f x = z ∧ f y = z) :=
  fun h => ne (faithful x y (h.1.trans h.2.symm))

theorem method_gap :
    (∃ p q, p ∈ wen ∧ q ∈ wen ∧ p.depth = q.depth ∧
      p.breaths = some 20 ∧ q.breaths = some 10) ∧
    (∃ p q, p ∈ wen ∧ q ∈ wen ∧ p.breaths = some 7 ∧ q.breaths = some 7 ∧
      p.depth = 5 ∧ q.depth = 15) := by
  exact ⟨⟨wen[1],wen[3],by decide⟩,⟨wen[2],wen[9],by decide⟩⟩


/-- 与《神应经》逐段比对。单位为寸，距离是同一对起讫点间的正数。
前一栏取《甲乙经》，后一栏取《神应经》。 -/
abbrev Span := String × Nat × Nat
def spans : List Span := [
  ("膝至阴市",3,3),("阴市至伏兔",3,3),("膝至足三里",3,3),
  ("足三里至上廉",3,3),("上廉至下廉",3,3),("内庭至陷谷",2,2),
  ("曲池至手三里",2,3),("陷谷至冲阳",3,2)]

/-- 对任意长度的记录族，正整数比例可公度当且仅当每对启用记录交叉乘积相等。
只有正量进入此定理，空选时两边都取一。 -/
theorem scale_iff {I : Type} (x y : I → Nat) (keep : I → Prop)
    (pos : ∀ i, keep i → 0 < x i ∧ 0 < y i) :
    (∃ a b : Nat, 0 < a ∧ 0 < b ∧ ∀ i, keep i → x i * a = y i * b) ↔
    ∀ i j, keep i → keep j → x i * y j = y i * x j := by
  -- 所选各行共用一组系数。非空时，任一行的正读数同时保证分子为正。
  have same := VolumeGeometry.fit_iff (fun i : Subtype keep => x i.val)
    (fun i => y i.val) (fun _ => ()) (fun i => (pos _ i.property).1)
  constructor
  · rintro ⟨a,b,_,hb,h⟩ i j hi hj
    have all := same.mp ⟨fun _ => a,fun _ => b,fun k => ⟨hb,(h _ k.property).symm⟩⟩
    exact (Nat.mul_comm _ _).trans (all ⟨j,hj⟩ ⟨i,hi⟩ rfl)
  · intro h
    by_cases hex : ∃ i, keep i
    · obtain ⟨i,hi⟩ := hex
      obtain ⟨a,b,fit⟩ := same.mpr (fun j k _ =>
        (h j k j.property k.property).symm.trans (Nat.mul_comm _ _))
      obtain ⟨hb,e⟩ := fit ⟨i,hi⟩
      have ha : 0 < x i * a () := e ▸ Nat.mul_pos (pos i hi).2 hb
      exact ⟨a (),b (),Nat.pos_of_mul_pos_left ha,hb,fun j hj => (fit ⟨j,hj⟩).2.symm⟩
    · exact ⟨1,1,by decide,by decide,fun i hi => (hex ⟨i,hi⟩).elim⟩

def ratios (base hand foot : Prop) :=
  ∃ a b : Nat, 0 < a ∧ 0 < b ∧
    (base → a = b) ∧ (hand → 2*a = 3*b) ∧ (foot → 3*a = 2*b)

private def triple {A : Type} (x y z : A) : Fin 3 → A :=
  Fin.cases x (Fin.cases y (fun _ => z))

theorem ratio_ranges (base hand foot : Prop) :
    ratios base hand foot ↔
    ¬(base ∧ hand) ∧ ¬(base ∧ foot) ∧ ¬(hand ∧ foot) := by
  have key := scale_iff (triple 1 2 3) (triple 1 3 2) (triple base hand foot)
    (fun i _ => (by decide : ∀ j, 0 < triple 1 2 3 j ∧ 0 < triple 1 3 2 j) i)
  simp [triple,Fin.forall_fin_succ] at key
  simp only [ratios,exists_and_left]
  rw [key]
  grind

theorem segments (k : Span → Prop) :
    (∃ a b : Nat, 0 < a ∧ 0 < b ∧
      ∀ p ∈ spans, k p → p.2.1*a = p.2.2*b) ↔
    ratios (∃ p ∈ spans.take 6, k p) (k ("曲池至手三里",2,3)) (k ("陷谷至冲阳",3,2)) := by
  unfold ratios
  refine exists_congr fun a => exists_congr fun b => ?_
  -- 固定两书单位后，前六段每一段都只要求单位相等。
  simp [spans]
  grind

/-- 即使不要求线性，保序的两把尺也不能对齐互相颠倒的两段。 -/
theorem reversed_order (f g : Nat → Nat) (hf : f 2 < f 3) (hg : g 2 < g 3)
    (hand : f 2 = g 3) (foot : f 3 = g 2) : False := by omega

/-- 四项独立原数，同段坐标已对齐。每撤一项均有正尺度和完整坐标。 -/
def distances (u v w z : Prop) :=
  ∃ a b hand foot : Nat, 0 < a ∧ 0 < b ∧
    (u → hand = 2*a) ∧ (v → hand = 3*b) ∧
    (w → foot = 3*a) ∧ (z → foot = 2*b)

theorem four_readings (u v w z : Prop) :
    distances u v w z ↔ ¬(u ∧ v ∧ w ∧ z) := by
  have pair (p q : Prop) (x y : Nat) : (p ∧ q → x=y) ↔ ∃ n, (p → n=x) ∧ (q → n=y) := by
    simpa [and_imp] using (Measurement.alignment_core x y p q True).symm
  have equal : distances u v w z ↔ ratios False (u ∧ v) (w ∧ z) := by
    simp only [distances,ratios,false_implies,true_and,pair,← exists_and_left,
      ← exists_and_right,and_assoc]
    exact exists_congr fun _ => exists_congr fun _ => exists_comm
  rw [equal,ratio_ranges]
  simp [and_assoc]

/-- 《神应经》辰足阳明胃经十项。上、下廉限定为本段的足穴。 -/
def shen : List (String × Nat) := [
  ("伏兔",3),("陰市",3),("三里",8),("巨虛上廉",3),("巨虛下廉",3),
  ("解谿",5),("衝陽",5),("陷谷",3),("內庭",3),("厲兌",1)]

def depthPairs : List Span := shen.filterMap fun r =>
  ((wen.find? (fun p => p.name == r.1)).map fun p => (p.name,p.depth,r.2))

theorem all_depths :
    depthPairs = [("伏兔",5,3),("陰市",3,3),("三里",15,8),("巨虛上廉",8,3),
      ("巨虛下廉",3,3),("解谿",5,5),("衝陽",3,5),("陷谷",5,3),("內庭",3,3),("厲兌",1,1)] ∧
    (depthPairs.filter fun p => p.2.1 == p.2.2).map Prod.fst =
      ["陰市","巨虛下廉","解谿","內庭","厲兌"] := by decide

/-- 条件用量不推出许可。若要求许可，另分是否与禁令同一适用场合。
伏兔刺、阴市灸各有独立开关。 -/
def scope (ban dose link : Prop) :=
  ∃ localOK sharedOK : Prop, (ban → ¬sharedOK) ∧ (dose → localOK) ∧ (link → localOK = sharedOK)

theorem scope_iff (ban dose link : Prop) :
    scope ban dose link ↔ ¬(ban ∧ dose ∧ link) := by
  have h := Measurement.alignment_core True False dose ban link
  simp [scope,and_left_comm] at h ⊢
  exact h.trans (by grind)

/-- 三种阴市灸法读法，零为禁灸代号。一个最终判定只能容纳一种。 -/
theorem yinshi (ban three seven : Prop) :
    (∃ n : Nat, (ban → n = 0) ∧ (three → n = 3) ∧ (seven → n = 7)) ↔
    ¬(ban ∧ three) ∧ ¬(ban ∧ seven) ∧ ¬(three ∧ seven) := by
  have key := Core.recover_iff (triple ban three seven) (fun _ => ()) (triple 0 3 7)
  simp [Core.Determines,triple,Fin.forall_fin_succ] at key
  have uniform : (∃ f : Unit → Nat, (ban → f () = 0) ∧ (three → f () = 3) ∧
      (seven → f () = 7)) ↔ ∃ n : Nat, (ban → n = 0) ∧ (three → n = 3) ∧ (seven → n = 7) :=
    ⟨fun ⟨f,h⟩ => ⟨f (),h⟩,fun ⟨n,h⟩ => ⟨fun _ => n,h⟩⟩
  rw [← uniform,key]
  grind

/-- 有意把两书横向定位与刺深换算设成同一比例。膝至三里已经锁定单位。
各个不同意的读数仍保留，只对选定位置主张同一。 -/
def joint (a b c : Nat) (D T : Entry → Prop) (K : Span → Prop)
    (ban dose link noMoxa three seven : Prop) :=
  ∃ x time, located x a b 15 ∧ fit a b D T time ∧
    30*b = 30*c ∧ (∀ p ∈ spans ++ depthPairs, K p → p.2.1*b = p.2.2*c) ∧
    scope ban dose link ∧
    (∃ n : Nat, (noMoxa → n = 0) ∧ (three → n = 3) ∧ (seven → n = 7))

theorem joint_iff (a b c : Nat) (hb : 0 < b) (D T : Entry → Prop) (K : Span → Prop)
    (ban dose link noMoxa three seven : Prop) :
    joint a b c D T K ban dose link noMoxa three seven ↔
    a = b ∧ b = c ∧ (∀ p ∈ wen, (D p → p.depth = 6) ∧
      (T p → p.breaths = none ∨ p.breaths = some 10)) ∧
    (∀ p ∈ spans ++ depthPairs, K p → p.2.1 = p.2.2) ∧
    ¬(ban ∧ dose ∧ link) ∧ ¬(noMoxa ∧ three) ∧ ¬(noMoxa ∧ seven) ∧ ¬(three ∧ seven) := by
  constructor
  · rintro ⟨x,time,l,h,e,f,g,m⟩
    obtain ⟨ab,_,dt⟩ := (strongest a b hb D T 15).mp ⟨x,time,l,h⟩
    have bc : b = c := by omega
    subst c
    exact ⟨ab,rfl,dt,fun p hp u => Nat.eq_of_mul_eq_mul_right hb (f p hp u),
      (scope_iff _ _ _).mp g,(yinshi _ _ _).mp m⟩
  · rintro ⟨ab,rfl,dt,k,sc,ms⟩
    obtain ⟨x,time,l,h⟩ := (strongest a b hb D T 15).mpr ⟨ab,rfl,dt⟩
    exact ⟨x,time,l,h,rfl,fun p hp u => by rw [k p hp u],
      (scope_iff _ _ _).mpr sc,(yinshi _ _ _).mpr ms⟩

theorem joint_example (b : Nat) (hb : 0 < b) :
    joint b b b (fun p => p.depth = 6)
      (fun p => p.breaths = none ∨ p.breaths = some 10)
      (fun p => p.2.1 = p.2.2) True False True True False False := by
  rw [joint_iff _ _ _ hb]
  simp

end MedicalHarness.Unified.Points
