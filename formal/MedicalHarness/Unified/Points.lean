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
def fit (a b : Nat) (D T : Entry → Prop) (time : Entry → Nat) :=
  ∀ p ∈ wen, (∀ t, p.breaths = some t → time p = t) ∧
    (D p → p.depth*b = 6*a) ∧ (T p → time p = 10)

theorem strongest (a b : Nat) (hb : 0 < b) (D T : Entry → Prop) (j : Nat) :
    (∃ x time, located x a b j ∧ fit a b D T time) ↔
    a = b ∧ j = 15 ∧ ∀ p ∈ wen, (D p → p.depth = 6) ∧
      (T p → p.breaths = none ∨ p.breaths = some 10) := by
  constructor
  · rintro ⟨x,time,h,k⟩
    obtain ⟨rfl,rfl,_⟩ := (locate_iff x a b j hb).mp h
    refine ⟨rfl,rfl,fun p hp => ?_⟩
    obtain ⟨record,d,t⟩ := k p hp
    refine ⟨fun u => Nat.eq_of_mul_eq_mul_right hb (d u), fun u => ?_⟩
    cases e : p.breaths with
    | none => exact .inl rfl
    | some n => exact .inr (congrArg some ((record n e).symm.trans (t u)))
  · rintro ⟨rfl,rfl,h⟩
    refine ⟨layout a,fun p => p.breaths.getD 10,(locate_iff _ _ _ _ hb).mpr ⟨rfl,rfl,rfl⟩,?_⟩
    intro p hp
    refine ⟨fun n hn => by simp [hn],fun u => by rw [(h p hp).1 u],fun u => ?_⟩
    rcases (h p hp).2 u with e|e <;> simp [e]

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
  constructor
  · rintro ⟨a,b,ha,_,h⟩ i j u v
    apply Nat.eq_of_mul_eq_mul_right ha
    calc
      x i * y j * a = x i * a * y j := Nat.mul_right_comm _ _ _
      _ = y i * b * y j := by rw [h i u]
      _ = y i * (y j * b) := by rw [Nat.mul_assoc, Nat.mul_comm b]
      _ = y i * x j * a := by rw [← h j v, Nat.mul_assoc]
  · intro h
    by_cases hex : ∃ i, keep i
    · obtain ⟨i,hi⟩ := hex
      exact ⟨y i,x i,(pos i hi).2,(pos i hi).1,fun j hj => h j i hj hi⟩
    · exact ⟨1,1,by decide,by decide,fun i hi => (hex ⟨i,hi⟩).elim⟩

def ratios (base hand foot : Prop) :=
  ∃ a b : Nat, 0 < a ∧ 0 < b ∧
    (base → a = b) ∧ (hand → 2*a = 3*b) ∧ (foot → 3*a = 2*b)

theorem ratio_ranges (base hand foot : Prop) :
    ratios base hand foot ↔
    ¬(base ∧ hand) ∧ ¬(base ∧ foot) ∧ ¬(hand ∧ foot) := by
  constructor
  · rintro ⟨a,b,ha,hb,c,d,e⟩
    exact ⟨fun ⟨u,v⟩ => by have := c u; have := d v; omega,
      fun ⟨u,v⟩ => by have := c u; have := e v; omega,
      fun ⟨u,v⟩ => by have := d u; have := e v; omega⟩
  · rintro ⟨bh,bf,hf⟩
    by_cases h : hand
    · exact ⟨3,2,by decide,by decide,fun u => (bh ⟨u,h⟩).elim,fun _ => rfl,
        fun u => (hf ⟨h,u⟩).elim⟩
    by_cases f : foot
    · exact ⟨2,3,by decide,by decide,fun u => (bf ⟨u,f⟩).elim,fun u => (h u).elim,fun _ => rfl⟩
    exact ⟨1,1,by decide,by decide,fun _ => rfl,fun u => (h u).elim,fun u => (f u).elim⟩

theorem segments (k : Span → Prop) :
    (∃ a b : Nat, 0 < a ∧ 0 < b ∧
      ∀ p ∈ spans, k p → p.2.1*a = p.2.2*b) ↔
    ratios (∃ p ∈ spans.take 6, k p) (k ("曲池至手三里",2,3)) (k ("陷谷至冲阳",3,2)) := by
  unfold ratios
  constructor
  · rintro ⟨a,b,u,v,h⟩
    refine ⟨a,b,u,v,?_,h _ (by decide),h _ (by decide)⟩
    rintro ⟨p,hp,sel⟩
    have key := h p (List.mem_of_mem_take hp) sel
    have eq : p.2.1 = p.2.2 ∧ 0 < p.2.1 :=
      (by decide : ∀ q ∈ spans.take 6, q.2.1 = q.2.2 ∧ 0 < q.2.1) p hp
    rw [← eq.1] at key
    exact Nat.eq_of_mul_eq_mul_left eq.2 key
  · rintro ⟨a,b,u,v,c,d,e⟩
    refine ⟨a,b,u,v,?_⟩
    intro p hp sel
    have cases' : p ∈ spans.take 6 ∨ p = ("曲池至手三里",2,3) ∨ p = ("陷谷至冲阳",3,2) :=
      (by decide : ∀ q ∈ spans, q ∈ spans.take 6 ∨ q = ("曲池至手三里",2,3) ∨
        q = ("陷谷至冲阳",3,2)) p hp
    rcases cases' with early | rfl | rfl
    · have eq := (by decide : ∀ q ∈ spans.take 6, q.2.1 = q.2.2) p early
      rw [eq,c ⟨p,early,sel⟩]
    · exact d sel
    · exact e sel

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
  constructor
  · rintro ⟨a,b,hand,foot,ha,hb,h,i,j,k⟩ ⟨r,s,t,q⟩
    exact reversed_order (· * a) (· * b) (by dsimp; omega) (by dsimp; omega)
      ((h r).symm.trans (i s)) ((j t).symm.trans (k q))
  · intro h
    by_cases r : u
    · by_cases s : v
      · by_cases t : w
        · exact ⟨3,2,6,9,by decide,by decide,fun _ => rfl,fun _ => rfl,fun _ => rfl,
            fun q => (h ⟨r,s,t,q⟩).elim⟩
        · exact ⟨3,2,6,4,by decide,by decide,fun _ => rfl,fun _ => rfl,fun j => (t j).elim,fun _ => rfl⟩
      · exact ⟨2,3,4,6,by decide,by decide,fun _ => rfl,fun i => (s i).elim,fun _ => rfl,fun _ => rfl⟩
    · exact ⟨2,3,9,6,by decide,by decide,fun i => (r i).elim,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩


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
  constructor
  · rintro ⟨p,q,h,k,e⟩ ⟨u,v,w⟩
    exact h u ((e w) ▸ k v)
  · intro h
    refine ⟨dose,dose ∧ link,fun u ⟨v,w⟩ => h ⟨u,v,w⟩,id,?_⟩
    exact fun w => propext ⟨fun v => ⟨v,w⟩,And.left⟩

/-- 三种阴市灸法读法，零为禁灸代号。一个最终判定只能容纳一种。 -/
theorem yinshi (ban three seven : Prop) :
    (∃ n : Nat, (ban → n = 0) ∧ (three → n = 3) ∧ (seven → n = 7)) ↔
    ¬(ban ∧ three) ∧ ¬(ban ∧ seven) ∧ ¬(three ∧ seven) := by
  constructor
  · rintro ⟨n,b,t,s⟩
    exact ⟨fun ⟨i,j⟩ => by have := b i; have := t j; omega,
      fun ⟨i,j⟩ => by have := b i; have := s j; omega,
      fun ⟨i,j⟩ => by have := t i; have := s j; omega⟩
  · rintro ⟨x,y,z⟩
    by_cases b : ban
    · exact ⟨0,fun _ => rfl,fun u => (x ⟨b,u⟩).elim,fun v => (y ⟨b,v⟩).elim⟩
    by_cases t : three
    · exact ⟨3,fun u => (b u).elim,fun _ => rfl,fun v => (z ⟨t,v⟩).elim⟩
    · exact ⟨7,fun u => (b u).elim,fun v => (t v).elim,fun _ => rfl⟩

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
