import MedicalHarness.Unified.Core
import MedicalHarness.Studies.YearReading
import MedicalHarness.Studies.SW68
import MedicalHarness.Studies.LS15
import MedicalHarness.Studies.LS77
import MedicalHarness.Studies.SH03
import MedicalHarness.Studies.SW31
import MedicalHarness.Studies.WB00B

/-! 甲子岁起算。只管表定的位、步、刻，不把到期当作已至，也不把群体的时令判断移给个人。 -/
namespace MedicalHarness.Unified.Chronology
open MedicalHarness.Studies

/-- 甲子为零。上位每六岁、中位每十岁重复，下位由上位确定。
表中所取三列的有序组合先核无重，才能用行号表示三位。 -/
def triples := YearReading.full.map fun r => (r.sky, r.middle, r.earth)

set_option maxHeartbeats 1500000 in
theorem distinct_triples : triples.length = 30 ∧ triples.Nodup ∧
    (List.range 30).map (fun n => (YearReading.upper[n%6]?.getD "",
      YearReading.middles[n%10]?.getD "", YearReading.lower[n%6]?.getD "")) = triples := by
  decide

/-- 五运与六政的编号已经确定十干中的中运，岁首起刻另有一个独立选择。 -/
theorem year_fibres (x y : Nat) :
    ((x%5 = y%5 ∧ x%6 = y%6) ↔ x%30 = y%30) ∧
    ((x%10 = y%10 ∧ x%6 = y%6) ↔ x%30 = y%30) ∧
    ((x%30 = y%30 ∧ SW68.start x = SW68.start y) ↔ x%60 = y%60) := by
  unfold SW68.start
  omega

/-- 两列各自给定后，能同岁的充要条件是奇偶相合。 -/
def Fits (r c : Nat) := ∃ n : Nat, n < 60 ∧ n%30 = r ∧ n%4 = c

def recover (r c : Nat) := if r%4 = c then r else r+30

theorem possible_iff {r c : Nat} (hr : r < 30) (hc : c < 4) :
    Fits r c ↔ r%2 = c%2 := by
  constructor
  · rintro ⟨n, hn, h, k⟩
    omega
  · intro h
    refine ⟨recover r c, ?_⟩
    unfold recover
    split <;> omega

theorem recover_unique {n : Nat} (h : n < 60) : recover (n%30) (n%4) = n := by
  unfold recover
  split <;> omega

/-- 判可配的最小行分类。任意编码若把奇、偶合并，总有起刻使答案错。 -/
theorem same_support {r s : Nat} (hr : r < 30) (hs : s < 30) :
    (∀ c, c < 4 → (Fits r c ↔ Fits s c)) ↔ r%2 = s%2 := by
  constructor
  · intro h
    have hc : r%2 < 4 := by omega
    have hz := h (r%2) hc
    rw [possible_iff hr hc, possible_iff hs hc] at hz
    omega
  · intro h c hc
    rw [possible_iff hr hc, possible_iff hs hc, h]

/-- 已知三位且保证能配时，只需知道起刻在前半还是后半。 -/
theorem half_suffices {x y : Nat} (hx : x < 60) (hy : y < 60)
    (h : x%30 = y%30) : (SW68.start x ≤ 50 ↔ SW68.start y ≤ 50) ↔ x = y := by
  unfold SW68.start
  omega

theorem two_years (n : Nat) :
    (n+30)%30 = n%30 ∧ (n+30)%4%2 = n%4%2 ∧ SW68.start (n+30) ≠ SW68.start n := by
  unfold SW68.start
  omega

/-- 同时保留判相容和复原这两种查询，起刻一侧就不能合并任何两类。 -/
theorem clock_injective {A : Type} (encode : Nat → A) (test : Nat → A → Prop)
    (readYear : Nat → A → Nat)
    (ht : ∀ r c, r < 30 → c < 4 → (test r (encode c) ↔ Fits r c))
    (hd : ∀ n, n < 60 → readYear (n%30) (encode (n%4)) = n)
    {c d : Nat} (hc : c < 4) (hd' : d < 4) (eq : encode c = encode d) : c = d := by
  have compatibility := (Core.predicate (· < 4) encode (Fits c)).mp
    ⟨test c,fun i hi => ht c i (by omega) hi⟩
  obtain ⟨n,hn,hr,hs⟩ := (compatibility c d hc hd' eq).mp ⟨c,by omega,by omega,by omega⟩
  have unique := (Core.recover_iff (· < 60) (fun y : Nat => (y%30,encode (y%4))) id).mp
    ⟨Function.uncurry readYear,hd⟩
  have same : c = n := unique c n (by omega) hn
    (Prod.ext (by dsimp; omega) (by dsimp; rwa [hs,Nat.mod_eq_of_lt hc]))
  omega

/-- 由岁位而定的正位关系。位置零为少阴，不改既有六气名称。 -/
def seat : Fin 6 → SW66.Qi
  | 0 => .shaoyin
  | 1 => .taiyin
  | 2 => .shaoyang
  | 3 => .yangming
  | 4 => .taiyang
  | 5 => .jueyin

theorem positions : ∀ s : Fin 6,
    seat (s+1) = SW66.left (seat s) ∧ seat (s+3) = SW66.below (seat s) := by decide

/-- 《遗编·本病论》甲子例中，厥阴仍在上，阳明已在泉。
任何总要求实际上下沿用正位配对的解释均不容此例。 -/
theorem delayed_conflict :
    seat 0 = .shaoyin ∧ SW66.below (seat 0) = .yangming ∧
    SW66.below .jueyin ≠ .yangming ∧
    (∃ q, SW66.below q = .yangming) ∧ (∃ q, SW66.below .jueyin = q) :=
  ⟨rfl, rfl, by decide, ⟨.shaoyin, rfl⟩, ⟨.shaoyang, rfl⟩⟩

/-- 每步在各岁共用对司天的偏移，先不规定前后相邻。步从零起。 -/
abbrev Layout := Fin 6 → Fin 6
abbrev Anchored (p : Layout) := p 2 = 0 ∧ p 5 = 3 ∧
  ∀ i j, i ≠ j → p i ≠ p j

abbrev Fire (p : Layout) (s i : Fin 6) := s + p i = 0 ∨ s + p i = 2

/-- 仅六政分步中明有温病、病温或温厉六格。卯酉二之气另试。 -/
abbrev Named (p : Layout) := Fire p 4 0 ∧ Fire p 2 0 ∧ Fire p 1 1 ∧
  Fire p 3 5 ∧ Fire p 5 5 ∧ Fire p 0 4

def forward : Layout := fun i => i+4
def exchanged : Layout := fun i => if i = 1 then 1 else if i = 3 then 5 else forward i

theorem alternatives : Anchored forward ∧ Named forward ∧
    Anchored exchanged ∧ Named exchanged ∧ forward ≠ exchanged := by
  exact ⟨by decide, by decide, by decide, by decide, fun e =>
    (show forward 1 ≠ exchanged 1 by decide) (congrFun e 1)⟩

private theorem six_ext {p q : Layout} (a : p 0 = q 0) (b : p 1 = q 1)
    (c : p 2 = q 2) (d : p 3 = q 3) (e : p 4 = q 4) (f : p 5 = q 5) : p = q := by
  funext i
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> assumption

private theorem flags : (∀ x : Fin 6, (4+x=0 ∨ 4+x=2) → (2+x=0 ∨ 2+x=2) → x=4) ∧
    (∀ x : Fin 6, (1+x=0 ∨ 1+x=2) → x=1 ∨ x=5) ∧
    (∀ x : Fin 6, (0+x=0 ∨ 0+x=2) → x≠0 → x=2) := by decide

theorem two_layouts (p : Layout) :
    (Anchored p ∧ Named p) ↔ (p = forward ∨ p = exchanged) := by
  constructor
  · rintro ⟨⟨c,f,h⟩,a₁,a₂,b₁,_,_,e₁⟩
    have a := flags.1 _ a₁ a₂
    have b := flags.2.1 _ b₁
    have e := flags.2.2 _ e₁ (c ▸ h 4 2 (by decide))
    have d₀ := h 3 0 (by decide)
    have d₁ := h 3 1 (by decide)
    have d₂ := h 3 2 (by decide)
    have d₄ := h 3 4 (by decide)
    have d₅ := h 3 5 (by decide)
    rcases b with b|b
    · exact Or.inr (six_ext a b c (show p 3 = 5 by omega) e f)
    · exact Or.inl (six_ext a b c (show p 3 = 1 by omega) e f)
  · rintro (rfl|rfl)
    · exact ⟨alternatives.1, alternatives.2.1⟩
    · exact ⟨alternatives.2.2.1, alternatives.2.2.2.1⟩

/-- 只在前六格留下的两种排法上判别。 -/
private theorem selects (p : Layout) (h : Anchored p ∧ Named p)
    (test : Layout → Prop) (hit : test forward) (miss : ¬test exchanged) :
    test p ↔ p = forward := by
  rcases (two_layouts p).mp h with rfl|rfl
  · exact iff_of_true hit rfl
  · exact iff_of_false miss (Ne.symm alternatives.2.2.2.2)

/-- 分别加方向或卯酉二气，辨别两解。后者只作独立试设。 -/
theorem identifies (p : Layout) (h : Anchored p ∧ Named p) :
    (SW68.southRight (seat (p 1)) = seat (p 2) ↔ p = forward) ∧
    (Fire p 3 1 ↔ p = forward) :=
  ⟨selects p h (fun r => SW68.southRight (seat (r 1)) = seat (r 2)) (by decide) (by decide),
   selects p h (fun r => Fire r 3 1) (by decide) (by decide)⟩

/-- 火位不能反推出该格列有温病。也不能从年位取代步位。 -/
theorem fire_limits :
    Fire forward 0 2 ∧ SW71A.schedule "甲子" 2 = ["大火行"] ∧
    ¬ Fire forward 0 1 ∧ Fire forward 4 0 ∧
    seat 4 = .taiyang ∧ SW66.below (seat 4) = .taiyin := by decide

/-- 不扩大“温病”的选词。另取丑未四气“畏火”与巳亥终气“畏火”同位，
或取丑未二气“大火”与子午三气“大火”同位，分别查能否辨别两解。 -/
theorem match_words (p : Layout) (h : Anchored p ∧ Named p) :
    (1 + p 3 = 5 + p 5 ↔ p = forward) ∧ (1 + p 1 = 0 + p 2 ↔ p = forward) :=
  ⟨selects p h (fun r => 1 + r 3 = 5 + r 5) (by decide) (by decide),
   selects p h (fun r => 1 + r 1 = 0 + r 2) (by decide) (by decide)⟩

/-- 二十四气日法、每步六十日又八十七刻半、太一八宫连续居日。
用半刻为单位。四次重复是试算，不能据此断定实际历法无闰。 -/
def terms := 24*15*200
def turns := 6*(60*200+175)
def houses := (LS77.stays.map Prod.snd).sum * 200

theorem elapsed :
    4*terms = 1440*200 ∧ 4*turns = 1461*200 ∧ 4*houses = 1464*200 ∧
    (List.range 24).map (fun i => ((i+1)*(60*200+175)-1)%200+1) = SW68.ends := by decide

theorem drift {n : Nat} (h : 0 < n) :
    n*terms < n*turns ∧ n*turns < n*houses ∧
    n*terms + 1050*n = n*turns ∧ n*turns + 150*n = n*houses := by
  change n*72000 < n*73050 ∧ n*73050 < n*73200 ∧
    n*72000 + 1050*n = n*73050 ∧ n*73050 + 150*n = n*73200
  omega

/-- 跨书只对齐漏刻的长度。每两刻一周、每周二百七十息。
匀速试算时，每半刻对应一百三十五个半息。 -/
def ticks (steps : Nat) := steps * 12175

theorem clock_periods (n : Nat) :
    ((ticks n * 135)%2 = 0 ↔ n%2 = 0) ∧
    (ticks n%4 = 0 ↔ n%4 = 0) ∧
    (ticks n%200 = 0 ↔ n%8 = 0) := by
  have ht : ticks n%200 = (n%8)*175%200 := by
    unfold ticks
    rw [show n*12175 = 200 * (60*n + 7*(n/8)) + n%8*175 by omega]
    exact Nat.mul_add_mod 200 _ _
  have small : ∀ k : Fin 8, k.val*175%200 = 0 ↔ k.val = 0 := by decide
  refine ⟨?_, ?_, ht ▸ small ⟨n%8, by omega⟩⟩
  · rw [Nat.mul_mod, ticks, Nat.mul_mod n 12175, show 12175%2 = 1 by decide]
    omega
  · rw [ticks, Nat.mul_mod]
    omega

/-- 二十四步只是一段检验数据。任意年在同一步读周身余位，在两种起刻的同一岁对上读数相同。 -/
theorem phase_projection (y i offset : Nat) :
    (ticks (6*y+i) + offset)%4 = (2*(y%2)+3*i+offset)%4 ∧
    (ticks (6*(y+30)+i) + offset)%4 = (ticks (6*y+i)+offset)%4 := by
  unfold ticks
  omega

/-- 二刻整数倍上的记录，即使全都给出，仍未给半刻处的整息个数。
两种计数均不倒退。匀速线性读法下，第一步恰在半息处。 -/
def Samples (f : Nat → Nat) :=
  (∀ t u, t ≤ u → f t ≤ f u) ∧ ∀ n, f (4*n) = 270*n

theorem breathing_open :
    LS15.distance 270 = LS15.circuit ∧ LS15.pulses 13500 = 54000 ∧
    (∀ b : Nat, 2*b ≠ ticks 1 * 135) ∧
    ∃ f g, Samples f ∧ Samples g ∧ f (ticks 1) = 821812 ∧ g (ticks 1) = 821813 := by
  refine ⟨by decide, LS15.daily.2.1, ?_, fun t => (135*t)/2, fun t => (135*t+1)/2,
    ⟨?_,?_⟩, ⟨?_,?_⟩, rfl, rfl⟩
  · unfold ticks
    omega
  all_goals intros; dsimp only; omega

/-- 步从零起，取左闭右开。只用先后，不需各步等长。 -/
def InStep (edge : Nat → Nat) (i d : Nat) := edge i ≤ d ∧ d < edge (i+1)

theorem separate {edge : Nat → Nat} (order : ∀ i j, i ≤ j → edge i ≤ edge j)
    {i d cut : Nat} (atStep : InStep edge i d) (inside : edge 2 < cut ∧ cut < edge 3) :
    (i < 2 → d < cut) ∧ (2 < i → cut < d) := by
  obtain ⟨a,b⟩ := atStep
  constructor
  · intro h
    exact Nat.lt_trans (Nat.lt_of_lt_of_le b (order _ 2 (by omega))) inside.1
  · intro h
    exact Nat.lt_of_lt_of_le inside.2 (Nat.le_trans (order 3 _ h) a)

/-- 大寒起算，十五日一气、四气一步的日法试设。 -/
def grid (i : Nat) := i * 60

theorem inside_third :
    grid 2 < 150 ∧ 150 < grid 3 ∧
    InStep grid 2 149 ∧ InStep grid 2 150 ∧ InStep grid 2 151 ∧
    2*12175 < 150*200 ∧ 153*200 < 3*12175 := by
  unfold InStep grid
  decide

open SWCore

/-- 临床前件须另给。夏至日单列，观测来自同人同次。 -/
def observation (cause : Bool) (d cut : Nat) : List Fact :=
  (if cause then [⟨.context, "伤寒成温"⟩] else []) ++
  [⟨.time, if d < cut then "夏至前" else if cut < d then "夏至后" else "夏至日"⟩]

theorem classified {edge : Nat → Nat} (order : ∀ i j, i ≤ j → edge i ≤ edge j)
    {i d cut : Nat} (atStep : InStep edge i d) (inside : edge 2 < cut ∧ cut < edge 3)
    {m : Fact → Prop} (h : Valid SW31.rules (observation true d cut) m) :
    (i < 2 → m ⟨.kind, "病温"⟩) ∧ (2 < i → m ⟨.kind, "病暑"⟩) := by
  obtain ⟨early, late⟩ := separate order atStep inside
  constructor
  · intro hi
    simp only [observation, early hi, if_true, List.cons_append, List.nil_append] at h
    exact SW31.solstice.1 m h
  · intro hi
    simp only [observation, Nat.not_lt_of_ge (Nat.le_of_lt (late hi)), late hi, if_true,
      if_false, List.cons_append, List.nil_append] at h
    have after : ∀ n, Valid SW31.rules [⟨.context, "伤寒成温"⟩, ⟨.time, "夏至后"⟩] n →
        n ⟨.kind, "病暑"⟩ := entails.mpr (by decide)
    exact after m h

theorem clinical_limits (d cut : Nat) :
    OpenAt SW31.rules (observation false d cut) ⟨.kind, "病温"⟩ ∧
    OpenAt SW31.rules (observation false d cut) ⟨.kind, "病暑"⟩ ∧
    OpenAt SW31.rules (observation true cut cut) ⟨.kind, "病温"⟩ ∧
    OpenAt SW31.rules (observation true cut cut) ⟨.kind, "病暑"⟩ := by
  unfold observation
  simp only [Nat.lt_irrefl, if_false, if_true, Bool.false_eq_true, List.cons_append,
    List.nil_append]
  repeat' first | split
  all_goals exact ⟨undecided (by decide), undecided (by decide), SW31.solstice.2,
    undecided (by decide)⟩

/-- 开区间沿用伤寒例旧读。二之气首日碰到春分界，余日还要给暴寒。 -/
theorem cold_window {d : Nat} (h : InStep grid 1 d) (cold : Bool) :
    SH03.epidemic (d-15) cold = true ↔ 60 < d ∧ cold = true := by
  unfold InStep grid at h
  simp [SH03.epidemic]
  omega

/-- 同一岁、同一气次、同有冬伤，藏精状态仍可改变吴氏例外读法下的个人结论。 -/
theorem person_open :
    Fire forward 1 1 ∧ InStep grid 1 61 ∧
    WB00B.ExceptionReading True False True ∧ WB00B.ExceptionReading True True False ∧
    SH03.epidemic 46 true ∧ ¬ SH03.epidemic 46 false := by
  exact ⟨by decide, by unfold InStep grid; decide, ⟨fun _ _ => trivial, False.elim⟩,
    WB00B.compatible.2.2, by decide, by decide⟩

end MedicalHarness.Unified.Chronology
