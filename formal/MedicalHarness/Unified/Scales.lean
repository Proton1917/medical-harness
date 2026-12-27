import MedicalHarness.Unified.Points
import Std
namespace MedicalHarness.Unified.Scales
open Points

def covers (r e t : Rat) := 1 - e ≤ r*t ∧ r*t ≤ 1 + e

def ratio (p : Span) : Rat := (p.2.1 : Rat) / (p.2.2 : Rat)

def shared (xs : List Span) (r e : Rat) :=
  ∀ p ∈ xs, covers r e (ratio p)

def ends (xs : List Span) (l u : Rat) :=
  (∃ p ∈ xs, ratio p = l) ∧ (∃ p ∈ xs, ratio p = u) ∧
  ∀ p ∈ xs, l ≤ ratio p ∧ ratio p ≤ u

/-- 所有行共用正系数。下限只查最小比值，上限只查最大比值。
    上下两式可用不同系数，因而也包含要求正反两向同时受限的情形。 -/
private theorem extremes {xs : List Span} {l u a b : Rat} (h : ends xs l u)
    (ha : 0 < a) (hb : 0 < b) (d e : Rat) :
    (∀ p ∈ xs, d ≤ a*ratio p ∧ b*ratio p ≤ e) ↔ d ≤ a*l ∧ b*u ≤ e := by
  obtain ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,bd⟩ := h
  constructor
  · exact fun k => ⟨(k p hp).1,(k q hq).2⟩
  · rintro ⟨x,y⟩ s hs
    exact ⟨Rat.le_trans x (Rat.mul_le_mul_of_nonneg_left (bd s hs).1 (by grind)),
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (bd s hs).2 (by grind)) y⟩

theorem envelope {xs : List Span} {l u r e : Rat} (h : ends xs l u) (hr : 0 < r) :
    shared xs r e ↔ 1-e ≤ r*l ∧ r*u ≤ 1+e := extremes h hr hr _ _

theorem positive_quotient {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  simpa [Rat.lt_div_iff hb] using ha

/-- 两端反向等偏，若别的正尺度能以同样小的偏差容纳所有行，必等于原尺度。 -/
theorem balanced {xs : List Span} {l u : Rat} (h : ends xs l u)
    (hl : 0 < l) (hu : 0 < u) (s d : Rat)
    (hs : 0 < s) (left : s*l = 1-d) (right : s*u = 1+d) :
    shared xs s d ∧ ∀ r e, 0 < r → shared xs r e → d ≤ e ∧ (e = d → r = s) := by
  refine ⟨(envelope h hs).mpr (by grind),?_⟩
  intro r e hr he
  obtain ⟨a,b⟩ := (envelope h hr).mp he
  by_cases low : r < s
  · have lt := Rat.mul_lt_mul_of_pos_right low hl
    grind
  by_cases high : s < r
  · have lt := Rat.mul_lt_mul_of_pos_right high hu
    grind
  grind

theorem minimax {xs : List Span} {l u : Rat} (h : ends xs l u) (hl : 0 < l) (hu : 0 < u) :
    let s := 2 / (l+u)
    let d := 1-s*l
    0 < s ∧ 0 ≤ d ∧ shared xs s d ∧
    ∀ r e, 0 < r → shared xs r e → d ≤ e ∧ (e = d → r = s) := by
  intro s d
  have hs : 0 < s := positive_quotient (by decide) (by grind)
  have tot : s*(l+u) = 2 := Rat.div_mul_cancel (by grind)
  rw [Rat.mul_add] at tot
  have left : s*l = 1-d := by unfold d; grind
  have right : s*u = 1+d := by unfold d; grind
  obtain ⟨p,hp,ep⟩ := h.1
  have ord : l ≤ u := ep ▸ (h.2.2 p hp).2
  have le := Rat.mul_le_mul_of_nonneg_left ord (show 0 ≤ s by grind)
  exact ⟨hs,by grind,balanced h hl hu s d hs left right⟩

theorem foot_ends : ends spans (2/3) (3/2) := by
  refine ⟨⟨spans[6],by decide +kernel⟩,⟨spans[7],by decide +kernel⟩,by decide +kernel⟩

def allRows := spans ++ depthPairs

theorem all_ends : ends allRows (3/5) (8/3) := by
  refine ⟨⟨depthPairs[6],by decide +kernel⟩,⟨depthPairs[3],by decide +kernel⟩,by decide +kernel⟩

theorem foot_bound :
    shared spans (12/13) (5/13) ∧ ∀ r e, 0 < r → shared spans r e →
      5/13 ≤ e ∧ (e = 5/13 → r = 12/13) := by
  with_unfolding_all exact (minimax foot_ends (by decide +kernel) (by decide +kernel)).2.2

theorem global_bound :
    shared allRows (30/49) (31/49) ∧ ∀ r e, 0 < r → shared allRows r e →
      31/49 ≤ e ∧ (e = 31/49 → r = 30/49) := by
  with_unfolding_all exact (minimax all_ends (by decide +kernel) (by decide +kernel)).2.2

/-- 所有非负候选偏差与正尺度的答案均须保真。 -/
def sufficient (xs ys : List Span) :=
  ∀ r e, 0 < r → 0 ≤ e → (shared xs r e ↔ shared ys r e)

/-- 取一个全表失败、其余每一行都能通过的同一组参数，就是不可省略的证据。 -/
theorem indispensable {xs ys : List Span} {p : Span} {r e : Rat}
    (sub : ∀ q ∈ ys, q ∈ xs) (keep : sufficient xs ys)
    (hr : 0 < r) (he : 0 ≤ e) (no : ¬shared xs r e)
    (other : ∀ q ∈ xs, q ≠ p → covers r e (ratio q)) : p ∈ ys := by
  by_cases h : p ∈ ys
  · exact h
  · exact (no ((keep r e hr he).mpr
      (fun q hq => other q (sub q hq) (fun eq => h (eq ▸ hq))))).elim

theorem enough {xs ys : List Span} {l u : Rat} {p q : Span}
    (sub : ∀ z ∈ ys, z ∈ xs) (hx : ends xs l u) (hp : p ∈ ys) (hq : q ∈ ys)
    (lo : ratio p = l) (hi : ratio q = u) : sufficient xs ys := by
  intro r e hr _
  refine ⟨fun h z hz => h z (sub z hz),fun h => (envelope hx hr).mpr ?_⟩
  rw [← lo,← hi]
  exact ⟨(h p hp).1,(h q hq).2⟩

def low := ("衝陽",3,5)
def high := ("巨虛上廉",8,3)

theorem minimal (ys : List Span) (sub : ∀ z ∈ ys, z ∈ allRows) :
    sufficient allRows ys ↔ low ∈ ys ∧ high ∈ ys := by
  constructor
  · intro keep
    have need (p : Span) (r e : Rat) (test : 0 < r ∧ 0 ≤ e ∧ e < 31/49 ∧
        ∀ z ∈ allRows, z ≠ p → covers r e (ratio z)) : p ∈ ys :=
      indispensable sub keep test.1 test.2.1
        (fun h => Rat.not_lt.mpr (global_bound.2 _ _ test.1 h).1 test.2.2.1) test.2.2.2
    exact ⟨need low (3/5) (3/5) (by unfold covers; decide +kernel),
      need high (80/99) (17/33) (by unfold covers; decide +kernel)⟩
  · rintro ⟨p,q⟩
    exact enough sub all_ends p q (by decide +kernel) (by decide +kernel)

theorem comparisons (extras : List Span) (sub : ∀ z ∈ extras, z ∈ depthPairs) :
    sufficient allRows (spans ++ extras) ↔ low ∈ extras ∧ high ∈ extras := by
  have sub' : ∀ z ∈ spans ++ extras, z ∈ allRows := by
    intro z hz
    exact List.mem_append.mpr ((List.mem_append.mp hz).imp id (sub z))
  rw [minimal _ sub']
  simp [show low ∉ spans by decide,show high ∉ spans by decide]

/-- 在只有定位证据的模型上，先补一项后剩余所需的比较恰为另一项。 -/
theorem two_more : sufficient allRows (spans ++ [low,high]) ∧
    ∀ extras, (∀ z ∈ extras, z ∈ depthPairs) →
      sufficient allRows (spans ++ extras) → 2 ≤ extras.length := by
  refine ⟨(comparisons _ (by decide)).mpr (by decide),?_⟩
  intro extras sub keep
  obtain ⟨l,h⟩ := (comparisons extras sub).mp keep
  exact Irredundance.count (xs := [low,high]) (ys := extras) (by decide) Eq
    (fun p hp => ⟨p,by simp at hp; rcases hp with rfl|rfl <;> assumption,rfl⟩)
    (fun _ _ _ _ _ a b => a.trans b.symm)

/-- 交换参照书会倒转比值和端点。 -/
def reverse := allRows.map fun p => (p.1,p.2.2,p.2.1)

theorem reverse_bound :
    shared reverse (48/49) (31/49) ∧ ∀ r e, 0 < r → shared reverse r e →
      31/49 ≤ e ∧ (e = 31/49 → r = 48/49) := by
  have h : ends reverse (3/8) (5/3) :=
    ⟨⟨("巨虛上廉",3,8),by decide +kernel⟩,⟨("衝陽",5,3),by decide +kernel⟩,by decide +kernel⟩
  with_unfolding_all exact (minimax h (by decide +kernel) (by decide +kernel)).2.2


/-- 任意后续增补仍可替换原记录。反向只须检验不增补的情形。 -/
theorem stable (xs ys : List Span) :
    sufficient xs ys ↔ ∀ more, sufficient (xs ++ more) (ys ++ more) := by
  constructor
  · intro h more r e hr he
    have eq := h r e hr he
    simp only [shared,List.mem_append] at *
    grind
  · intro h
    simpa using h []

/-- 锚定同尺时不再择优改变比例。 -/
theorem anchored (e : Rat) : shared allRows 1 e ↔ 5/3 ≤ e := by
  rw [envelope all_ends (by decide)]
  grind

/-- 正反比较共用一对互逆比例，以倍率 k 同时控制两个方向。 -/
def bilateral (xs : List Span) (r k : Rat) :=
  ∀ p ∈ xs, 1 ≤ k * (r * ratio p) ∧ r * ratio p ≤ k

theorem bilateral_iff {xs : List Span} {l u k : Rat} (h : ends xs l u)
    (hl : 0 < l) (hu : 0 < u) (hk : 0 < k) :
    (∃ r, 0 < r ∧ bilateral xs r k) ↔ u ≤ k*k*l := by
  have check {r : Rat} (hr : 0 < r) : bilateral xs r k ↔ 1 ≤ k*(r*l) ∧ r*u ≤ k := by
    simpa only [bilateral,Rat.mul_assoc] using extremes h (Rat.mul_pos hk hr) hr 1 k
  constructor
  · rintro ⟨r,hr,pass⟩
    obtain ⟨a,b⟩ := (check hr).mp pass
    have left := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ u by grind)
    have right := Rat.mul_le_mul_of_nonneg_left b
      (show 0 ≤ k*l by have := Rat.mul_pos hk hl; grind)
    grind
  · intro bound
    let r := k/u
    have hr : 0 < r := positive_quotient hk hu
    have cancel : r*u = k := Rat.div_mul_cancel (by grind)
    refine ⟨r,hr,(check hr).mpr ⟨?_,by grind⟩⟩
    by_cases a : k*(r*l) < 1
    · have lt := Rat.mul_lt_mul_of_pos_right a hu
      rw [Rat.one_mul,show k*(r*l)*u = k*(r*u)*l by grind,cancel] at lt
      exact False.elim (by grind)
    · grind

theorem bilateral_global (k : Rat) (hk : 0 < k) :
    (∃ r, 0 < r ∧ bilateral allRows r k) ↔ 40 ≤ 9*(k*k) := by
  rw [bilateral_iff all_ends (by decide +kernel) (by decide +kernel) hk]
  grind

end MedicalHarness.Unified.Scales
