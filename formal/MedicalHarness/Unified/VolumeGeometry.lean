import MedicalHarness.Global.Books.NJ.Volumes
import Std

/-! 《灵枢》与《难经》的形量、受量与平人留量。
    只试所列观察能否由同一换算或同一存量恢复。胃、小肠、回肠、广肠
    分占第 0 至 3 行。行号不进入换算公式，后两处的异名不作同义替换。 -/
namespace MedicalHarness.Unified.VolumeGeometry
open MedicalHarness.Studies

def four {α : Type} (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- 纵长用寸，横向的“大”、径各用一寸六十格。容量一合二十四格。 -/
def span := four 26 320 210 28
def girth := four 900 150 240 480
def bore := four 300 50 80 160
def volume (small extra : Nat) := four 8400 small 4200 (2235+extra)

theorem source_rows :
    List.ofFn span = NJ42.lengths ∧
    List.ofFn (volume 7288 0) = NJ42.capacities 16 ∧
    List.ofFn (volume 7288 0) = X15.regroup ∧
    [some (bore 1), some (bore 2), some (bore 3)] =
      [NJMore.diam 40 "小肠", NJMore.diam 40 "回肠", NJMore.diam 40 "广肠"] ∧
    7288 = NJMore.grain + NJMore.single 16 ∧
    (∀ i, girth i = 3 * bore i) := by decide

/-- 胃定倍数。其余三行反求径，既不预设圆形，也不强取几何圆周率。 -/
theorem ratio_iff (p q x y z : Nat) (hq : 0 < q) :
    (∀ i, p * four 300 x y z i = q * girth i) ↔
      p = 3*q ∧ x = 50 ∧ y = 80 ∧ z = 160 := by
  constructor
  · intro h
    have s : p * 300 = q * 900 := h 0
    have e : p = 3*q := by omega
    have r (u v : Nat) (f : p * u = q * v) : 3*u = v := by
      apply Nat.eq_of_mul_eq_mul_left hq
      rw [← Nat.mul_assoc, Nat.mul_comm q 3, ← e, f]
    have i := r x 150 (h 1)
    have j := r y 240 (h 2)
    have k := r z 480 (h 3)
    omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩ i
    change 3*q*bore i = q*girth i
    rw [source_rows.2.2.2.2.2 i, ← Nat.mul_assoc, Nat.mul_comm q]

theorem match_length (f : Fin 4 → Fin 4) (h : ∀ i, span (f i) = span i) :
    ∀ i, f i = i := by
  have unique : ∀ i j, span i = span j → i = j := by decide
  exact fun i => unique _ _ (h i)

/-- 只试把两处“左环”译成同一回向。分别保留部位可行，统一翻转左右也无济于事。 -/
theorem direction_test :
    (∃ f : Bool → Bool → Bool, f false false = false ∧ f true false = true) ∧
    ¬∃ f : Bool → Bool, f false = false ∧ f false = true := by
  exact ⟨⟨fun i _ => i,rfl,rfl⟩,fun ⟨_,a,b⟩ => Bool.false_ne_true (a.symm.trans b)⟩

/-! 共用系数。用正分母交叉相乘，可用于任意行域和任意分组。 -/
def Fits {ι κ : Type} (base qty : ι → Nat) (tag : ι → κ) :=
  ∃ a b : κ → Nat, ∀ i, 0 < b (tag i) ∧ qty i * b (tag i) = base i * a (tag i)

theorem fit_iff {ι κ : Type} (base qty : ι → Nat) (tag : ι → κ)
    (pos : ∀ i, 0 < base i) :
    Fits base qty tag ↔ ∀ i j, tag i = tag j → qty i * base j = qty j * base i := by
  constructor
  · rintro ⟨a,b,h⟩ i j same
    have eq := (h i).2
    rw [same] at eq
    apply Nat.eq_of_mul_eq_mul_left (h j).1
    calc
      _ = qty i * b (tag j) * base j := by ac_rfl
      _ = base i * a (tag j) * base j := by rw [eq]
      _ = base j * a (tag j) * base i := by ac_rfl
      _ = _ := by rw [← (h j).2]; ac_rfl
  · intro h
    classical
    have choose (t : κ) : ∃ a b, ∀ i, tag i = t → 0 < b ∧ qty i * b = base i * a := by
      by_cases e : ∃ i, tag i = t
      · obtain ⟨j,rfl⟩ := e
        exact ⟨qty j,base j,fun i hi => ⟨pos j,(h i j hi).trans (Nat.mul_comm _ _)⟩⟩
      · exact ⟨0,1,fun i hi => (e ⟨i,hi⟩).elim⟩
    exact ⟨fun t => (choose t).choose,fun t => (choose t).choose_spec.choose,
      fun i => (choose (tag i)).choose_spec.choose_spec i rfl⟩

def cubic (i : Fin 4) := span i * bore i * bore i

theorem coefficients {κ : Type} (tag : Fin 4 → κ) :
    Fits cubic (volume 7288 0) tag ↔ ∀ i j, tag i = tag j → i = j := by
  rw [fit_iff _ _ _ (by decide)]
  have dis : ∀ i j, volume 7288 0 i * cubic j = volume 7288 0 j * cubic i → i = j := by
    decide
  exact ⟨fun h i j hij => dis i j (h i j hij), fun h i j hij => by rw [h i j hij]⟩

theorem four_required :
    Fits cubic (volume 7288 0) id ∧ ¬∃ tag : Fin 4 → Fin 3, Fits cubic (volume 7288 0) tag := by
  refine ⟨(coefficients _).mpr (fun _ _ h => h),?_⟩
  rintro ⟨t,h⟩
  have f := (coefficients t).mp h
  have a := f 0 1
  have b := f 0 2
  have c := f 0 3
  have d := f 1 2
  have e := f 1 3
  have g := f 2 3
  omega

/-- 放开广肠未明列的水量。只在规定的整格内，能与前三行中任一行共用系数的情形。 -/
theorem missing_water (w : Nat) :
    (∃ i : Fin 4, i ≠ 3 ∧ volume 7288 w i * cubic 3 = volume 7288 w 3 * cubic i) ↔
      w = 5 := by
  constructor
  · rintro ⟨i,ne,h⟩
    have cases : ∀ i : Fin 4, i ≠ 3 → i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cases i ne with rfl | rfl | rfl
    · change 8400 * 716800 = (2235+w) * 2340000 at h
      omega
    · change 7288 * 716800 = (2235+w) * 800000 at h
      omega
    · change 4200 * 716800 = (2235+w) * 1344000 at h
      omega
  · rintro rfl
    exact ⟨2,by decide,by decide⟩

/-! 若只要求同组径越大每寸所受不减，给出由有限记录构造全部可行分组的判据。 -/
def Curve {ι κ : Type} (x y : ι → Nat) (tag : ι → κ) :=
  ∃ f : κ → Nat → Nat, (∀ t a b, a ≤ b → f t a ≤ f t b) ∧ ∀ i, f (tag i) (x i) = y i

def lower {ι κ : Type} [DecidableEq κ] (x y : ι → Nat) (tag : ι → κ)
    (t : κ) (d : Nat) : List ι → Nat
  | [] => 0
  | i :: is =>
    max (if tag i = t ∧ x i ≤ d then y i else 0) (lower x y tag t d is)

theorem lower_le {ι κ : Type} [DecidableEq κ] (x y : ι → Nat) (tag : ι → κ)
    (t : κ) (d z : Nat) (is : List ι) :
    lower x y tag t d is ≤ z ↔ ∀ i ∈ is, tag i = t → x i ≤ d → y i ≤ z := by
  induction is with
  | nil => simp [lower]
  | cons i is ih =>
    simp only [lower,Nat.max_le,ih,List.forall_mem_cons]
    split <;> grind

theorem curve_iff {ι κ : Type} (x y : ι → Nat) (tag : ι → κ)
    (rows : List ι) (allRows : ∀ i, i ∈ rows) :
    Curve x y tag ↔ ∀ i j, tag i = tag j → x i ≤ x j → y i ≤ y j := by
  constructor
  · rintro ⟨f,mono,ok⟩ i j h le
    rw [← ok, ← ok j, h]
    exact mono _ _ _ le
  · intro pairs
    classical
    refine ⟨fun t d => lower x y tag t d rows,?_,?_⟩
    · intro t a b h
      apply (lower_le _ _ _ _ _ _ _).mpr
      exact fun i hi e u => (lower_le x y tag t b _ rows).mp (Nat.le_refl _)
        i hi e (Nat.le_trans u h)
    · intro j
      refine Nat.le_antisymm ((lower_le _ _ _ _ _ _ _).mpr (fun i _ => pairs i j)) ?_
      exact (lower_le x y tag (tag j) (x j) _ rows).mp (Nat.le_refl _)
        j (allRows j) rfl (Nat.le_refl _)

def indices : List (Fin 4) := [0,1,2,3]

/-- 87360 是四段长度的公倍数。仅清分母，无额外精度假设。 -/
def rate (small : Nat) (i : Fin 4) := (87360 / span i) * volume small 0 i

theorem rate_exact (small : Nat) (i : Fin 4) :
    span i * rate small i = 87360 * volume small 0 i := by
  have h : ∀ k, span k * (87360 / span k) = 87360 := by decide
  unfold rate
  rw [← Nat.mul_assoc,h]

theorem two_groups {κ : Type} (tag : Fin 4 → κ) :
    Curve bore (rate 7288) tag ↔ tag 1 ≠ tag 2 := by
  rw [curve_iff _ _ _ indices (by decide)]
  have test : ∀ i j, bore i ≤ bore j → rate 7288 i ≤ rate 7288 j ∨ i = 1 ∧ j = 2 := by
    decide
  constructor
  · intro h e
    exact (by decide : ¬ rate 7288 1 ≤ rate 7288 2) (h 1 2 e (by decide))
  · intro h i j e le
    rcases test i j le with u | ⟨rfl,rfl⟩
    · exact u
    · exact (h e).elim

theorem pair_releases :
    Curve bore (rate 7288) (fun i => decide (i = 1)) ∧
    Curve bore (rate 7288) (fun i => decide (i = 2)) ∧
    ¬Curve bore (rate 7288) (fun _ => ()) := by
  rw [two_groups,two_groups,two_groups]
  decide

/-- 仅撤掉小肠的受量，保留另外三段。刻画所有能恢复单调性的本格取值。 -/
theorem small_range (v : Nat) : Curve bore (rate v) (fun _ => ()) ↔ v ≤ 6400 := by
  rw [curve_iff _ _ _ indices (by decide)]
  constructor
  · intro h
    have k : 273 * v ≤ 416 * 4200 := h 1 2 rfl (by decide)
    omega
  · intro h i j _ le
    have ord : ∀ a b, bore a ≤ bore b →
        (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b ≠ 1) ∨ a = b := by decide
    have lo : ∀ a, a ≠ 1 → 1747200 ≤ rate 7288 a := by decide
    have other : ∀ a b, a ≠ 1 → b ≠ 1 → bore a ≤ bore b →
        rate 7288 a ≤ rate 7288 b := by decide
    have keep (k) (e : k ≠ 1) : rate v k = rate 7288 k := by
      have c : ∀ a : Fin 4, a ≠ 1 → a = 0 ∨ a = 2 ∨ a = 3 := by decide
      rcases c k e with rfl | rfl | rfl <;> rfl
    rcases ord i j le with ⟨rfl,hj⟩ | ⟨hi,hj⟩ | rfl
    · rw [keep j hj]
      exact Nat.le_trans (show 273 * v ≤ 1747200 by omega) (lo j hj)
    · rw [keep i hi,keep j hj]
      exact other i j hi hj le
    · exact Nat.le_refl _

/-- 若保留另三项并另给总量，单调性和精确求和同时成立的充要条件。 -/
theorem total_range (total : Nat) :
    (∃ v, Curve bore (rate v) (fun _ => ()) ∧
      (List.ofFn (volume v 0)).sum = total) ↔ 14835 ≤ total ∧ total ≤ 21235 := by
  have eq (v : Nat) : (List.ofFn (volume v 0)).sum = 14835 + v := by
    change 8400 + (v + (4200 + (2235 + 0))) = 14835 + v
    omega
  simp only [small_range,eq]
  constructor
  · rintro ⟨v,h,rfl⟩
    omega
  · intro h
    exact ⟨total - 14835,by omega,by omega⟩

theorem variant_trial :
    7288 = 6400 + 37 * 24 ∧
    (List.ofFn (volume 6192 0)).sum = NJ42.variantTotal ∧
    Curve bore (rate 6192) (fun _ => ()) ∧
    ¬(∃ v, Curve bore (rate v) (fun _ => ()) ∧
      (List.ofFn (volume v 0)).sum = NJ42.stated 16) := by
  rw [small_range,total_range]
  decide

/-- 允许三丈三尺、直径异文及后段三种水量读法形成更宽包络。
    只需小肠径不大于对读段，逆序在包络上仍然严格。 -/
theorem robust_order (l d w : Nat) (len : l ≤ 330) (dia : 50 ≤ d)
    (water : 1476 ≤ w) :
    50 ≤ d ∧ 4200 * l < (NJMore.grain + w) * 210 := by
  unfold NJMore.grain
  omega

theorem water_range :
    ∀ k ∈ [12,16], ∀ w ∈ [NJMore.single k,NJMore.sample k,NJMore.attached k],
      1476 ≤ w := by decide

/-! 《骨度》与《本藏》的长短。数值锚点由试验另给，不能从“过则”推出个体比例。 -/
def Relative (navel ref n : Nat) (loose wide tight : Prop) :=
  (65 < navel → ref < n) ∧ (navel < 65 → n < ref) ∧
  (loose ∧ wide → ref < n) ∧ (tight → n < ref)

theorem relative_iff (navel ref : Nat) (pos : 0 < ref) (loose wide tight : Prop) :
    (∃ n, Relative navel ref n loose wide tight) ↔
    ¬((65 < navel ∨ loose ∧ wide) ∧ (navel < 65 ∨ tight)) := by
  constructor
  · rintro ⟨n,a,b,c,d⟩ ⟨l,s⟩
    exact Nat.lt_asymm (l.elim a c) (s.elim b d)
  · intro h
    by_cases l : 65 < navel ∨ loose ∧ wide
    · have s : ¬(navel < 65 ∨ tight) := fun e => h ⟨l,e⟩
      exact ⟨ref+1,fun _ => by omega,fun e => (s (.inl e)).elim,
        fun _ => by omega,fun e => (s (.inr e)).elim⟩
    · exact ⟨ref-1,fun e => (l (.inl e)).elim,fun _ => by omega,
        fun e => (l (.inr e)).elim,fun _ => by omega⟩

theorem relative_release :
    (∃ n, Relative 64 210 n False True False) ∧
    (∃ n, Relative 65 210 n True True False) ∧
    ¬(∃ n, Relative 64 210 n True True False) ∧
    Relative 65 210 209 False False False ∧ Relative 65 210 211 False False False := by
  simp only [relative_iff _ _ (show 0 < 210 by decide)]
  simp [Relative]

/-! 所受与所留。使用胃中与肠胃之中同人、同时、同物的额外对应。 -/
theorem initial_stock (g w a b : Nat) (stomach : g = 200*24 ∧ w = 150*24) :
    (g+a = 200*24 ∧ w+b = 150*24) ↔ a = 0 ∧ b = 0 := by omega

def Distributed (a b c v : Nat) :=
  ∃ x y z, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ x+y+z = v

theorem distribution (a b c v : Nat) : Distributed a b c v ↔ v ≤ a+b+c := by
  constructor
  · rintro ⟨x,y,z,h,k,l,rfl⟩
    omega
  · intro le
    exact ⟨min a v,min b (v-a),v-a-b,by omega,by omega,by omega,by omega⟩

theorem first_part (a b c v x : Nat) :
    (∃ y z, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ x+y+z = v) ↔
      x ≤ a ∧ x ≤ v ∧ v ≤ x+b+c := by
  constructor
  · rintro ⟨y,z,h,k,l,rfl⟩
    omega
  · intro le
    exact ⟨min b (v-x),v-x-b,by omega,by omega,by omega,by omega⟩

theorem transfer_range (x : Nat) :
    (∃ y z, x ≤ 7288 ∧ y ≤ 4200 ∧ z ≤ 2235 ∧ x+y+z = 8400) ↔
      1965 ≤ x ∧ x ≤ 7288 := by
  rw [first_part]
  omega

/-- 胃已空，给入和排出只计净量。若肠满指三段全达所列值，求共存所需给入。 -/
theorem all_full (x y z input loss : Nat)
    (cap : x ≤ 7288 ∧ y ≤ 4200 ∧ z ≤ 2235)
    (balance : x+y+z+loss = 8400+input) :
    (x = 7288 ∧ y = 4200 ∧ z = 2235) ↔ input = 5323 + loss := by omega

theorem fill_trials :
    Distributed 7288 4200 2235 8400 ∧
    7288+4200+2235 = 8400+5323 ∧ 0 < 5323 ∧
    4800 + 3600 = (4800+1528) + (0+1800) + (0+272) ∧
    4800+1528 ≤ 7288 ∧ 0+1800 ≤ 4200 ∧ 0+272 ≤ 2235 := by
  rw [distribution]
  decide

/-- 分列值若为不可互换的分量上限，广肠另给可容水 w。试验胃已空的末态。 -/
def Separate (w grain water : Nat) :=
  Distributed 5760 2400 2235 grain ∧ Distributed 1528 1800 w water

theorem separate_iff (w grain water : Nat) :
    Separate w grain water ↔ grain ≤ 10395 ∧ water ≤ 3328+w := by
  unfold Separate
  rw [distribution,distribution]

theorem component_threshold (w : Nat) :
    Separate w 4800 3600 ↔ 272 ≤ w := by
  rw [separate_iff]
  omega

theorem geometry_and_transfer :
    (∃ i : Fin 4, i ≠ 3 ∧ volume 7288 5 i * cubic 3 = volume 7288 5 3 * cubic i) ∧
    Separate 272 4800 3600 ∧
    ¬(∃ w, (∃ i : Fin 4, i ≠ 3 ∧ volume 7288 w i * cubic 3 = volume 7288 w 3 * cubic i) ∧
      Separate w 4800 3600) := by
  simp only [missing_water,component_threshold]
  simp

/-- 后段复见的三种水量另试，不改胃中所留。 -/
theorem different_water (w : Nat) :
    (Distributed (NJMore.single 16) 1800 w 3600 ↔ 272 ≤ w) ∧
    (Distributed (NJMore.sample 16) 1800 w 3600 ↔ 240 ≤ w) ∧
    (Distributed (NJMore.attached 16) 1800 w 3600 ↔ 312 ≤ w) := by
  simp only [distribution,NJMore.single,NJMore.sample,NJMore.attached,NJMore.rearWater]
  omega

/-! 每次二升半，七日共十四次。给排出总量，不规定各次水谷比例。 -/
def Ledger (a : Nat → Nat) :=
  a 0 = 0 ∧ a 14 = 3600 ∧
    ∀ t, t ≤ 14 → a t ≤ 3600 ∧ a t ≤ 600*t ∧ 600*t ≤ 4800 + a t ∧
      (t < 14 → a t ≤ a (t+1) ∧ a (t+1) ≤ a t + 600)

/-- 在第 k 次后恰好累计排水 r 的一条完整轨迹。 -/
def schedule (k r t : Nat) :=
  if t ≤ k then min r (600*t) else min 3600 (r + 600*(t-k))

theorem trajectory (k r : Nat) (time : k ≤ 14) :
    (∃ a, Ledger a ∧ a k = r) ↔ r ≤ 3600 ∧ r ≤ 600*k ∧ 600*k ≤ 4800+r := by
  constructor
  · rintro ⟨a,h,rfl⟩
    obtain ⟨u,v,w,_⟩ := h.2.2 k time
    exact ⟨u,v,w⟩
  · intro h
    refine ⟨schedule k r,⟨?_,?_,?_⟩,?_⟩
    · simp [schedule]
    · unfold schedule
      split <;> omega
    · intro t ht
      unfold schedule
      split <;> split <;> omega
    · simp [schedule,Nat.min_eq_left h.2.1]

def Transfer (k w : Nat) (a : Nat → Nat) :=
  Separate w (4800 - (600*k-a k)) (3600-a k)

theorem at_time {k w : Nat} (time : k ≤ 14) {a : Nat → Nat} (history : Ledger a) :
    Transfer k w a ↔ 272 ≤ w + a k := by
  obtain ⟨u,v,l,_⟩ := history.2.2 k time
  rw [Transfer,separate_iff]
  omega

/-- 先问有哪条历史可转，再问每条历史能否转。时间以排出次数计。 -/
theorem transfer_quantifiers (k w : Nat) (time : k ≤ 14) :
    ((∃ a, Ledger a ∧ Transfer k w a) ↔ 272 ≤ w ∨ 1 ≤ k) ∧
    ((∀ a, Ledger a → Transfer k w a) ↔ 272 ≤ w ∨ 9 ≤ k) := by
  constructor
  · constructor
    · rintro ⟨a,h,m⟩
      have p := (at_time time h).mp m
      have u := h.2.2 k time
      omega
    · intro e
      obtain ⟨a,h,r⟩ := (trajectory k (min 3600 (600*k)) time).mpr (by omega)
      exact ⟨a,h,(at_time time h).mpr (by omega)⟩
  · constructor
    · intro e
      obtain ⟨a,h,r⟩ := (trajectory k (600*k-4800) time).mpr (by omega)
      have p := (at_time time h).mp (e a h)
      omega
    · intro e a h
      have p := h.2.2 k time
      exact (at_time time h).mpr (by omega)

theorem same_total_two_histories :
    ∃ a b, Ledger a ∧ Ledger b ∧ Transfer 1 0 a ∧ ¬Transfer 1 0 b ∧
      a 1 = 600 ∧ b 1 = 0 ∧ a 14 = b 14 := by
  obtain ⟨a,h,u⟩ := (trajectory 1 600 (by decide)).mpr (by decide)
  obtain ⟨b,g,v⟩ := (trajectory 1 0 (by decide)).mpr (by decide)
  refine ⟨a,b,h,g,(at_time (by decide) h).mpr ?_,?_,u,v,h.2.1.trans g.2.1.symm⟩
  · omega
  · rw [at_time (by decide) g]
    omega

/-! 可供任意后续 w 试验使用的最少信息。末六次无需补记。 -/
def clipped (a : Nat → Nat) (k : Nat) := min 272 (a k)

theorem all_supplies {a b : Nat → Nat} (ha : Ledger a) (hb : Ledger b) :
    (∀ k, k ≤ 14 → ∀ w, Transfer k w a ↔ Transfer k w b) ↔
    ∀ k, 1 ≤ k → k ≤ 8 → clipped a k = clipped b k := by
  constructor
  · intro h k _ le
    have t : k ≤ 14 := by omega
    have x := h k t (272-a k)
    have y := h k t (272-b k)
    rw [at_time t ha,at_time t hb] at x y
    unfold clipped
    omega
  · intro h k hk w
    rw [at_time hk ha,at_time hk hb]
    by_cases e : 1 ≤ k ∧ k ≤ 8
    · have eq := h k e.1 e.2
      unfold clipped at eq
      omega
    · have ua := ha.2.2 k hk
      have ub := hb.2.2 k hk
      omega

/-- 前八次的截断读数整体可实现，恰好要求从零开始、不减且不超过 272。 -/
def Prefix (e : Nat → Nat) :=
  e 0 = 0 ∧ ∀ k, k ≤ 8 → e k ≤ 272 ∧ (k < 8 → e k ≤ e (k+1))

def extend (e : Nat → Nat) (t : Nat) :=
  if t ≤ 8 then e t else min 3600 (e 8 + 600*(t-8))

theorem prefix_iff (e : Nat → Nat) :
    (∃ a, Ledger a ∧ ∀ t, t ≤ 8 → clipped a t = e t) ↔ Prefix e := by
  constructor
  · rintro ⟨a,h,eq⟩
    refine ⟨?_,?_⟩
    · rw [← eq 0 (by decide)]
      simp [clipped,h.1]
    · intro k hk
      rw [← eq k hk]
      refine ⟨Nat.min_le_left _ _,?_⟩
      intro less
      rw [← eq (k+1) (by omega)]
      have u := (h.2.2 k (by omega)).2.2.2 (by omega)
      unfold clipped
      omega
  · rintro ⟨zero,h⟩
    refine ⟨extend e,⟨?_,?_,?_⟩,?_⟩
    · simp [extend,zero]
    · simp [extend,Nat.min_eq_left (show 3600 ≤ e 8 + 600*6 by omega)]
    · intro t ht
      have l := h 8 (by decide)
      unfold extend
      split
      · next p =>
        have g := h t p
        split
        · next p' =>
          have b := h (t+1) p'
          by_cases eq : t = 0
          · subst t
            omega
          · omega
        · have eq : t = 8 := by omega
          subst t
          omega
      · split <;> omega
    · intro t ht
      simp [clipped,extend,ht,Nat.min_eq_right (h t ht).1]

theorem each_needed (i : Nat) (first : 1 ≤ i) (last : i ≤ 8) :
    ∃ a b, Ledger a ∧ Ledger b ∧
      (∀ t, t ≤ 8 → t ≠ i → clipped a t = clipped b t) ∧
      Transfer i 0 a ∧ ¬Transfer i 0 b := by
  have p : Prefix (fun t => if i ≤ t then 272 else 0) := by
    dsimp only [Prefix]
    constructor
    · split <;> omega
    · intro k hk
      split <;> split <;> omega
  have q : Prefix (fun t => if i < t then 272 else 0) := by
    dsimp only [Prefix]
    constructor
    · split <;> omega
    · intro k hk
      split <;> split <;> omega
  obtain ⟨a,h,u⟩ := (prefix_iff _).mpr p
  obtain ⟨b,g,v⟩ := (prefix_iff _).mpr q
  refine ⟨a,b,h,g,?_,?_⟩
  · intro t ht ne
    rw [u t ht,v t ht]
    split <;> split <;> omega
  · rw [at_time (by omega) h,at_time (by omega) g]
    have x := u i last
    have y := v i last
    simp [clipped] at x y
    omega

/-! 合并检查。各读法独立给入，不凭容量选择直径或方向。 -/
def SharedRows (length x y z water p q : Nat) :=
  LS30.total length = 6044 ∧ LS30.gut length = NJ42.lengths.sum * 10 ∧
  (∀ i, p * four 300 x y z i = q * girth i) ∧
  List.ofFn (volume (NJMore.grain + water) 0) = X15.regroup

theorem joint_rows (length x y z water p q : Nat) (hq : 0 < q) :
    SharedRows length x y z water p q ↔
      length = 3200 ∧ x = 50 ∧ y = 80 ∧ z = 160 ∧ water = 1528 ∧ p = 3*q := by
  unfold SharedRows
  rw [LS30.required_length,X15.same_segment,ratio_iff _ _ _ _ _ hq]
  have cap : List.ofFn (volume (NJMore.grain + water) 0) = X15.regroup ↔
      water = 1528 := by
    change ([8400,5760+water,4200,2235] : List Nat) = [8400,7288,4200,2235] ↔ _
    simp
    omega
  rw [cap]
  omega

theorem joint_witness :
    SharedRows 3200 50 80 160 (NJMore.single 16) 3 1 ∧
    ¬SharedRows 3300 50 80 160 (NJMore.single 16) 3 1 ∧
    ¬SharedRows 3200 50 90 160 (NJMore.single 16) 3 1 ∧
    ¬SharedRows 3200 50 60 160 (NJMore.single 16) 3 1 ∧
    ¬SharedRows 3200 50 80 150 (NJMore.single 16) 3 1 ∧
    ¬SharedRows 3200 50 80 160 (NJMore.sample 16) 3 1 := by
  simp only [joint_rows _ _ _ _ _ _ _ (show 0 < 1 by decide)]
  decide

/-- 单取回肠与广肠试共用系数。任意细分格距，额外五格仍达不到二百七十二格。 -/
theorem refined_obstruction (n w : Nat) (pos : 0 < n) :
    (4200*n*716800 = (2235*n+w)*1344000 ↔ w = 5*n) ∧
    (Distributed (1528*n) (1800*n) w (3600*n) ↔ 272*n ≤ w) ∧
    ¬(4200*n*716800 = (2235*n+w)*1344000 ∧ Distributed (1528*n) (1800*n) w (3600*n)) := by
  simp only [distribution]
  omega

end MedicalHarness.Unified.VolumeGeometry
