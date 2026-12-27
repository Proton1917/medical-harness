import MedicalHarness.Unified.Validation
import MedicalHarness.Unified.External
import MedicalHarness.Unified.Reliability
import MedicalHarness.Unified.Marginal

/-! 保留评定规程、可见输入、配对与缺失身份。只在数值约束允许时共同补表。
    经验四格来自 Wong 等表 11、13。补表只是计数见证。 -/
namespace MedicalHarness.Unified.Protocol

section Matched

/-- 在一个基线分层内，两个规程各有是、否计数。k 为两边都有记录的人数，
    d 为这些人中两边不同的次数。四格之外是两组互斥的单侧记录及共同缺失。 -/
def Overlap (n : Nat) (l r : External.Row) (k d : Nat) :=
  ∃ a b c e : Nat,
    a+b ≤ l.yes ∧ c+e ≤ l.no ∧ a+c ≤ r.yes ∧ b+e ≤ r.no ∧
    k = a+b+c+e ∧ d = b+c ∧ External.size l + External.size r ≤ n+k

/-- 左侧否的数目不小于右侧记录总数。先把右侧的否放进一致，右侧的是放进分歧。
    只有溢出部分需要左侧的是。 -/
theorem overlap_iff (n : Nat) (l r : External.Row) (k d : Nat)
    (large : External.size r ≤ l.no) :
    Overlap n l r k d ↔
      External.size l + External.size r ≤ n+k ∧ k ≤ External.size r ∧ d ≤ k ∧
      k ≤ d+l.yes+r.no ∧ d ≤ l.yes+r.yes := by
  unfold Overlap External.size at *
  constructor
  · rintro ⟨a,b,c,e,h⟩
    omega
  · intro h
    refine ⟨k-d-r.no,d-r.yes,min d r.yes,min (k-d) r.no,?_⟩
    omega

/-- 同一基线气虚判定把 1084 人切为两层。左右分别为表 11 医师与表 13 远期量表。
    同一人的基线读数不能在两个表中自行改换。 -/
def linked (x k d : Nat) :=
  x ≤ 1084 ∧ ∃ u v i j,
    Overlap x ⟨69,524⟩ ⟨109,123⟩ u i ∧
    Overlap (1084-x) ⟨64,391⟩ ⟨8,163⟩ v j ∧ u+v = k ∧ i+j = d

theorem linked_iff (x k d : Nat) :
    linked x k d ↔
      593 ≤ x ∧ x ≤ 629 ∧ 367 ≤ k ∧ k ≤ 403 ∧
      633 ≤ d+x ∧ k ≤ d+363 ∧ d ≤ 250 := by
  have a := fun u i => overlap_iff x ⟨69,524⟩ ⟨109,123⟩ u i (by decide)
  have b := fun v j => overlap_iff (1084-x) ⟨64,391⟩ ⟨8,163⟩ v j (by decide)
  simp only [linked,a,b,External.size]
  constructor
  · rintro ⟨_,u,v,i,j,h⟩
    omega
  · intro h
    let u := max (825-x) (k-171)
    refine ⟨by omega, u,k-u,min d 178,d-178,?_⟩
    unfold u
    omega

/-- 在可行的基线范围内，提高 x 只会放宽分歧下界。
    所以消去 x 时，只需额外资料许可的最大值，许可集本身不必是区间。 -/
private theorem project_baseline {P : Nat → Prop} {u : Nat}
    (ok : P u) (hi : u ≤ 629) (top : ∀ x, P x → x ≤ 629 → x ≤ u) (k d : Nat) :
    (∃ x, P x ∧ linked x k d) ↔ linked u k d := by
  refine ⟨?_,fun h => ⟨u,ok,h⟩⟩
  rintro ⟨x,h,e⟩
  rw [linked_iff] at e ⊢
  have := top x h e.2.1
  omega

theorem overlap_range (k d : Nat) :
    (∃ x, linked x k d) ↔ 367 ≤ k ∧ k ≤ 403 ∧ k ≤ d+363 ∧ d ≤ 250 := by
  have a := project_baseline (P := fun _ => True) trivial (Nat.le_refl 629) (fun _ _ h => h) k d
  simp only [true_and] at a
  rw [a, linked_iff]
  omega

theorem extra_baseline (k d : Nat) :
    (∃ x, 607 ≤ x ∧ x ≤ 611 ∧ linked x k d) ↔
      367 ≤ k ∧ k ≤ 403 ∧ 22 ≤ d ∧ k ≤ d+363 ∧ d ≤ 250 := by
  simp only [← and_assoc]
  rw [project_baseline (P := fun x => 607 ≤ x ∧ x ≤ 611) (u := 611)
    (by decide) (by decide) (fun _ h _ => h.2), linked_iff]
  omega

/-- 跨规程配对尚未公开。即使在全部可行配对中选择，保留首评仍要支付额外宽度。 -/
theorem linked_width {X A : Type} [DecidableEq A] (r : Validation.Rule X A)
    (s : List (X × A)) (x : Nat) (h : linked x s.length (Validation.disagreements r s)) :
    s.length + 4 ≤ Validation.width r s + Validation.misses r s ∧
    (x ≤ 611 → s.length + 22 ≤ Validation.width r s + Validation.misses r s) := by
  have := Validation.width_bound r s
  rw [linked_iff] at h
  omega

end Matched

section Shared
open Reliability

/-- 按共同总数计量。端点为固定的联合响应分布乘以该总数，允许两端相关。 -/
def blend (p q : Pair) (t : Rat) : Pair :=
  ⟨t*p.a+(1-t)*q.a, t*p.b+(1-t)*q.b, t*p.c+(1-t)*q.c, t*p.d+(1-t)*q.d⟩

def between (a b c : Pair) := ∃ t, unit t ∧ b = blend a c t

theorem sorted {x y z : Rat} (p q : Pair) (xy : x ≤ y) (yz : y ≤ z) :
    between (blend p q x) (blend p q y) (blend p q z) := by
  by_cases h : z = x
  · have : y = x := by grind
    exact ⟨1,by unfold unit; grind,by unfold blend; grind⟩
  let t := (z-y)/(z-x)
  have d : 0 < z-x := by grind
  have u : unit t := by
    have := Rat.div_lt_iff (a:=z-y) (c:=0) d
    have := Rat.lt_div_iff (a:=1) (b:=z-y) d
    unfold unit t
    grind
  have e : t*(z-x) = z-y := Rat.div_mul_cancel (by grind)
  have f : t*x+(1-t)*z = y := by grind
  refine ⟨t,u,?_⟩
  rw [← f]
  unfold blend
  grind

def common (a b c : Pair) :=
  ∃ p q x y z, unit x ∧ unit y ∧ unit z ∧
    a = blend p q x ∧ b = blend p q y ∧ c = blend p q z

theorem reverse {a b c : Pair} (h : between a b c) : between c b a := by
  obtain ⟨t,u,rfl⟩ := h
  exact ⟨1-t,by unfold unit at *; grind,by unfold blend; grind⟩

/-- 若有两个固定响应，三张表中有一张必在另两张之间。反向可以用实际端点。 -/
theorem common_iff (a b c : Pair) :
    common a b c ↔ between a b c ∨ between b a c ∨ between a c b := by
  constructor
  · rintro ⟨p,q,x,y,z,_,_,_,rfl,rfl,rfl⟩
    rcases (Rat.le_total : x ≤ y ∨ y ≤ x) with h|h
    · rcases (Rat.le_total : y ≤ z ∨ z ≤ y) with k|k
      · exact .inl (sorted p q h k)
      rcases (Rat.le_total : x ≤ z ∨ z ≤ x) with g|g
      · exact .inr (.inr (sorted p q g k))
      exact .inr (.inl (reverse (sorted p q g h)))
    · rcases (Rat.le_total : x ≤ z ∨ z ≤ x) with k|k
      · exact .inr (.inl (sorted p q h k))
      rcases (Rat.le_total : y ≤ z ∨ z ≤ y) with g|g
      · exact .inr (.inr (reverse (sorted p q g k)))
      exact .inl (reverse (sorted p q g h))
  · have l (p q : Pair) : p = blend p q 1 := by cases p; unfold blend; grind
    have r (p q : Pair) : q = blend p q 0 := by cases q; unfold blend; grind
    have u : unit 1 := by unfold unit; grind
    have v : unit 0 := by unfold unit; grind
    rintro (⟨t,h,e⟩|⟨t,h,e⟩|⟨t,h,e⟩)
    · exact ⟨a,c,1,t,0,u,h,v,l a c,e,r a c⟩
    · exact ⟨b,c,t,1,0,h,u,v,e,l b c,r b c⟩
    · exact ⟨a,b,1,0,t,u,v,h,l a b,r a b,e⟩

/-- “特禀”一行。其余两行直接用 Reliability.yin 和 Reliability.qi。 -/
def special : Pair := ⟨15,345,5,681⟩

def whole (z : Rat) := ∃ n : Nat, z = n

def completes (n : Nat) (r p : Pair) :=
  mass p = n ∧ r.a ≤ p.a ∧ r.b ≤ p.b ∧ r.c ≤ p.c ∧ r.d ≤ p.d ∧
  whole p.a ∧ whole p.b ∧ whole p.c ∧ whole p.d

def possible (n : Nat) :=
  ∃ a b c, completes n special a ∧ completes n yin b ∧ completes n qi c ∧ common a b c

theorem slot {x : Rat} (h : whole x) (l k : Nat) (hl : l ≤ x) (hu : x < (↑(l+k) : Rat)) :
    ∃ i : Fin k, x = (l : Rat) + i.val := by
  obtain ⟨n,rfl⟩ := h
  have := Rat.natCast_le_natCast.mp hl
  have := Rat.natCast_lt_natCast.mp hu
  exact ⟨⟨n-l,by omega⟩,by rw [← Rat.natCast_add]; exact Rat.natCast_inj.mpr (by simp; omega)⟩

theorem ceil_whole {x : Rat} (h : whole x) (l : Nat) (hl : l < x) : (↑(l+1) : Rat) ≤ x := by
  obtain ⟨n,rfl⟩ := h
  exact Rat.natCast_le_natCast.mpr (Rat.natCast_lt_natCast.mp hl)

theorem sum_whole {x y : Rat} (h : whole x) (g : whole y) : whole (x+y) := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,rfl⟩ := g
  exact ⟨n+m,(Rat.natCast_add n m).symm⟩

/-- 有限核对只涉及六个格或边际的剩余整数，均由下文的不等式强制。 -/
theorem residue :
    ∀ p : Fin 4, ∀ q : Fin 2, ∀ m : Fin 2, ∀ a : Fin 4, ∀ c : Fin 2, ∀ b : Fin 2,
      (38+m.val)*(179+c.val) + q.val*a.val +
      (62+c.val)*q.val + b.val*(111+p.val) ≠
      (62+c.val)*(111+p.val) + b.val*q.val +
      (38+m.val)*a.val + q.val*(179+c.val) := by
  decide +kernel

theorem no_integral_middle (p q m a c b t : Rat)
    (u : unit t) (hp : whole p) (hq : whole q) (hm : whole m)
    (ha : whole a) (hc : whole c) (hb : whole b)
    (pa : a+681 ≤ p) (qc : c+391 ≤ q)
    (la : 345 ≤ a) (lc : 524 ≤ c) (ub : b ≤ 463) (um : m ≤ 954)
    (s : m = t*p+(1-t)*q) (v : b = t*a+(1-t)*c) : False := by
  have h1 := Rat.mul_le_mul_of_nonneg_left la u.1
  have h2 := Rat.mul_le_mul_of_nonneg_left lc (show 0 ≤ 1-t by unfold unit at u; grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left (show 1026 ≤ p by grind) u.1
  have h4 := Rat.mul_le_mul_of_nonneg_left (show 915 ≤ q by grind)
    (show 0 ≤ 1-t by unfold unit at u; grind)
  have rangeT : 61 ≤ 179*t ∧ 111*t ≤ 39 := by grind
  have ep : p < 1030 := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_le_mul_of_nonneg_left (show 1030 ≤ p by grind) u.1
    grind
  have eq : q < 917 := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_le_mul_of_nonneg_left (show 917 ≤ q by grind)
      (show 0 ≤ 1-t by unfold unit at u; grind)
    grind
  have lm := ceil_whole hm 952 (by grind)
  have lb := ceil_whole hb 461 (by grind)
  obtain ⟨i,rfl⟩ := slot hp 1026 4 (by grind) (by exact ep)
  obtain ⟨j,rfl⟩ := slot hq 915 2 (by grind) (by exact eq)
  obtain ⟨k,rfl⟩ := slot hm 953 2 lm (by grind)
  obtain ⟨x,rfl⟩ := slot ha 345 4 la (by grind)
  obtain ⟨y,rfl⟩ := slot hc 524 2 lc (by grind)
  obtain ⟨z,rfl⟩ := slot hb 462 2 lb (by grind)
  apply residue i j k x y z
  apply Rat.natCast_inj.mp
  simp only [Rat.natCast_add, Rat.natCast_mul]
  grind


/-- 同一总数下，删去任何其他项目的限制也不能将这三张表补进同一直线。 -/
theorem insufficient_frame (n : Nat) (h : n ≤ 1181) : ¬ possible n := by
  rintro ⟨a,b,c,l,m,r,k⟩
  have hn : (↑n : Rat) ≤ 1181 := Rat.natCast_le_natCast.mpr h
  unfold completes mass at l m r
  unfold special at l
  unfold yin at m
  unfold qi at r
  have ba : 345 ≤ a.b := l.2.2.1
  have bc : 524 ≤ c.b := r.2.2.1
  have ub : b.b ≤ 463 ∧ b.b+b.d ≤ 954 := by grind
  have ua : a.b ≤ 480 := by grind
  have dc : c.d ≤ 524 := by grind
  have db : b.d ≤ 626 := by grind
  rcases (common_iff ..).mp k with ⟨t,u,g⟩|⟨t,u,g⟩|⟨t,u,g⟩
  · exact no_integral_middle (a.b+a.d) (c.b+c.d) (b.b+b.d) a.b c.b b.b t u
      (sum_whole l.2.2.2.2.2.2.1 l.2.2.2.2.2.2.2.2)
      (sum_whole r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2)
      (sum_whole m.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2)
      l.2.2.2.2.2.2.1 r.2.2.2.2.2.2.1 m.2.2.2.2.2.2.1
      (by grind) (by grind) ba bc ub.1 ub.2 (by rw [g]; unfold blend; grind) (by rw [g]; rfl)
  · have := Rat.mul_le_mul_of_nonneg_left db u.1
    have := Rat.mul_le_mul_of_nonneg_left dc (show 0 ≤ 1-t by unfold unit at u; grind)
    have da : 681 ≤ a.d := l.2.2.2.2.1
    rw [g] at da
    unfold blend at da
    unfold unit at u
    grind
  · have := Rat.mul_le_mul_of_nonneg_left ua u.1
    have := Rat.mul_le_mul_of_nonneg_left ub.1 (show 0 ≤ 1-t by unfold unit at u; grind)
    rw [g] at bc
    unfold blend at bc
    unfold unit at u
    grind

/-- 完整表取 1182 的整数见证，再在三表的“均否”格同时添加相同人数。 -/
theorem possible_frame (k : Nat) : possible (1182+k) := by
  have hk : (0 : Rat) ≤ k := Rat.natCast_nonneg
  refine ⟨⟨23,347,126,686+k⟩,⟨101,464,126,491+k⟩,⟨141,524,126,391+k⟩,?_,?_,?_,?_⟩
  · unfold completes mass special
    exact ⟨by grind,by grind,by grind,by grind,by grind,
      ⟨23,rfl⟩,⟨347,rfl⟩,⟨126,rfl⟩,⟨686+k,by grind⟩⟩
  · unfold completes mass yin
    exact ⟨by grind,by grind,by grind,by grind,by grind,
      ⟨101,rfl⟩,⟨464,rfl⟩,⟨126,rfl⟩,⟨491+k,by grind⟩⟩
  · unfold completes mass qi
    exact ⟨by grind,by grind,by grind,by grind,by grind,
      ⟨141,rfl⟩,⟨524,rfl⟩,⟨126,rfl⟩,⟨391+k,by grind⟩⟩
  · apply (common_iff ..).mpr
    left
    exact ⟨20/59,by unfold unit; grind,by unfold blend; grind⟩

theorem sharp_frame (n : Nat) : possible n ↔ 1182 ≤ n := by
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun hn => insufficient_frame n (by omega) h)
  · intro h
    rw [show n = 1182+(n-1182) by omega]
    exact possible_frame _


/-- 表 11 九项。检验把被邀者全部补齐后，九个题能否精确共用一个响应表。 -/
def nine : List Pair := [balanced,qi,⟨65,347,69,564⟩,yin,⟨82,350,107,507⟩,dampHeat,
  ⟨49,372,62,563⟩,⟨40,400,25,580⟩,special]

def identical (n d : Nat) :=
  ∃ p : Pair, (∀ r ∈ nine, completes n r p) ∧ p.b+p.c = d

theorem envelope (r : Pair) (hr : r ∈ nine) :
    r.a ≤ 101 ∧ r.b ≤ 524 ∧ r.c ≤ 126 ∧ r.d ≤ 813 := by
  simp [nine] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [balanced,qi,yin,dampHeat,special] <;> grind

theorem identical_iff (n d : Nat) :
    identical n d ↔ 650 ≤ d ∧ d + 914 ≤ n := by
  constructor
  · rintro ⟨p,all,h⟩
    have a := all yin (by simp [nine])
    have b := all qi (by simp [nine])
    have y := all balanced (by simp [nine])
    unfold completes mass yin at a
    unfold completes mass qi at b
    unfold completes mass balanced at y
    exact ⟨Rat.natCast_le_natCast.mp (by grind),Rat.natCast_le_natCast.mp (by grind)⟩
  · rintro ⟨lo,hi⟩
    have e : (↑(d-650) : Rat) + 650 = d := by
      rw [show (650 : Rat) = ↑(650 : Nat) by rfl,← Rat.natCast_add]
      exact Rat.natCast_inj.mpr (by omega)
    have g : (↑(n-d-914) : Rat) + 914 + d = n := by
      rw [show (914 : Rat) = ↑(914 : Nat) by rfl,← Rat.natCast_add,← Rat.natCast_add]
      exact Rat.natCast_inj.mpr (by omega)
    refine ⟨⟨101,524+(↑(d-650) : Rat),126,813+(↑(n-d-914) : Rat)⟩,?_,by grind⟩
    intro r hr
    have := envelope r hr
    have f : (0 : Rat) ≤ ↑(d-650) := Rat.natCast_nonneg
    have k : (0 : Rat) ≤ ↑(n-d-914) := Rat.natCast_nonneg
    unfold completes mass
    exact ⟨by grind,by grind,by grind,by grind,by grind,
      ⟨101,rfl⟩,⟨524+(d-650),by grind⟩,⟨126,rfl⟩,⟨813+(n-d-914),by grind⟩⟩

theorem invitation_range (d : Nat) :
    identical 2128 d ↔ 650 ≤ d ∧ d ≤ 1214 := by rw [identical_iff]; omega


end Shared

section Transport
open External

/-- 仅有首评与另一评定的判入人数 x、y，共 n 人。j 是共同判入人数。
    沿用体质分层的计数构造，第三类的专属证据数取零。 -/
theorem pairing_iff (n x y j : Nat) (hx : x ≤ n) (hy : y ≤ n) :
    Validation.joint n x y j ↔ Constitution.Possible n x y 0 j := by
  rw [Validation.joint_iff, Constitution.sharpBounds]
  omega

/-- 已知两个边际，补取一格能定位全表。两个边际都非退化时没有零补取方案。 -/
theorem no_new_reading (n x y : Nat) (hx : x ≤ n) (hy : y ≤ n) :
    (∀ j k, Validation.joint n x y j → Validation.joint n x y k → j = k) ↔
    x = 0 ∨ y = 0 ∨ x = n ∨ y = n := by
  simp only [pairing_iff n x y _ hx hy]
  rw [Constitution.identifiable n x y 0 hx (Nat.zero_le _) hy]
  omega

def rows (n x y j : Nat) : List Row := [⟨j,x-j⟩,⟨y-j,n+j-(x+y)⟩]

def policy (n x y j : Nat) (a b : Answer) : Plan (rows n x y j) :=
  .next a (.next b .empty)

/-- 在所有相容表上都要保持同一套答案，不能看到目标地的配对后再选规则。 -/
def uniform (n x y B E : Nat) :=
  ∃ a b, ∀ j, Validation.joint n x y j →
    budget (policy n x y j a b) ≤ B ∧ errors (policy n x y j a b) ≤ E

def broadest (n x B : Nat) :=
  if n ≤ B then n else max (if x ≤ B then x else 0) (if n-x ≤ B then n-x else 0)

def minimax (n x y B : Nat) := min (min y (n-y)) (n-broadest n x B)

/-- 每个固定答案组合的漏报数随交集格单调或恒定，所以只需在两个端点验算。 -/
theorem endpoints (n x y B E : Nat) (hx : x ≤ n) (hy : y ≤ n) (a b : Answer) :
    (∀ j, Validation.joint n x y j →
      budget (policy n x y j a b) ≤ B ∧ errors (policy n x y j a b) ≤ E) ↔
    (budget (policy n x y (min x y) a b) ≤ B ∧
      errors (policy n x y (min x y) a b) ≤ E ∧
      errors (policy n x y (x+y-n) a b) ≤ E) := by
  constructor
  · intro h
    have l := h (x+y-n) ((Validation.joint_iff ..).mpr (by omega))
    have r := h (min x y) ((Validation.joint_iff ..).mpr (by omega))
    exact ⟨r.1,r.2,l.2⟩
  · intro h j hj
    rw [Validation.joint_iff] at hj
    cases a <;> cases b <;> simp only [policy,budget,errors,extra,lost,size] at h ⊢ <;> omega

/-- 边际迁移的精确最坏代价。达到上界时，只在未报全的行用同一个多数答案。 -/
theorem minimax_iff (n x y B E : Nat) (hx : x ≤ n) (hy : y ≤ n) :
    uniform n x y B E ↔ minimax n x y B ≤ E := by
  unfold uniform
  simp only [endpoints n x y B E hx hy]
  constructor
  · rintro ⟨a,b,h⟩
    have bounds : broadest n x B ≤ n ∧ (x ≤ B → x ≤ broadest n x B) ∧
        (n-x ≤ B → n-x ≤ broadest n x B) ∧ (n ≤ B → broadest n x B = n) := by
      unfold broadest
      (repeat' split) <;> omega
    unfold minimax
    cases a <;> cases b <;> simp only [policy,budget,errors,extra,lost,size] at h <;> omega
  · intro h
    unfold minimax at h
    by_cases t : n ≤ B
    · exact ⟨.both,.both,by simp only [policy,budget,errors,extra,lost,size]; omega⟩
    by_cases s : y ≤ E
    · exact ⟨.no,.no,by simp only [policy,budget,errors,extra,lost]; omega⟩
    by_cases w : n-y ≤ E
    · exact ⟨.yes,.yes,by simp only [policy,budget,errors,extra,lost]; omega⟩
    have alt : (x ≤ B ∧ n-x ≤ E) ∨ (n-x ≤ B ∧ x ≤ E) := by
      unfold broadest at h
      (repeat' split at h) <;> omega
    rcases alt with z|z
    · exact ⟨.both,.no,by simp only [policy,budget,errors,extra,lost,size]; omega⟩
    · exact ⟨.no,.both,by simp only [policy,budget,errors,extra,lost,size]; omega⟩

/-- 若有重建后的完整表，样本内最优值不会大于迁移保证值。
    反向可严格失败。 -/
theorem information_order {n x y j B : Nat} (hx : x ≤ n) (hy : y ≤ n)
    (h : Validation.joint n x y j) : optimum (rows n x y j) B ≤ minimax n x y B := by
  obtain ⟨a,b,g⟩ := (minimax_iff n x y B _ hx hy).mpr (Nat.le_refl _)
  exact (feasible_iff ..).mp ⟨policy n x y j a b,g j h⟩

theorem actual_gap :
    rows 1048 593 133 69 = hongKong ∧ optimum hongKong 593 = 64 ∧
      uniform 1048 593 133 593 133 ∧ ¬ uniform 1048 593 133 593 132 := by
  simp only [minimax_iff 1048 593 133 593 _ (by decide) (by decide)]
  exact ⟨rfl,questionnaire_limits.2.2.1,by decide,by decide⟩

/-- 在同一批重叠人员内，X 是基线，Y 为医师，Z 为随访。先补齐同一人群的
    三张两两交叉表，已知三项同见数 t 后，X 为是这一层的分歧数由式中给出。 -/
def conditional (s : Marginal.Totals) (t e : Int) :=
  ∃ d, Marginal.Fits s t d ∧ e = 2*d-s.cl-s.cn

theorem one_more (s : Marginal.Totals) (t e : Int) :
    conditional s t e ↔
    Marginal.low s ≤ t ∧ t ≤ Marginal.high s ∧ e = s.cl+s.cn-2*t := by
  simp only [conditional,Marginal.reconstruct]
  constructor
  · rintro ⟨d,h⟩
    omega
  · intro h
    exact ⟨s.cl+s.cn-t,by omega⟩

theorem remaining_ambiguity (s : Marginal.Totals) (h : Marginal.low s ≤ Marginal.high s) :
    (∀ t u e f, conditional s t e → conditional s u f → e = f) ↔
      Marginal.low s = Marginal.high s := by
  simp only [one_more]
  constructor
  · intro g
    have := g (Marginal.low s) (Marginal.high s)
      (s.cl+s.cn-2*Marginal.low s) (s.cl+s.cn-2*Marginal.high s) (by omega) (by omega)
    omega
  · intros
    omega

/-- 同样的两两表并不保证按基线分层的分歧相同，沿用边际模块的两份抽象反例。 -/
theorem stratified_twins :
    let s : Marginal.Totals := ⟨4,2,2,2,1,1,1⟩
    conditional s 0 2 ∧ conditional s 1 0 := by
  simp only [conditional, Marginal.matchesTwins]
  exact ⟨⟨2,by decide⟩,⟨1,by decide⟩⟩


end Transport

section Fixed
open Reliability

/-- 首评 X 保持原答。只假设另一评定在给定 X 后的条件概率跨群不变。
    a、b 为新组首评两行的质量，不要求与原组行边际成比例。 -/
def forward (f : Channel) (a b : Rat) := binary ⟨1,0⟩ f a b

theorem forward_laws (f : Channel) (a b : Rat) :
    (forward f a b).a = f.yes*a ∧ (forward f a b).c = f.no*b ∧
    y (forward f a b) = f.yes*a+f.no*b ∧
    det (forward f a b) = slope f * a*b := by
  unfold forward binary
  rw [factor]
  unfold y right left slope det
  grind

def calibration (p : Pair) : Channel := ⟨p.a/(p.a+p.b), p.c/(p.c+p.d)⟩

theorem calibrated (p : Pair) (u : p.a+p.b ≠ 0) (v : p.c+p.d ≠ 0) (f : Channel) :
    forward f (p.a+p.b) (p.c+p.d) = p ↔ f = calibration p := by
  constructor
  · intro h
    have l := forward_laws f (p.a+p.b) (p.c+p.d)
    rw [h] at l
    have e := Rat.mul_div_cancel (a := f.yes) u
    have g := Rat.mul_div_cancel (a := f.no) v
    rw [← l.1] at e
    rw [← l.2.1] at g
    cases f
    unfold calibration
    grind
  · rintro rfl
    have := Rat.div_mul_cancel (a := p.a) u
    have := Rat.div_mul_cancel (a := p.c) v
    cases p
    unfold forward binary calibration right left
    grind

/-- 目标组规定首评两行人数且条件律不变时，只有这一张目标分布。
    将概率代回后仍须核查其是否符合目标组的实测资料。 -/
theorem transport_iff (p q : Pair) (u : p.a+p.b ≠ 0) (v : p.c+p.d ≠ 0)
    (a b : Rat) (ok : valid (calibration p)) :
    (∃ f, valid f ∧ forward f (p.a+p.b) (p.c+p.d) = p ∧ forward f a b = q) ↔
    forward (calibration p) a b = q := by
  simp only [calibrated p u v]
  exact ⟨fun ⟨_,_,e,h⟩ => e ▸ h,fun h => ⟨_,ok,rfl,h⟩⟩

theorem observed_channel :
    valid (calibration qi) ∧ calibration qi = ⟨69/593,64/455⟩ ∧
      forward (calibration qi) 593 455 = qi ∧
      (∀ a b, y (forward (calibration qi) a b) = 69/593*a+64/455*b) := by
  refine ⟨by unfold valid unit calibration qi; grind,by unfold calibration qi; grind,
    ?_,?_⟩
  · rw [show (593 : Rat) = qi.a+qi.b by unfold qi; grind,
      show (455 : Rat) = qi.c+qi.d by unfold qi; grind]
    exact (calibrated qi (by unfold qi; grind) (by unfold qi; grind) _).mpr rfl
  intro a b
  rw [(forward_laws ..).2.2.1]
  unfold calibration qi
  grind

theorem unsupported_row :
    let f : Channel := ⟨0,0⟩
    let g : Channel := ⟨1,0⟩
    valid f ∧ valid g ∧ forward f 0 1 = forward g 0 1 ∧
      (forward f 1 1).a ≠ (forward g 1 1).a := by
  simp only [valid,unit,forward,binary,left,right]
  grind

end Fixed

end MedicalHarness.Unified.Protocol
