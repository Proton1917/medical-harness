import MedicalHarness.Global.Books.BC
import MedicalHarness.Unified.External

/-! 毒性记载、一定期间的事件人数和反事实归因。先核同一主体的记载，
    再给报告和边际数所允许的全部结果。最后单独复算一份公开系统综述的表。 -/
namespace MedicalHarness.Unified.Safety

open MedicalHarness.Global.Books MedicalHarness.Studies MedicalHarness.Studies.BCCore

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- 仍按本经主药和同条其他主体分读。未记、明否和有毒均有实例。 -/
theorem recorded_examples :
    BC.evidence 3 = some false ∧ BC.evidence 28 = none ∧
    BC.evidence 53 = some false ∧ BC.marks 53 = [] ∧
    BC.evidence 128 = some false ∧ BC.evidence 214 = some false ∧
    BC.evidence 215 = some true ∧ BC.marks 215 = [false] ∧
    BC.evidence 230 = some true ∧ BC.marks 230 = [false] ∧
    BC.evidence 247 = some false ∧ BC.evidence 306 = some true := by decide

/-- 沿用旧检验可共存的同名和同条开关。对久服功效不另加许可。 -/
def Book (v : Nat → Bool) (p : Nat → String → Prop) (m : Claim → Prop) :=
  BC.Joint (fun s => s ∉ BC.rejected) v ∧
  BC.SameEntry (fun i => i ≠ 215 ∧ i ≠ 230) v ∧
  BC.LongTheory (fun q => q ∉ BC.longClaims) p ∧ Fits BC346.allRows m

theorem book_witness : ∃ v p m, Book v p m :=
  (BC.joint_iff _ _ _).mpr ⟨fun _ h f => f h,
    ⟨fun h => h.1 rfl, fun h => h.2 rfl⟩, fun _ h f => f h⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- 原分项里“令人煩”和主药“無毒”同在。所述反应不自动成为现代不良事件。 -/
theorem millet (m : Claim → Prop) (fit : Fits BC346.allRows m) :
    m ⟨214,.main,"黍米",.toxicity,"","","無毒"⟩ ∧
    m ⟨214,.main,"黍米",.effect,"","令人","煩"⟩ :=
  ⟨entails BC346.allRows _ (by decide) m fit, entails BC346.allRows _ (by decide) m fit⟩

/-! ## 从报告到发生人数

    固定同一种暴露、同一人群和随访窗，逐人按是否至少发生一次同一结局计。
    n 为在险人数，r 为报告数，f 为冗余或不合格报告的上限，
    u 为未进入有效报告的事件人数上限，z 为已核无事件人数的下限。 -/
structure Register where
  n : Nat
  r : Nat
  f : Nat
  u : Nat
  z : Nat

def Possible (s : Register) (k : Nat) :=
  ∃ hit extra missed clear : Nat,
    hit + extra = s.r ∧ extra ≤ s.f ∧ missed ≤ s.u ∧ s.z ≤ clear ∧
    hit + missed = k ∧ hit + missed + clear = s.n

def lo (s : Register) := s.r - s.f
def hi (s : Register) := min (s.n - s.z) (s.r + s.u)

/-- 每个整数点均可构造，且明确排除无事件人数已经超过总数的情况。 -/
theorem count_iff (s : Register) (k : Nat) :
    Possible s k ↔ s.z ≤ s.n ∧ lo s ≤ k ∧ k ≤ hi s := by
  -- 漏报可补入，冗余可扣除。只剩在险总数和已核无事件下界另作限制。
  have net := Core.restrict (Validation.correction s.r s.u (min s.r s.f) (s.r+s.u))
    (fun t => t+s.z ≤ s.n) k
  simp only [Prod.exists] at net
  unfold lo hi
  constructor
  · rintro ⟨hit,extra,missed,clear,h⟩
    have := net.mpr ⟨missed,extra,by omega⟩
    omega
  · intro h
    obtain ⟨missed,extra,g⟩ := net.mp (by omega)
    exact ⟨s.r-extra,extra,missed,s.n-k,by omega⟩

theorem feasible_iff (s : Register) :
    (∃ k, Possible s k) ↔ s.z ≤ s.n ∧ lo s ≤ hi s := by
  simp only [count_iff]
  exact ⟨by rintro ⟨k,h⟩; omega, fun h => ⟨lo s, by omega⟩⟩

/-- 在非空条件下，是否超过事先给定的人数界，恰可由两个端点判定。 -/
theorem threshold (s : Register) (ok : ∃ k, Possible s k) (t : Nat) :
    ((∀ k, Possible s k → k ≤ t) ↔ hi s ≤ t) ∧
    ((∀ k, Possible s k → t < k) ↔ t < lo s) := by
  have h := (feasible_iff s).mp ok
  simp only [count_iff]
  exact ⟨⟨fun a => a (hi s) (by omega),by intros; omega⟩,
    ⟨fun a => a (lo s) (by omega),by intros; omega⟩⟩

/-- 完整核实后可恢复人数。 -/
theorem complete (n r k : Nat) :
    Possible ⟨n,r,0,0,0⟩ k ↔ r ≤ n ∧ k = r := by
  rw [count_iff]
  simp only [lo, hi]
  omega

/-- 即使所有现有报告都有效，只要允许漏报一人，就有两种可能。 -/
theorem underreporting (n r : Nat) (h : r < n) :
    Possible ⟨n,r,0,1,0⟩ r ∧ Possible ⟨n,r,0,1,0⟩ (r+1) := by
  simp only [count_iff, lo, hi]
  omega

/-- 同一套原文、全部补值和同样的附加资料保留不变。
    若允许冗余和漏报均不受进一步限制，所有事件人数均有解。 -/
theorem full_range (n r k : Nat) :
    (∃ v p m, Book v p m ∧ Possible ⟨n,r,r,n,0⟩ k) ↔ k ≤ n := by
  obtain ⟨v,p,m,fit⟩ := book_witness
  simp only [count_iff, lo, hi]
  exact ⟨by rintro ⟨_,_,_,_,h⟩; omega,fun h => ⟨v,p,m,fit,by omega⟩⟩

/-- 第三条明记无毒。哪怕知道本经全部判断和在险总数、确定没有收到报告、
    只容一例漏报，也没有适用于全部相容模型的零事件判据。 -/
theorem no_zero_decoder {A : Type} (extra : A) (n : Nat) (hn : 0 < n) :
    ¬ ∃ f : (Nat → Bool) → (Nat → String → Prop) → (Claim → Prop) →
        A → Register → Prop, ∀ v p m, Book v p m → v 3 = false →
        ∀ k, Possible ⟨n,0,0,1,0⟩ k → (f v p m extra ⟨n,0,0,1,0⟩ ↔ k = 0) := by
  obtain ⟨v,p,m,fit⟩ := book_witness
  have mark := fit.1.1 3
  simp [BC.Accepts, recorded_examples.1] at mark
  rintro ⟨f,h⟩
  let s : Register := ⟨n,0,0,1,0⟩
  obtain ⟨none,one⟩ := underreporting n 0 hn
  exact External.mixed_obstruction (fun _ : {k // Possible s k} => s)
    (fun k => k.val = 0) s ⟨⟨0,none⟩,rfl,rfl⟩ ⟨⟨1,one⟩,rfl,Nat.one_ne_zero⟩
    ⟨f v p m extra, fun k => h v p m fit mark _ k.property⟩

/-- 分母未知时，固定正数份完整有效报告，发生比例可为一，
    也可严格小于任意给定的单位分数。 -/
theorem unknown_denominator (r d : Nat) (hr : 0 < r) (hd : 0 < d) :
    Possible ⟨r,r,0,0,0⟩ r ∧
    ∃ n, 0 < n ∧ Possible ⟨n,r,0,0,0⟩ r ∧ r*d < n := by
  refine ⟨(complete _ _ _).mpr ⟨Nat.le_refl _,rfl⟩,r*d+r,by omega,?_,by omega⟩
  have a := Nat.mul_le_mul_left r hd
  rw [complete]
  omega

/-! ## 从边际人数到反事实归因

    同一目标人群有两列潜在结局。k 为暴露列有事件人数，c 为对照列有事件人数，
    h 为仅暴露列有事件的人数。这里没有假设两列可以逐人同时测得。 -/
/-- 复用四格人数表，以是否有不良事件为阳性，交换列次后末参是仅暴露列阳性数。 -/
abbrev Coupled (n k c h : Nat) := Validation.margins n c k h

theorem coupling_iff (n k c h : Nat) :
    Coupled n k c h ↔ k - c ≤ h ∧ h ≤ min k (n-c) ∧ c ≤ n := by
  rw [Coupled, Validation.harm_iff]
  omega

/-- 同时考虑报告误差和未知配对。先取最小可行暴露人数，再恢复两列配对。 -/
theorem attributable_iff (s : Register) (c h : Nat) :
    (∃ k, Possible s k ∧ Coupled s.n k c h) ↔
      (∃ k, Possible s k) ∧ c ≤ s.n ∧ lo s - c ≤ h ∧ h ≤ min (hi s) (s.n-c) := by
  rw [feasible_iff]
  simp only [count_iff, coupling_iff]
  exact ⟨by rintro ⟨k,a⟩; omega,fun a => ⟨max (lo s) h,by omega⟩⟩

/-- 换成按基原、部位、制本或途径分层的问题。此时第二列标示非目标层，
    两列都是事实。m 为在险者中实际属于目标层的人数，j 为该层事件人数。 -/
theorem subgroup_iff (s : Register) (m j : Nat) (hm : m ≤ s.n) :
    (∃ k rest, Possible s k ∧ j ≤ m ∧ rest ≤ s.n-m ∧ j+rest = k) ↔
      (∃ k, Possible s k) ∧ lo s - (s.n-m) ≤ j ∧ j ≤ min (hi s) m := by
  have cast : (∃ k rest, Possible s k ∧ j ≤ m ∧ rest ≤ s.n-m ∧ j+rest = k) ↔
      (∃ k, Possible s k ∧ Coupled s.n k (s.n-m) j) := by
    simp only [coupling_iff]
    constructor
    · rintro ⟨k,rest,p,h⟩
      exact ⟨k,p,by omega⟩
    · rintro ⟨k,p,h⟩
      exact ⟨k,k-j,p,by omega⟩
  rw [cast, attributable_iff, Nat.sub_sub_self hm]
  simp

theorem subgroup_counterexample :
    ∀ j : Nat, (∃ k rest, Possible ⟨2,1,0,0,0⟩ k ∧ j ≤ 1 ∧ rest ≤ 2-1 ∧ j+rest = k)
      ↔ j = 0 ∨ j = 1 := by
  intro j
  rw [subgroup_iff _ _ _ (by decide), feasible_iff]
  simp only [lo,hi]
  omega

/-- 已知真实边际数后，配对仍能移动的整数步数。 -/
theorem width (n k c : Nat) (hk : k ≤ n) (hc : c ≤ n) :
    min k (n-c) - (k-c) = min (min k c) (min (n-k) (n-c)) := by omega

theorem unique_attribution (n k c : Nat) (hk : k ≤ n) (hc : c ≤ n) :
    (∀ a b, Coupled n k c a → Coupled n k c b → a = b) ↔
      k = 0 ∨ c = 0 ∨ k = n ∨ c = n := by
  constructor
  · intro eq
    apply Classical.byContradiction
    intro h
    have p := Validation.harm_ambiguous n c k (by omega) (by omega) (by omega) (by omega)
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (eq _ _ p.1 p.2)
  · simp only [coupling_iff]
    intros
    omega

theorem paired_counterexample :
    Possible ⟨2,1,0,0,0⟩ 1 ∧ Coupled 2 1 1 0 ∧ Coupled 2 1 1 1 := by
  exact ⟨(complete ..).mpr (by decide),Validation.harm_ambiguous 2 1 1
    (by decide) (by decide) (by decide) (by decide)⟩

/-! ## Lee 等，2021，表 1 与不良事件正文

    用整数表示有理数，不作浮点计算。Near q x a 允许 x/q 显示为整数 a，
    两端半格一并放宽。差值均按每千人。 -/
def near (q x a : Int) := (2*a-1)*q ≤ 2*x ∧ 2*x ≤ (2*a+1)*q

def arms : List (Nat × Nat) :=
  [(30,30),(37,27),(24,23),(19,9),(30,30),(35,34),(45,45)]

theorem denominators :
    arms.length = 7 ∧ (arms.map Prod.fst).sum = 220 ∧
    (arms.map Prod.snd).sum = 198 ∧ (arms.map fun a => a.1+a.2).sum = 418 := by decide

/-- 相对风险 1.45 允许两位小数的舍入误差。若增量按同一基线换算，
    则 100 倍的增量和基线之比必须落入 45 的显示格。 -/
theorem incompatible_text (q b d : Int) (pos : 0 < q) :
    ¬ (near q b 45 ∧ near b (100*d) 45 ∧ near q d 39) := by
  unfold near
  omega

theorem each_needed :
    (near 8600 (100*3870) 45 ∧ near 100 3870 39) ∧
    (near 100 4500 45 ∧ near 100 3900 39) ∧
    (near 100 4500 45 ∧ near 4500 (100*2025) 45) := by
  unfold near
  decide

/-- 仅凭显示的点估计和差值，允许两项舍入，给出基线的必要区间。 -/
theorem baseline_band (q b d : Int) (rel : near b (100*d) 45) (abs : near q d 39) :
    7700*q ≤ 91*b ∧ 89*b ≤ 7900*q := by
  unfold near at *
  omega

/-- 若基线用 198 个对照位置直接相除，必要区间只容许 17。
    正文的 45 则只能来自 9。两个分子是条件反推。 -/
theorem conditional_numerators (k : Int) :
    ((7700*198 ≤ 91*(1000*k) ∧ 89*(1000*k) ≤ 7900*198) ↔ k = 17) ∧
    (near 198 (1000*k) 45 ↔ k = 9) := by
  unfold near
  omega

/-- 暂把表列 RR 和区间端点当作精确数，按同一基线投影三项绝对差。 -/
def projected (q b : Int) :=
  near (100*q) (45*b) 39 ∧ near (100*q) (31*b) 27 ∧ near (100*q) (203*b) 174

theorem forced_display (q b : Int) (pos : 0 < q) (h : projected q b) :
    171*q < 2*b ∧ 2*b < 173*q := by
  unfold projected near at h
  omega

theorem coherent_table :
    near 198 17000 86 ∧ projected 198 17000 ∧
    ¬ projected 1 86 ∧ near 100 (203*86) 175 ∧
    near 19800 (45*9000) 20 ∧ near 19800 (31*9000) 14 ∧ near 19800 (203*9000) 92 ∧
    near 100 (45*19) 9 ∧ near 100 (31*19) 6 ∧ near 100 (203*19) 39 := by
  unfold projected near
  decide

/-- 临床重要差异按综述自定每千 50。只检验上端换算，不宣称基线可转用。 -/
theorem different_baselines (q b d : Int) (pos : 0 < q) (top : near b (100*d) 203) :
    (near q b 86 → 50*q < d) ∧ (near q b 19 → d < 50*q) := by
  unfold near at *
  omega

end MedicalHarness.Unified.Safety
