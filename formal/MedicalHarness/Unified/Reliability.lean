import MedicalHarness.Unified.Core

/-! 两端只看各自输入的随机换码。用有理数核验有限表与非负条件。
    数据来自 Wong 等（2013）表 11。行列分别为量表和医师，是排在否之前。 -/
namespace MedicalHarness.Unified.Reliability

structure Pair where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def qi : Pair := ⟨69,524,64,391⟩
def balanced : Pair := ⟨34,170,28,813⟩
def yin : Pair := ⟨101,328,126,491⟩
def dampHeat : Pair := ⟨45,362,60,581⟩

def det (p : Pair) := p.a * p.d - p.b * p.c

/-- 两个输入各自转成阳性读数的概率。 -/
structure Channel where
  yes : Rat
  no : Rat

def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1

def valid (f : Channel) := unit f.yes ∧ unit f.no

def slope (f : Channel) := f.yes - f.no

def left (f : Channel) (p : Pair) : Pair :=
  ⟨f.yes * p.a + f.no * p.c, f.yes * p.b + f.no * p.d,
   (1-f.yes) * p.a + (1-f.no) * p.c, (1-f.yes) * p.b + (1-f.no) * p.d⟩

/-- 交换两端后即可复用同一换码，完成后恢复原来的行列次序。 -/
abbrev transpose (p : Pair) : Pair := ⟨p.a,p.c,p.b,p.d⟩

def right (g : Channel) (p : Pair) : Pair := transpose (left g (transpose p))

theorem factor (p : Pair) (f g : Channel) :
    det (right g (left f p)) = slope f * slope g * det p := by
  have tr (q : Pair) : det (transpose q) = det q := by unfold det transpose; grind
  have l (h : Channel) (q : Pair) : det (left h q) = slope h * det q := by
    unfold det left slope; grind
  rw [right, tr, l, tr, l]
  grind

/-- 边际与行列式在总量为一时唯一确定四个格。 -/
def mass (p : Pair) := p.a + p.b + p.c + p.d
def x (p : Pair) := p.a + p.b
def y (p : Pair) := p.a + p.c

theorem recover (p q : Pair) (hp : mass p = 1) (hq : mass q = 1) :
    p = q ↔ x p = x q ∧ y p = y q ∧ det p = det q := by
  constructor
  · rintro rfl; simp
  · have eq (r : Pair) (h : mass r = 1) : r.a = det r + x r * y r := by
      calc
        _ = r.a * mass r := by rw [h]; grind
        _ = _ := by unfold mass det x y; grind
    rintro ⟨hx,hy,hd⟩
    have ha := eq p hp
    rw [hx, hy, hd, ← eq q hq] at ha
    cases p; cases q
    unfold mass x y at *
    grind

def allowed (old new s : Rat) :=
  unit (new - s * old) ∧ unit (new - s * old + s)

/-- 固定一端的新旧边际，消去两个条件概率。每个保留下来的斜率都有合法的通道。 -/
theorem channel_slopes (old new : Rat) :
    Global.ExactProjection (allowed old new)
      (fun f => valid f ∧ f.no + slope f * old = new) slope := by
  apply Core.projection
  · rintro f ⟨hf,rfl⟩
    unfold allowed valid unit slope at *
    grind
  · rintro s ⟨a,b⟩
    exact ⟨⟨new-s*old+s,new-s*old⟩,⟨⟨b,a⟩,by unfold slope; grind⟩,by unfold slope; grind⟩

def moves (p q : Pair) :=
  ∃ f g, valid f ∧ valid g ∧ right g (left f p) = q

theorem margins (p : Pair) (hp : mass p = 1) (f g : Channel) :
    mass (right g (left f p)) = 1 ∧
    x (right g (left f p)) = f.no + slope f * x p ∧
    y (right g (left f p)) = g.no + slope g * y p := by
  have a : mass (right g (left f p)) = mass p := by unfold mass right left; grind
  have b : x (right g (left f p)) = f.no * mass p + slope f * x p := by
    unfold x right left mass slope; grind
  have c : y (right g (left f p)) = g.no * mass p + slope g * y p := by
    unfold y right left mass slope; grind
  rw [a,b,c,hp]
  grind

/-- 任意规模含退化边际的归一化二元表。已知两斜率即可唯一重建两个通道。 -/
theorem moves_iff (p q : Pair) (hp : mass p = 1) (hq : mass q = 1) :
    moves p q ↔ ∃ s t, allowed (x p) (x q) s ∧ allowed (y p) (y q) t ∧
      det q = s * t * det p := by
  have l := channel_slopes (x p) (x q)
  have r := channel_slopes (y p) (y q)
  constructor
  · rintro ⟨f,g,hf,hg,rfl⟩
    obtain ⟨_, hx, hy⟩ := margins p hp f g
    exact ⟨_,_,(l _).mpr ⟨f,⟨hf,hx.symm⟩,rfl⟩,(r _).mpr ⟨g,⟨hg,hy.symm⟩,rfl⟩,
      factor p f g⟩
  · rintro ⟨s,t,hs,ht,hd⟩
    obtain ⟨f,⟨hf,fx⟩,rfl⟩ := (l s).mp hs
    obtain ⟨g,⟨hg,gy⟩,rfl⟩ := (r t).mp ht
    obtain ⟨hm,hx,hy⟩ := margins p hp f g
    exact ⟨f,g,hf,hg,(recover _ q hm hq).mpr
      ⟨hx.trans fx,hy.trans gy,(factor p f g).trans hd.symm⟩⟩

/-- 共享两个固定通道时，共同二元状态的发生率可以逐问题改变。 -/
def binary (f g : Channel) (a b : Rat) := right g (left f ⟨a,0,0,b⟩)

theorem sign_obstruction (f g : Channel) (a b c d : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ det (binary f g a b) * det (binary f g c d) := by
  let k := slope f * slope g
  have sq : 0 ≤ k*k := by
    rcases (Rat.le_total : 0 ≤ k ∨ k ≤ 0) with h|h
    · exact Rat.mul_nonneg h h
    · have hv : 0 ≤ -k := by grind
      have := Rat.mul_nonneg hv hv
      grind
  have hh := Rat.mul_nonneg sq (Rat.mul_nonneg (Rat.mul_nonneg ha hb) (Rat.mul_nonneg hc hd))
  unfold binary
  rw [factor, factor]
  unfold det
  unfold k at hh
  grind

theorem binary_refuted :
    ¬∃ f g a b c d, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      binary f g a b = balanced ∧ binary f g c d = qi := by
  rintro ⟨f,g,a,b,c,d,ha,hb,hc,hd,u,v⟩
  have h := sign_obstruction f g a b c d ha hb hc hd
  rw [u,v] at h
  exact (by unfold det balanced qi; grind : ¬ 0 ≤ det balanced * det qi) h


/-- 把问题编号放一侧，量表与医师的联合结果放另一侧。取四行。 -/
def minor (p q r s : Pair) : Rat :=
  (p.a*q.b-p.b*q.a)*(r.c*s.d-r.d*s.c) -
  (p.a*q.c-p.c*q.a)*(r.b*s.d-r.d*s.b) +
  (p.a*q.d-p.d*q.a)*(r.b*s.c-r.c*s.b) +
  (p.b*q.c-p.c*q.b)*(r.a*s.d-r.d*s.a) -
  (p.b*q.d-p.d*q.b)*(r.a*s.c-r.c*s.a) +
  (p.c*q.d-p.d*q.c)*(r.a*s.b-r.b*s.a)

/-- 三个固定响应表，允许任意有理系数，比只准非负混合更宽。 -/
structure Weights where
  i : Rat
  j : Rat
  k : Rat

def mix (u v w : Pair) (t : Weights) : Pair :=
  ⟨t.i*u.a + t.j*v.a + t.k*w.a, t.i*u.b + t.j*v.b + t.k*w.b,
   t.i*u.c + t.j*v.c + t.k*w.c, t.i*u.d + t.j*v.d + t.k*w.d⟩

theorem expand0 (u v w q r s : Pair) (t : Weights) :
    minor (mix u v w t) q r s =
      t.i * minor u q r s + t.j * minor v q r s + t.k * minor w q r s := by
  unfold minor mix
  grind

theorem expand1 (u v w p r s : Pair) (t : Weights) :
    minor p (mix u v w t) r s =
      t.i * minor p u r s + t.j * minor p v r s + t.k * minor p w r s := by
  unfold minor mix
  grind

theorem expand2 (u v w p q s : Pair) (t : Weights) :
    minor p q (mix u v w t) s =
      t.i * minor p q u s + t.j * minor p q v s + t.k * minor p q w s := by
  unfold minor mix
  grind

theorem expand3 (u v w p q r : Pair) (t : Weights) :
    minor p q r (mix u v w t) =
      t.i * minor p q r u + t.j * minor p q r v + t.k * minor p q r w := by
  unfold minor mix
  grind

theorem repeat01 (p r s : Pair) : minor p p r s = 0 := by
  unfold minor
  grind

theorem repeat02 (p q s : Pair) : minor p q p s = 0 := by
  unfold minor
  grind

theorem repeat03 (p q r : Pair) : minor p q r p = 0 := by
  unfold minor
  grind

theorem repeat12 (p q s : Pair) : minor p q q s = 0 := by
  unfold minor
  grind

theorem repeat13 (p q r : Pair) : minor p q r q = 0 := by
  unfold minor
  grind

theorem repeat23 (p q r : Pair) : minor p q r r = 0 := by
  unfold minor
  grind


theorem rank_bound (u v w : Pair) (a b c d : Weights) :
    minor (mix u v w a) (mix u v w b) (mix u v w c) (mix u v w d) = 0 := by
  simp only [expand0, expand1, expand2, expand3, repeat01, repeat02, repeat03,
    repeat12, repeat13, repeat23, Rat.mul_zero, Rat.add_zero]

theorem four_rows : minor balanced qi yin dampHeat = 478849908 := by
  unfold minor balanced qi yin dampHeat
  grind

theorem three_refuted :
    ¬∃ u v w a b c d, mix u v w a = balanced ∧ mix u v w b = qi ∧
      mix u v w c = yin ∧ mix u v w d = dampHeat := by
  rintro ⟨u,v,w,a,b,c,d,e,f,g,h⟩
  have := rank_bound u v w a b c d
  rw [e,f,g,h,four_rows] at this
  grind


/-- 反算混合权重用的通道可以有负数，实际生成观测的通道仍须非负。 -/
def inverse (g f : Channel) :=
  f.yes * g.yes + f.no * (1-g.yes) = 1 ∧ f.yes * g.no + f.no * (1-g.no) = 0

theorem reconstruct (f g : Channel) (h : inverse g f) (p : Pair) :
    right f (left f (left g (right g p))) = p := by
  have hl (q : Pair) : left f (left g q) = q := by
    cases q
    unfold inverse at h
    unfold left
    grind
  rw [hl, right, right]
  change transpose (left f (left g (transpose p))) = p
  rw [hl]


/-- 即便不要求条件独立，共用二元状态的固定边际响应也不能形成折返。 -/
theorem no_peak (a b c d r s t : Rat)
    (h1 : a + b*r < a + b*s) (h2 : a + b*s < a + b*t)
    (h3 : c + d*r < c + d*s) (h4 : c + d*t < c + d*s) : False := by
  have u := Rat.mul_pos (by grind : 0 < (a + b*s) - (a + b*r))
    (by grind : 0 < (c + d*s) - (c + d*t))
  have v := Rat.mul_pos (by grind : 0 < (a + b*t) - (a + b*s))
    (by grind : 0 < (c + d*s) - (c + d*r))
  have e : ((a+b*s)-(a+b*r))*((c+d*s)-(c+d*t)) =
      -(((a+b*t)-(a+b*s))*((c+d*s)-(c+d*r))) := by grind
  grind

def limit (p u : Rat) := min (u/p) ((1-u)/(1-p))

theorem reverse_allowed (p u s : Rat) :
    allowed p u (-s) ↔ allowed p (1-u) s := by
  unfold allowed unit
  rw [Rat.neg_mul]
  grind

theorem positive_allowed {p u s : Rat} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 ≤ s) : allowed p u s ↔ s ≤ limit p u := by
  have hq : 0 < 1-p := by grind
  have h := Rat.div_lt_iff (a:=u) (c:=s) hp
  have k := Rat.div_lt_iff (a:=1-u) (c:=s) hq
  have l : s*(1-p) = s-s*p := by grind
  unfold allowed unit limit
  rw [Rat.min_def]
  split <;> grind

/-- 在非负矩形中所有可取的乘积，以及反求通道斜率的构造。 -/
theorem box_product {a b w : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ s t, 0 ≤ s ∧ s ≤ a ∧ 0 ≤ t ∧ t ≤ b ∧ s*t=w) ↔
    0 ≤ w ∧ w ≤ a*b := by
  constructor
  · rintro ⟨s,t,hs,us,ht,ut,rfl⟩
    exact ⟨Rat.mul_nonneg hs ht, Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right us ht) (Rat.mul_le_mul_of_nonneg_left ut ha)⟩
  · rintro ⟨h,g⟩
    by_cases e : a = 0
    · rw [e, Rat.zero_mul] at g
      exact ⟨0,0,by grind⟩
    have pa : 0 < a := by grind
    have hn := Rat.div_lt_iff (a:=w) (c:=0) pa
    have hu := Rat.lt_div_iff (a:=b) (b:=w) pa
    have hw := Rat.div_mul_cancel (a:=w) e
    refine ⟨a,w/a,ha,Rat.le_refl,?_,?_,?_⟩
    · grind
    · rw [Rat.mul_comm a b] at g
      grind
    · rw [Rat.mul_comm]; exact hw

end MedicalHarness.Unified.Reliability
