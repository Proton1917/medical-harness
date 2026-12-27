import MedicalHarness.Unified.Constitution

namespace MedicalHarness.Unified.Marginal

abbrev Row := List Bool
abbrev Table := Row → Int

def Counts (n : Nat) (t : Table) := ∀ r : Row, r.length = n → 0 ≤ t r

/-- 同一张表逐个坐标求和，每一步保留其他全部坐标。 -/
def Same (n : Nat) (t u : Table) := ∀ a b : Row, a.length + 1 + b.length = n →
  t (a ++ false::b) + t (a ++ true::b) = u (a ++ false::b) + u (a ++ true::b)

def sign : Row → Int
  | [] => 1
  | false::r => sign r
  | true::r => - sign r

theorem signUnit (r : Row) : sign r = 1 ∨ sign r = -1 := by
  induction r with
  | nil => simp [sign]
  | cons x r ih => cases x <;> simp only [sign] <;> omega

theorem flip (a b : Row) : sign (a ++ true::b) = -sign (a ++ false::b) := by
  induction a with
  | nil => simp [sign]
  | cons x a ih => cases x <;> simp [sign, ih]

def base (n : Nat) := List.replicate n false

theorem zeroSign (n : Nat) : sign (base n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [base, List.replicate_succ, sign] using ih

/-- 全局交换某个二值属性的标签，表差的符号反向。 -/
theorem localSwap {n : Nat} {t u : Table} (h : Same n t u)
    (a b : Row) (e : a.length + 1 + b.length = n) :
    t (a ++ true::b) - u (a ++ true::b) =
      -(t (a ++ false::b) - u (a ++ false::b)) := by
  have := h a b e
  omega

/-- 沿超立方体的一条边，表差只变符号。前缀均为零时可压缩为长度。 -/
theorem propagate {n : Nat} {t u : Table} (h : Same n t u)
    (r : Row) (k : Nat) (hr : k + r.length = n) :
    t (base k ++ r) - u (base k ++ r) = sign r * (t (base n) - u (base n)) := by
  induction r generalizing k with
  | nil =>
    simp at hr
    simp [hr,sign]
  | cons x r ih =>
    have step : base (k+1) = base k ++ [false] := by
      simp [base,List.replicate_succ']
    have aux := ih (k+1) (by simp at hr; omega)
    rw [step, List.append_assoc] at aux
    change t (base k ++ false::r) - u (base k ++ false::r) = _ at aux
    cases x with
    | false => exact aux
    | true =>
      rw [localSwap h (base k) r (by simp [base] at *; omega), aux, sign, Int.neg_mul]

theorem fullKernel (n : Nat) (t u : Table) :
    Same n t u ↔ ∃ d : Int, ∀ r : Row, r.length = n → t r - u r = sign r * d := by
  constructor
  · intro h
    exact ⟨t (base n)-u (base n), fun r hr => by
      simpa [base] using propagate h r 0 (by omega)⟩
  · rintro ⟨d,e⟩ a b hab
    have f := e (a ++ false::b) (by simp; omega)
    have g := e (a ++ true::b) (by simp; omega)
    rw [flip, Int.neg_mul] at g
    omega

def shift (t : Table) (d : Int) : Table := fun r => t r + sign r * d

/-- 只要每一格非负，就能直接构造合法的新表。 -/
theorem allowed (n : Nat) (t : Table) (d : Int) :
    (Counts n (shift t d) ∧ Same n (shift t d) t) ↔
    ∀ r : Row, r.length = n → (sign r = 1 → -t r ≤ d) ∧ (sign r = -1 → d ≤ t r) := by
  constructor
  · rintro ⟨h,_⟩ r hr
    have g := h r hr
    unfold shift at g
    rcases signUnit r with f | f <;> simp [f] at g ⊢ <;> omega
  · intro h
    refine ⟨?_, (fullKernel ..).mpr ⟨d, fun r _ => by unfold shift; omega⟩⟩
    intro r hr
    have g := h r hr
    rcases signUnit r with f | f <;> simp [shift,f] at g ⊢ <;> omega

/-- 一个补验可指定任意整数权重的格子清单。 -/
abbrev Query := List (Row × Int)
def readout (t : Table) : Query → Int
  | [] => 0
  | (r,w)::q => w * t r + readout t q

theorem response {n : Nat} {t u : Table} (h : Same n t u)
    (q : Query) (ok : ∀ p ∈ q, p.1.length = n) :
    readout t q - readout u q = readout sign q * (t (base n) - u (base n)) := by
  induction q with
  | nil => simp [readout]
  | cons p q ih =>
    obtain ⟨r,w⟩ := p
    have g := ih (fun p hp => ok p (by simp [hp]))
    have f := propagate h r 0 (by simpa using ok (r,w) (by simp))
    change t r - u r = _ at f
    simp only [readout]
    rw [Int.add_mul, Int.mul_assoc, ← f, Int.mul_sub]
    omega

def even : Table := fun r => if sign r = 1 then 1 else 0
def odd : Table := fun r => if sign r = 1 then 0 else 1

theorem twins (n : Nat) : Counts n even ∧ Counts n odd ∧ Same n even odd ∧
    even (base n) ≠ odd (base n) := by
  refine ⟨fun _ _ => by unfold even; split <;> decide,
    fun _ _ => by unfold odd; split <;> decide, (fullKernel ..).mpr ⟨1,?_⟩, ?_⟩
  · intro r _
    rcases signUnit r with h | h <;> simp [even,odd,h]
  · simp [even,odd,zeroSign]

def Recovers (n : Nat) (q : Query) :=
  ∀ t u, Counts n t → Counts n u → Same n t u → readout t q = readout u q →
    ∀ r : Row, r.length = n → t r = u r

/-- 同一组边际下，补验读数相同只有两种来源，权重的奇偶和为零，或全表相同。 -/
private theorem equalReadings {n : Nat} {t u : Table} (h : Same n t u)
    (q : Query) (ok : ∀ p ∈ q, p.1.length = n) :
    readout t q = readout u q ↔ readout sign q = 0 ∨ ∀ r : Row, r.length = n → t r = u r := by
  rw [← Int.sub_eq_zero, response h q ok, Int.mul_eq_zero]
  apply or_congr Iff.rfl
  constructor
  · intro z r hr
    simpa [z,Int.sub_eq_zero] using propagate h r 0 (by omega)
  · intro e
    rw [e (base n) (by simp [base]),Int.sub_self]

theorem testIff (n : Nat) (q : Query) (ok : ∀ p ∈ q, p.1.length = n) :
    Recovers n q ↔ readout sign q ≠ 0 := by
  constructor
  · intro h zero
    obtain ⟨ht,hu,hm,hne⟩ := twins n
    exact hne (h even odd ht hu hm ((equalReadings hm q ok).mpr (.inl zero))
      (base n) (by simp [base]))
  · exact fun nz _ _ _ _ h e => ((equalReadings h q ok).mp e).resolve_left nz

/-- 投影中任意线性组合都看不见这个方向。合并此类读数无法恢复。 -/
theorem invisible {n : Nat} (q : Query) (ok : ∀ p ∈ q, p.1.length = n) :
    (∀ t u, Counts n t → Counts n u → Same n t u → readout t q = readout u q) ↔
      readout sign q = 0 := by
  constructor
  · intro h
    obtain ⟨ht,hu,hm,hne⟩ := twins n
    exact ((equalReadings hm q ok).mp (h even odd ht hu hm)).resolve_right
      (fun e => hne (e (base n) (by simp [base])))
  · exact fun z _ _ _ _ h => (equalReadings h q ok).mpr (.inl z)

/-- 同一层中固定肉不坚，坐标依次为粗理、直接疏理、皮不致密的证据。 -/
def dual : Query :=
  [([true,true,false],1), ([true,false,true],1), ([true,true,true],1)]

theorem screening (c l n : Bool) :
    (([c,l,n],(1 : Int)) ∈ dual) ↔
      ∀ s w b, Constitution.Valid (l = true) (c = true) (n = true) True s w b → w ∧ b := by
  rw [Constitution.forcedPair]
  cases c <;> cases l <;> cases n <;> decide

theorem medicalTwins :
    Same 3 even odd ∧ readout even dual = 2 ∧ readout odd dual = 1 ∧ Recovers 3 dual := by
  refine ⟨(twins 3).2.2.1, by decide, by decide, (testIff 3 dual ?_).mpr (by decide)⟩
  simp [dual]


/-- 对已知可行的固定边际，恰在两种符号各有一个零格时不用补验。 -/
def Pinned (n : Nat) (t : Table) :=
  ∀ u, Counts n u → Same n u t → ∀ r : Row, r.length = n → u r = t r

theorem pinnedIff (n : Nat) (t : Table) (ht : Counts n t) :
    Pinned n t ↔
    (∃ r : Row, r.length = n ∧ sign r = 1 ∧ t r = 0) ∧
    (∃ r : Row, r.length = n ∧ sign r = -1 ∧ t r = 0) := by
  constructor
  · intro h
    have block : ∀ d : Int, d ≠ 0 →
        ¬ (∀ r : Row, r.length = n → (sign r = 1 → -t r ≤ d) ∧ (sign r = -1 → d ≤ t r)) := by
      intro d hd g
      obtain ⟨c,s⟩ := (allowed n t d).mpr g
      have eq := h _ c s (base n) (by simp [base])
      simp [shift,zeroSign] at eq
      omega
    have zero (s : Int) (unit : s = 1 ∨ s = -1) :
        ∃ r : Row, r.length = n ∧ sign r = s ∧ t r = 0 := by
      apply Classical.byContradiction
      intro he
      apply block (-s) (by omega)
      intro r hr
      have a := ht r hr
      have b : sign r = s → t r ≠ 0 := fun hs hz => he ⟨r,hr,hs,hz⟩
      omega
    exact ⟨zero 1 (.inl rfl),zero (-1) (.inr rfl)⟩
  · rintro ⟨⟨p,hp,sp,zp⟩,⟨q,hq,sq,zq⟩⟩ u hu hs r hr
    obtain ⟨d,f⟩ := (fullKernel ..).mp hs
    have x := f p hp
    have y := f q hq
    simp [sp,zp] at x
    simp [sq,zq] at y
    have pu := hu p hp
    have qu := hu q hq
    have z : d = 0 := by omega
    have e := f r hr
    rw [z,Int.mul_zero] at e
    omega

/-- 同批分表按标签对齐后相加，丢失的表差仍旧不可被低阶边际读到。 -/
theorem addSame {n : Nat} {t u v w : Table} (h : Same n t u) (g : Same n v w) :
    Same n (fun r => t r + v r) (fun r => u r + w r) := by
  intro a b hab
  have := h a b hab
  have := g a b hab
  simp only
  omega

/-- 三项二值证据的总人数、三个单项及三个两项同见人数。 -/
structure Totals where
  all : Int
  c : Int
  l : Int
  n : Int
  cl : Int
  cn : Int
  ln : Int

def low (s : Totals) := max 0 (max (s.cl+s.cn-s.c) (max (s.cl+s.ln-s.l) (s.cn+s.ln-s.n)))
def high (s : Totals) :=
  min (s.all-s.c-s.l-s.n+s.cl+s.cn+s.ln) (min s.cl (min s.cn s.ln))

/-- x 为三项同见，七个其余格按 000、001、010、011、100、101、110 排列。 -/
def Fits (s : Totals) (x d : Int) :=
  ∃ a b c e f g h : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧
    0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧ 0 ≤ x ∧
    a+b+c+e+f+g+h+x = s.all ∧ f+g+h+x = s.c ∧ c+e+h+x = s.l ∧ b+e+g+x = s.n ∧
    h+x = s.cl ∧ g+x = s.cn ∧ e+x = s.ln ∧ d = g+h+x

theorem reconstruct (s : Totals) (x d : Int) :
    Fits s x d ↔ low s ≤ x ∧ x ≤ high s ∧ d = s.cl+s.cn-x := by
  unfold low high Fits
  constructor
  · rintro ⟨a,b,c,e,f,g,h,H⟩
    omega
  · intro H
    refine ⟨s.all-s.c-s.l-s.n+s.cl+s.cn+s.ln-x, s.n-s.cn-s.ln+x,
      s.l-s.cl-s.ln+x, s.ln-x, s.c-s.cl-s.cn+x, s.cn-x, s.cl-x, ?_⟩
    omega

theorem existence (s : Totals) : (∃ x d, Fits s x d) ↔ low s ≤ high s := by
  constructor
  · rintro ⟨x,d,h⟩
    rw [reconstruct] at h
    omega
  · intro h
    exact ⟨low s, _, (reconstruct ..).mpr ⟨Int.le_refl _,h,rfl⟩⟩

theorem matchesTwins :
    ∀ x d, Fits ⟨4,2,2,2,1,1,1⟩ x d ↔ (x = 0 ∧ d = 2) ∨ (x = 1 ∧ d = 1) := by
  intro x d
  rw [reconstruct]
  simp only [low,high]
  omega

theorem noJoint : ¬ ∃ x d, Fits ⟨2,1,1,1,0,0,0⟩ x d := by
  rw [existence]
  decide

/-- 一个轴上按整数权重取局部线性读数，差只乘以两权之差。 -/
def localRead (t : Table) (a b : Row) (p q : Int) :=
  p * t (a ++ false::b) + q * t (a ++ true::b)

theorem localFactor {n : Nat} {t u : Table} (h : Same n t u)
    (a b : Row) (e : a.length + 1 + b.length = n) (p q : Int) :
    localRead t a b p q - localRead u a b p q =
      (p-q) * (t (a ++ false::b) - u (a ++ false::b)) := by
  have g := localSwap h a b e
  have f := congrArg (fun z : Int => q*z) g
  simp only [Int.mul_neg,Int.mul_sub] at f
  unfold localRead
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

end MedicalHarness.Unified.Marginal
