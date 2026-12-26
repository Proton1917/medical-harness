import MedicalHarness.Global.Solver.Derivations

/-! 同诊用原有有号规则与真析取。跨诊对应须事先核定。
    在满足条件的整条病程上试加一组读数，允许一方回查另一方的同一次观察。 -/
namespace MedicalHarness.Unified.HistoryQuery
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Global.Solver

abbrev State := Int → Prop
abbrev Table (I : Type) := I → State
abbrev Wire (I : Type) := I → Int → I → Int → Prop

variable {I Q : Type}
variable (rules : List (Law Int)) (options : List Options.Choice)

/-- 除必得项外，只保留在原模型中确有、且未被阻挡的析取成员。
    故即使问项指定某成员的反面或两面均不取，也不必另加不相容的候选。 -/
def trim (given m : State) : State := fun a =>
  Derived (· ∈ rules) given a ∨
  ∃ o ∈ options, ∃ b, (a,b) ∈ o.members ∧ m a ∧ ¬m b

def Guarded := ∀ r ∈ rules, ∀ o ∈ options, ∀ p ∈ o.members,
  p.1 ∈ r.needs → p.2 ∈ r.needs

def Outside (x : Int) := ∀ o ∈ options, ∀ p ∈ o.members, p.1 ≠ x

theorem trim_exact (safe : Guarded rules options) (given m : State)
    (old : Derivations.Model rules options given m) :
    let v := trim rules options given m
    Derivations.Model rules options given v ∧ (∀ a, v a → m a) ∧
    ∀ a, Outside options a → (v a ↔ Derived (· ∈ rules) given a) := by
  let v := trim rules options given m
  have sub : ∀ a, v a → m a := by
    rintro a (d|⟨_,_,_,_,h,_⟩)
    · exact least old.1 d
    · exact h
  refine ⟨⟨⟨fun a h => Or.inl (.input a h),?_⟩,?_,?_⟩,sub,?_⟩
  · intro r hr body
    obtain ⟨a,eq,_⟩ := old.1.2 r hr (fun b hb => sub b (body b hb))
    refine ⟨a,eq,Or.inl (.step r a hr eq ?_)⟩
    intro x hx
    rcases body x hx with d|⟨o,ho,b,hb,_,off⟩
    · exact d
    · exact False.elim (off (sub b (body b (safe r hr o ho (x,b) hb hx))))
  · exact fun a h k => old.2.1 a (sub a h) (sub (-a) k)
  · intro o ho trigger
    obtain ⟨⟨a,b⟩,member,h,k⟩ := old.2.2 o ho (sub _ trigger)
    exact ⟨(a,b),member,Or.inr ⟨o,ho,b,member,h,k⟩,fun t => k (sub _ t)⟩
  · intro a outside
    refine ⟨?_,Or.inl⟩
    rintro (d|⟨o,ho,b,hb,_⟩)
    · exact d
    · exact False.elim (outside o ho (a,b) hb rfl)

variable (wire : Wire I) (given : Table I)

def Sent (m : Table I) : Prop :=
  ∀ i a j b, wire i a j b → m i a → m j b

def close (seed : Table I) : Table I := fun i => Derived (· ∈ rules) (seed i)

/-- 同一事件、同一读法下无条件的新增事实可放入第零轮。
    每轮只收上一轮有证明的传递项。 -/
def seeds : Nat → Table I
  | 0 => given
  | n+1 => fun j b => seeds n j b ∨
      ∃ i a, wire i a j b ∧ close rules (seeds n) i a

theorem seeds_keep (n : Nat) (i : I) (a : Int) (h : given i a) :
    seeds rules wire given n i a := by
  induction n with
  | zero => exact h
  | succ _ ih => exact Or.inl ih

def Fits (m : Table I) :=
  (∀ i, Derivations.Model rules options (given i) (m i)) ∧ Sent wire m

/-- 所有中间轮次均由同一个全解支持。循环同指本身不提供起点。 -/
theorem necessary (n : Nat) {m : Table I} (h : Fits rules options wire given m) :
    ∀ i, Derivations.Model rules options (seeds rules wire given n i) (m i) := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    intro i
    obtain ⟨⟨base,obey⟩,rest⟩ := ih i
    refine ⟨⟨?_,obey⟩,rest⟩
    rintro b (hb|⟨j,a,w,d⟩)
    · exact base b hb
    · exact h.2 j a i b w (least (ih j).1 d)

/-- 只要传递已稳定，就可把联合日历、处置史等条件只验在同一张闭包表上。
    保留固定公共量靠逐列给定相同取值并排除额外取值。
    ok 用来排除额外共用值、错误绑定或本次试验中必须不取的有号项。 -/
theorem history_iff (n : Nat)
    (safe : Guarded rules options)
    (source : ∀ i a j b, wire i a j b → Outside options a)
    (sent : Sent wire (close rules (seeds rules wire given n)))
    (ok : I → State → Prop) (date : Table I → Prop)
    (down : ∀ i m v, ok i m → (∀ a, v a → m a) → ok i v)
    (weaken : ∀ m v, date m → (∀ i a, Outside options a → v i a → m i a) → date v) :
    (∃ m, Fits rules options wire given m ∧ (∀ i, ok i (m i)) ∧ date m) ↔
    (∀ i, ∃ m, Derivations.Model rules options (seeds rules wire given n i) m ∧ ok i m) ∧
      date (close rules (seeds rules wire given n)) := by
  let s := seeds rules wire given n
  constructor
  · rintro ⟨m,h,g,time⟩
    have support := necessary rules options wire given n h
    exact ⟨fun i => ⟨m i,support i,g i⟩,
      weaken m _ time (fun i _ _ d => least (support i).1 d)⟩
  · rintro ⟨existsRows,time⟩
    let m := fun i => Classical.choose (existsRows i)
    have chosen := fun i => Classical.choose_spec (existsRows i)
    let v := fun i => trim rules options (s i) (m i)
    have good := fun i => trim_exact rules options safe (s i) (m i) (chosen i).1
    refine ⟨v,⟨?_,?_⟩,?_,?_⟩
    · intro i
      have fit := (good i).1
      exact ⟨⟨fun a h => fit.1.1 a (seeds_keep rules wire given n i a h),fit.1.2⟩,fit.2⟩
    · intro i a j b edge yes
      exact Or.inl (sent i a j b edge (((good i).2.2 a (source i a j b edge)).mp yes))
    · exact fun i => down i (m i) (v i) (chosen i).2 (good i).2.1
    · exact weaken _ v time (fun i a outside => ((good i).2.2 a outside).mp)

variable (ask : Q → I × Int) (answers : Q → Option Bool)

/-- 问项的位置可以跨诊，也可以重复。均不取只限制该模型的两项，
    保留未提及的其余有号项。 -/
def add : Table I := fun i a => given i a ∨
  ∃ q b, answers q = some b ∧ (ask q).1 = i ∧
    (if b then (ask q).2 else -(ask q).2) = a

def unmarked (i : I) (m : State) := ∀ q, answers q = none → (ask q).1 = i →
  ¬m (ask q).2 ∧ ¬m (-(ask q).2)

def reads (m : Table I) := ∀ q, match answers q with
  | some true => m (ask q).1 (ask q).2
  | some false => m (ask q).1 (-(ask q).2)
  | none => ¬m (ask q).1 (ask q).2 ∧ ¬m (ask q).1 (-(ask q).2)

theorem query_iff (m : Table I) :
    Fits rules options wire given m ∧ reads ask answers m ↔
    Fits rules options wire (add given ask answers) m ∧ ∀ i, unmarked ask answers i (m i) := by
  constructor
  · rintro ⟨⟨all,h⟩,read⟩
    refine ⟨⟨?_,h⟩,?_⟩
    · intro i
      obtain ⟨⟨base,law⟩,rest⟩ := all i
      refine ⟨⟨?_,law⟩,rest⟩
      rintro a (ha|⟨q,b,hq,rfl,rfl⟩)
      · exact base _ ha
      · cases b <;> simpa [hq] using read q
    · rintro _ q hq rfl
      simpa [hq] using read q
  · rintro ⟨⟨all,h⟩,empty⟩
    refine ⟨⟨?_,h⟩,?_⟩
    · intro i
      have old := all i
      exact ⟨⟨fun a ha => old.1.1 _ (Or.inl ha),old.1.2⟩,old.2⟩
    · intro q
      have entry := (all (ask q).1).1.1
      cases e : answers q with
      | none => exact empty _ q e rfl
      | some b =>
        cases b
        · exact entry _ (Or.inr ⟨q,false,e,rfl,rfl⟩)
        · exact entry _ (Or.inr ⟨q,true,e,rfl,rfl⟩)

/-- 第一诊的脉名和复诊的禁令。下后、身重、心悸固定为真，仅检验
    该条的正向蕴涵。两个坐标逐个均可任取，联合时恰除去两组。 -/
def pair (pulse ban : Option Bool) := pulse = some true → ban = some true

theorem pair_loss :
    (∀ a, ∃ b, pair a b) ∧ (∀ b, ∃ a, pair a b) ∧
    ∀ a b, ¬pair a b ↔ a = some true ∧ (b = some false ∨ b = none) := by
  refine ⟨fun _ => ⟨some true,fun _ => rfl⟩,fun _ => ⟨none,by simp [pair]⟩,?_⟩
  intro a b
  cases b with
  | none => simp [pair]
  | some b => cases b <;> simp [pair]

end MedicalHarness.Unified.HistoryQuery
