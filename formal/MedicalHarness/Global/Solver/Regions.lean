import MedicalHarness.Global.Interpretation.Regions

/-! 外延有限归约。候选表由已声明的局部状态及其全局参数构成。
    每份模型只能取同一参数下的一组点。局部开关逐点成立，另要求每个指定域有见证。
    证明不包括跨点计数、唯一性或未进入候选表的参数。 -/
namespace MedicalHarness.Global.Solver.Regions

abbrev SetBits := Nat
abbrev Pools := List (Nat × SetBits)
abbrev Model := Nat × SetBits

def Member (s : SetBits) (i : Nat) := s.testBit i = true
def Sub (s t : SetBits) := ∀ i, Member s i → Member t i
def Hit (s t : SetBits) := ∃ i, Member s i ∧ Member t i

def without (s t : SetBits) := s ^^^ (s &&& t)

theorem difference (s t : SetBits) (i : Nat) :
    Member (without s t) i ↔ Member s i ∧ ¬Member t i := by
  simp only [Member,without,Nat.testBit_xor,Nat.testBit_and]
  cases s.testBit i <;> cases t.testBit i <;> decide

theorem point_exists (s : SetBits) : s ≠ 0 ↔ ∃ i, Member s i := by
  constructor
  · intro n
    apply Classical.byContradiction
    intro missing
    apply n
    apply Nat.eq_of_testBit_eq
    intro i
    have h : s.testBit i ≠ true := fun h => missing ⟨i,h⟩
    simp [h]
  · rintro ⟨i,h⟩ rfl
    simp [Member] at h

theorem intersection (s t : SetBits) : (s &&& t) ≠ 0 ↔ Hit s t := by
  simp [point_exists,Hit,Member,Nat.testBit_and]

theorem sub_iff (s t : SetBits) : (s &&& t) = s ↔ Sub s t := by
  constructor
  · intro eq i hi
    have h := congrArg (fun n : Nat => n.testBit i) eq
    simpa [Nat.testBit_and,Member,show s.testBit i = true from hi] using h
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    cases h : s.testBit i
    · simp [Nat.testBit_and,h]
    · simp [Nat.testBit_and,h,show t.testBit i = true from sub i h]

def required (needs : List SetBits) (omega : SetBits) :=
  omega ≠ 0 ∧ ∀ d ∈ needs, Hit omega d

def covers (needs : List SetBits) (omega : SetBits) :=
  omega != 0 && needs.all fun d => omega &&& d != 0

theorem coverage_iff (needs : List SetBits) (omega : SetBits) :
    covers needs omega ↔ required needs omega := by
  simp [covers,required,intersection]

theorem increasing (needs : List SetBits) {s t : SetBits} (part : Sub s t)
    (h : required needs s) : required needs t := by
  obtain ⟨i,hi⟩ := (point_exists s).mp h.1
  refine ⟨(point_exists t).mpr ⟨i,part i hi⟩,?_⟩
  intro d hd
  obtain ⟨j,hj,hit⟩ := h.2 _ hd
  exact ⟨j,part _ hj,hit⟩

/-- 每个开关以“不满足该开关的全部点”表示。 -/
def forbidden (mask : Nat) : List (Nat × SetBits) → SetBits
  | [] => 0
  | (bit,bad) :: rest =>
    if mask.testBit bit then bad ||| forbidden mask rest else forbidden mask rest

theorem forbidden_iff (mask : Nat) (violations : List (Nat × SetBits)) (i : Nat) :
    Member (forbidden mask violations) i ↔
      ∃ pair ∈ violations, Member mask pair.1 ∧ Member pair.2 i := by
  induction violations with
  | nil => simp [Member,forbidden]
  | cons p ps ih =>
    obtain ⟨k,s⟩ := p
    simp only [forbidden,List.mem_cons]
    cases h : mask.testBit k <;> simp [Member,Nat.testBit_or,h] at * <;> grind

/-- 第一分量为共用参数编号，第二分量为所选非空点集。 -/
def Fits (pools : Pools) (needs : List SetBits) (banned : SetBits) (m : Model) :=
  required needs m.2 ∧ ∃ p ∈ pools, p.1 = m.1 ∧ Sub m.2 (without p.2 banned)

def witness (pools : Pools) (needs : List SetBits) (banned : SetBits) (m : Model) :=
  covers needs m.2 && pools.any fun p =>
    p.1 == m.1 && (m.2 &&& without p.2 banned) == m.2

theorem witness_iff (pools : Pools) (needs : List SetBits) (banned : SetBits) (m : Model) :
    witness pools needs banned m ↔ Fits pools needs banned m := by
  simp [witness, Fits,coverage_iff,sub_iff]

def viable (pools : Pools) (needs : List SetBits) (banned : SetBits) :=
  pools.any fun p => covers needs (without p.2 banned)

/-- 只有逐点限制和非空要求时，在一个固定参数内，取所有允许点不会失去见证。 -/
theorem viable_iff (pools : Pools) (needs : List SetBits) (banned : SetBits) :
    viable pools needs banned ↔ Possible (Fits pools needs banned) := by
  simp only [viable,List.any_eq_true,coverage_iff]
  constructor
  · rintro ⟨p,hp,all⟩
    exact ⟨(p.1,without p.2 banned),all,p,hp,rfl,fun _ => id⟩
  · rintro ⟨m,h,_,hp,_,sub⟩
    exact ⟨_,hp,increasing _ sub h⟩

theorem add_domain (pools : Pools) (needs : List SetBits) (banned target : SetBits) (m : Model) :
    Fits pools (target :: needs) banned m ↔ Fits pools needs banned m ∧ Hit m.2 target := by
  simp [Fits,required]
  grind

theorem avoid_domain (pools : Pools) (needs : List SetBits) (banned target : SetBits) (m : Model) :
    Fits pools needs (banned ||| target) m ↔ Fits pools needs banned m ∧ ¬Hit m.2 target := by
  have parts : ∀ p : SetBits, Sub m.2 (without p (banned ||| target)) ↔
      Sub m.2 (without p banned) ∧ ¬Hit m.2 target := by
    intro p
    simp only [Sub,difference,Hit]
    simp only [Member,Nat.testBit_or,Bool.or_eq_true]
    grind
  simp only [Fits,parts]
  grind

/-- 否定某域非空，等于在所有点上排除这个域。这也是检验全称假设的方法。 -/
theorem all_points (omega failures : SetBits) :
    ¬Hit omega failures ↔ ∀ i, Member omega i → ¬Member failures i := by
  simp [Hit]

def valid (pools : Pools) (needs : List SetBits) (banned : SetBits) : Option Model → Bool
  | none => !viable pools needs banned
  | some m => witness pools needs banned m

theorem answer_exact (pools : Pools) (needs : List SetBits) (banned : SetBits) (answer : Option Model)
    (ok : valid pools needs banned answer) :
    (answer.isSome ↔ Possible (Fits pools needs banned)) ∧
    (∀ m, answer = some m → Fits pools needs banned m) := by
  cases answer with
  | none =>
    have no : ¬Possible (Fits pools needs banned) := by
      rw [← viable_iff]
      simpa [valid] using ok
    simp [no]
  | some m =>
    have h := (witness_iff pools needs banned m).mp ok
    exact ⟨⟨fun _ => ⟨m,h⟩,fun _ => rfl⟩,fun w e => Option.some.inj e ▸ h⟩

/-- 检验某个交集或差集是否有成员，正反两侧应在各自的同一模型内完成。 -/
theorem query_iff (pools : Pools) (needs : List SetBits) (banned goal : SetBits)
    (yes no : Option Model)
    (pos : valid pools (goal :: needs) banned yes)
    (neg : valid pools needs (banned ||| goal) no) :
    (yes.isSome ↔ Reachable (Fits pools needs banned) (fun m => Hit m.2 goal)) ∧
    (no.isSome ↔ Reachable (Fits pools needs banned) (fun m => ¬Hit m.2 goal)) := by
  rw [(answer_exact _ _ _ _ pos).1,(answer_exact _ _ _ _ neg).1]
  simp only [Possible,Reachable,add_domain,avoid_domain,and_self]

theorem relax (pools : Pools) (needs : List SetBits) (gates : List (Nat × SetBits))
    {weaker stronger : Nat} (sub : Sub weaker stronger) :
    Possible (Fits pools needs (forbidden stronger gates)) →
    Possible (Fits pools needs (forbidden weaker gates)) := by
  rintro ⟨m,has,p,hp,key,ok⟩
  refine ⟨m,has,p,hp,key,?_⟩
  intro i hi
  obtain ⟨base,good⟩ := (difference _ _ i).mp (ok i hi)
  apply (difference _ _ i).mpr
  refine ⟨base,?_⟩
  intro failure
  obtain ⟨r,h,on,here⟩ := (forbidden_iff _ _ _).mp failure
  exact good ((forbidden_iff _ _ _).mpr ⟨r,h,sub _ on,here⟩)

/-- 逐删见证足以证明包含极小，不要求所有冲突组等长。 -/
theorem minimal (pools : Pools) (needs : List SetBits) (gates : List (Nat × SetBits))
    (mask : Nat) (drop : ∀ i, Member mask i →
      Possible (Fits pools needs (forbidden (without mask (2^i)) gates)))
    (s : Nat) (sub : Sub s mask) (bad : ¬Possible (Fits pools needs (forbidden s gates))) :
    mask = s := by
  have back : Sub mask s := by
    intro i hi
    apply Classical.byContradiction
    intro absent
    apply bad
    apply relax pools needs gates _ (drop i hi)
    intro j hj
    refine (difference _ _ _).mpr ⟨sub j hj, ?_⟩
    intro h
    have eq : i = j := by simpa [Member,Nat.testBit_two_pow] using h
    exact absent (eq.symm ▸ hj)
  exact ((sub_iff _ _).mpr back).symm.trans
    ((Nat.and_comm _ _).trans ((sub_iff _ _).mpr sub))

/-- 每个选择的失败标签与已核验冲突组的超集逐行等价。 -/
theorem covered (masks cores : List Nat) (fails : Nat → Bool)
    (all : masks.all fun m => fails m == cores.any (fun c => m &&& c == c))
    (m : Nat) (h : m ∈ masks) : fails m ↔ ∃ c ∈ cores, Sub c m := by
  have eq := beq_iff_eq.mp (List.all_eq_true.mp all m h)
  rw [eq]
  simp only [List.any_eq_true,beq_iff_eq]
  exact exists_congr fun c => and_congr_right fun _ => by rw [Nat.and_comm,sub_iff]

/-- 只在模型选中的 Ω 内比较两个概念的外延。 -/
def concept (omega a : SetBits) := fun i => Member omega i ∧ Member a i

theorem overlap_iff (omega a b : SetBits) :
    Hit omega (a &&& b) ↔ Interpretation.Regions.Overlap (concept omega a) (concept omega b) := by
  simp only [Hit,Interpretation.Regions.Overlap,concept,Member,Nat.testBit_and,Bool.and_eq_true]
  grind

theorem outside_iff (omega a b : SetBits) :
    Hit omega (without a b) ↔ Interpretation.Regions.Outside (concept omega a) (concept omega b) := by
  simp only [Hit,Interpretation.Regions.Outside,concept,difference]
  grind

/-- 全称开关和交差非空共用四种状态。两侧都无模型时不能报告必然。 -/
theorem classification {M : Type} (T p : Theory M) (yes no : Bool)
    (pos : yes ↔ Reachable T p) (neg : no ↔ Reachable T (fun m => ¬p m)) :
    (Interpretation.Regions.Entails T p ↔ yes ∧ ¬no) ∧
    (Interpretation.Regions.Entails T (fun m => ¬p m) ↔ no ∧ ¬yes) ∧
    (Interpretation.Regions.Undecided T p ↔ yes ∧ no) ∧
    (¬Possible T ↔ ¬yes ∧ ¬no) := by
  rw [pos,neg]
  refine ⟨forced_iff T p,?_,Iff.rfl,conflict_iff_neither T p⟩
  have double : (fun x => ¬¬p x) = p := by
    funext x
    exact propext ⟨Classical.byContradiction,fun h n => n h⟩
  exact (forced_iff T (fun m => ¬p m)).trans
    (and_congr_right fun _ => by rw [double])

end MedicalHarness.Global.Solver.Regions
