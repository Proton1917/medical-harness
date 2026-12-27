import MedicalHarness.Global.Interpretation.TemporalDomains
import MedicalHarness.Global.Solver.Derivations
import MedicalHarness.Unified.Core

/-! 已审定同指后才能共用顶点。日位差和日内先后分开，任意诊次可以相距不等。
    沿用全局时间域的下界边、路径与满足关系。 -/
namespace MedicalHarness.Unified.EventClock
open MedicalHarness.Global.Interpretation.TemporalDomains

variable {V : Type u} {E : List (Edge V)} {x y z : V} {d w : Int}

/-- 弱等式和精确时距允许零权闭路。 -/
def Consistent (edges : List (Edge V)) : Prop :=
  ∀ a : V, ∀ k : Int, Path edges a a k → k ≤ 0

private theorem weaken (e : Edge V) (p : Path E x y d) : Path (e :: E) x y d := by
  induction p with
  | zero => exact .zero _
  | more _ h ih => exact .more ih (List.mem_cons_of_mem e h)

private theorem compose (p : Path E x y d) (q : Path E y z w) : Path E x z (d+w) := by
  induction q with
  | zero => simpa using p
  | more _ h ih => rw [← Int.add_assoc]; exact .more ih h

/-- 若每次沿新边再返回都不增重，首末两次之间的绕行就可省掉。 -/
private theorem splitEdge (e : Edge V)
    (back : ∀ k, Path E e.target e.source k → k + e.lower ≤ 0)
    (p : Path (e :: E) x y d) :
    Path E x y d ∨ ∃ i k, Path E x e.source i ∧ Path E e.target y k ∧
      d ≤ i + e.lower + k := by
  induction p with
  | zero => exact .inl (.zero _)
  | @more b c r s _ h ih =>
    rcases List.mem_cons.mp h with eq | mem
    · cases e with
      | mk u v t =>
        cases eq
        right
        rcases ih with plain | ⟨i,k,pre,post,he⟩
        · exact ⟨r,0,plain,.zero _,by simp⟩
        · have ret := back _ post
          refine ⟨i,0,pre,.zero _,?_⟩
          simp at he ret ⊢
          omega
    · rcases ih with plain | ⟨i,k,pre,post,he⟩
      · exact .inl (.more plain mem)
      · exact .inr ⟨i,k+s,pre,.more post mem,by omega⟩

/-- 有限边图即使允许任意长的非正闭路，路径权仍有统一上界。 -/
theorem path_ceiling (ok : Consistent E) :
    ∃ b : Int, 0 ≤ b ∧ ∀ a c : V, ∀ i, Path E a c i → i ≤ b := by
  induction E with
  | nil =>
    refine ⟨0,by decide,?_⟩
    intro a c i p
    cases p with
    | zero => exact Int.le_refl _
    | more _ h => simp at h
  | cons e es ih =>
    obtain ⟨b,hb,bound⟩ := ih fun a i p => ok a i (weaken _ p)
    refine ⟨b+b+max e.lower 0,by omega,?_⟩
    intro a c i p
    have back (k : Int) (ret : Path es e.target e.source k) : k + e.lower ≤ 0 :=
      ok _ _ (.more (weaken _ ret) List.mem_cons_self)
    rcases splitEdge e back p with q | ⟨u,w,pre,post,h⟩
    · have := bound _ _ _ q
      omega
    · have := bound _ _ _ pre
      have := bound _ _ _ post
      omega

private theorem maximum (P : Int → Prop) {b : Int} (hi : ∀ n, P n → n ≤ b)
    {a : Int} (lo : P a) : ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  suffices ∀ k : Nat, ∀ i : Int, b-i ≤ k → P i → ∃ m, P m ∧ ∀ n, P n → n ≤ m from
    this (b-a).toNat a (by omega) lo
  intro k
  induction k with
  | zero =>
    intro i h p
    exact ⟨i,p,fun n q => by have := hi n q; omega⟩
  | succ k ih =>
    intro i h p
    by_cases more : ∃ j, P j ∧ i < j
    · obtain ⟨j,q,hj⟩ := more
      exact ih j (by omega) q
    · exact ⟨i,p,fun n q => Int.not_lt.mp fun gt => more ⟨n,q,gt⟩⟩

private theorem envelope (pins : List V) (value : V → Int) :
    ∃ b : Int, 0 ≤ b ∧ ∀ a ∈ pins, -b ≤ value a ∧ value a ≤ b := by
  induction pins with
  | nil => exact ⟨0,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,h,bounds⟩ := ih
    refine ⟨max b (max (value x) (-value x)),by omega,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · omega
    · have := bounds _ tail
      omega

/-- 保留任意已知时点。隐去其他事件后，恰需所有已知点之间的路径下界。 -/
def Compatible (edges : List (Edge V)) (pins : List V) (value : V → Int) : Prop :=
  ∀ a ∈ pins, ∀ c ∈ pins, ∀ k, Path edges a c k → value a + k ≤ value c

theorem extension_iff (edges : List (Edge V)) (pins : List V) (value : V → Int) :
    (∃ time, Fits edges time ∧ ∀ a ∈ pins, time a = value a) ↔
      Consistent edges ∧ Compatible edges pins value := by
  constructor
  · rintro ⟨time,fit,eq⟩
    constructor
    · intro a k path
      have := path_bound path fit
      omega
    · intro a h c g k path
      rw [← eq a h,← eq c g]
      exact path_bound path fit
  · rintro ⟨ok,compatible⟩
    obtain ⟨b,hb,bound⟩ := path_ceiling ok
    obtain ⟨t,ht,range⟩ := envelope pins value
    let reach (a : V) (m : Int) := ∃ (u : V) (i : Int), Path edges u a i ∧
      (m = -t-b+i ∨ u ∈ pins ∧ m = value u+i)
    have hasMax (a : V) : ∃ m, reach a m ∧ ∀ n, reach a n → n ≤ m := by
      apply maximum (reach a) (b:=b+t) (a:= -t-b)
      · rintro n ⟨u,i,p,choice⟩
        have := bound _ _ _ p
        rcases choice with rfl | ⟨mem,rfl⟩
        · omega
        · have := range _ mem
          omega
      · exact ⟨a,0,.zero _,.inl (by omega)⟩
    obtain ⟨time,spec⟩ := (Core.fixed (fun a m => reach a m ∧ ∀ n, reach a n → n ≤ m)).mpr hasMax
    refine ⟨time,?_,?_⟩
    · intro e he
      obtain ⟨u,i,p,choice⟩ := (spec e.source).1
      apply (spec e.target).2
      refine ⟨u,i+e.lower,.more p he,?_⟩
      rcases choice with eq | ⟨mem,eq⟩
      · exact .inl (by omega)
      · exact .inr ⟨mem,by omega⟩
    · intro a ha
      have low := (spec a).2 (value a) ⟨a,0,.zero _,.inr ⟨ha,by omega⟩⟩
      obtain ⟨u,i,p,choice⟩ := (spec a).1
      rcases choice with eq | ⟨mem,eq⟩
      · have := range _ ha
        have := bound _ _ _ p
        omega
      · have := compatible _ mem _ ha i p
        omega

theorem clock_iff (edges : List (Edge V)) :
    (∃ time, Fits edges time) ↔ Consistent edges := by
  simpa [Compatible] using extension_iff edges [] (fun _ => 0)

/-- 若所有模型都强制同一个下界，就确有一条达到该下界的证据路径。 -/
theorem forced_iff (ok : Consistent E) (a b : V) (k : Int) :
    (∀ t, Fits E t → t a + k ≤ t b) ↔ ∃ d, Path E a b d ∧ k ≤ d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro absent
    let back : Edge V := ⟨b,a,1-k⟩
    have legal : Consistent (back :: E) := by
      intro u n path
      have bound (m : Int) (ret : Path E a b m) : m + (1-k) ≤ 0 := by
        have low : ¬k ≤ m := fun high => absent ⟨m,ret,high⟩
        omega
      rcases splitEdge back bound path with p | ⟨i,w,pre,post,eq⟩
      · exact ok _ _ p
      · have low := bound _ (compose post pre)
        change n ≤ i + (1-k) + w at eq
        omega
    obtain ⟨t,fit⟩ := (clock_iff _).mpr legal
    have := h t fun _ mem => fit _ (List.mem_cons_of_mem _ mem)
    have reverse := fit back List.mem_cons_self
    change t b + (1-k) ≤ t a at reverse
    omega
  · rintro ⟨d,p,le⟩ t h
    have := path_bound p h
    omega

/-- 判断能否固定日差需要双向信息。若一侧无路径，该侧不加限。 -/
theorem fix_gap (ok : Consistent E) (a b : V) (gap : Int) :
    (∃ t, Fits E t ∧ t b - t a = gap) ↔
      (∀ k, Path E a b k → k ≤ gap) ∧ (∀ k, Path E b a k → k ≤ -gap) := by
  classical
  constructor
  · rintro ⟨t,fit,eq⟩
    constructor <;> intro k p <;> have := path_bound p fit <;> omega
  · rintro ⟨ab,ba⟩
    let value := fun v => if v = a then (0 : Int) else gap
    have ha : value a = 0 := by simp [value]
    have hb : value b = gap := by
      by_cases eq : b = a
      · subst b
        have := ab 0 (.zero _)
        have := ba 0 (.zero _)
        omega
      · simp [value,eq]
    have agree : Compatible E [a,b] value := by
      intro i hi j hj k p
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · have := ok _ _ p; omega
      · have := ab _ p; omega
      · have := ba _ p; omega
      · have := ok _ _ p; omega
    obtain ⟨t,h,e⟩ := (extension_iff E [a,b] value).mpr ⟨ok,agree⟩
    exact ⟨t,h,by rw [e a (by simp),e b (by simp),ha,hb]; omega⟩

theorem same_day_iff (ok : Consistent E) (a b : V) :
    (∀ t, Fits E t → t a = t b) ↔
      (∃ d, Path E a b d ∧ 0 ≤ d) ∧ (∃ d, Path E b a d ∧ 0 ≤ d) := by
  rw [← forced_iff ok,← forced_iff ok]
  simp only [Int.add_zero]
  exact ⟨fun h => ⟨fun t f => Int.le_of_eq (h t f),fun t f => Int.le_of_eq (h t f).symm⟩,
    fun h t f => Int.le_antisymm (h.1 t f) (h.2 t f)⟩

/-- 同日可以分先后，次序刻度没有日长含义。 -/
def Earlier (day slot : V → Int) (a b : V) :=
  day a < day b ∨ (day a = day b ∧ slot a < slot b)

def steps (pairs : List (V × V)) (k : Int) : List (Edge V) :=
  pairs.map fun p => ⟨p.1,p.2,k⟩

private theorem pair_mem {pairs : List (V × V)} (h : (x,y) ∈ pairs) (k : Int) :
    (⟨x,y,k⟩ : Edge V) ∈ steps pairs k :=
  List.mem_map.mpr ⟨(x,y),h,rfl⟩

private theorem strict_consistent {pairs : List (V × V)} {day slot : V → Int}
    (h : ∀ a b, (a,b) ∈ pairs → Earlier day slot a b) : Consistent (steps pairs 1) := by
  have bound {a b : V} {i : Int} (p : Path (steps pairs 1) a b i) :
      (i = 0 ∧ a = b) ∨ Earlier day slot a b := by
    induction p with
    | zero => exact .inl ⟨rfl,rfl⟩
    | @more x y d w _ mem ih =>
      obtain ⟨⟨u,v⟩,m,eq⟩ := List.mem_map.mp mem
      cases eq
      have hh := h _ _ m
      right
      rcases ih with ⟨_,rfl⟩ | before
      · exact hh
      · unfold Earlier at *
        dsimp only at before ⊢
        omega
  intro a i p
  have b := bound p
  unfold Earlier at b
  omega

/-- 任意有限病例。日差、日序、日内先后三者能够同时实现的充要条件。
    固定日位可以任意指定；非连续候选日须先选支。 -/
theorem two_scales (days : List (Edge V)) (pairs : List (V × V))
    (pins : List V) (value : V → Int) :
    (∃ day slot, Fits days day ∧ (∀ a ∈ pins, day a = value a) ∧
       ∀ a b, (a,b) ∈ pairs → Earlier day slot a b) ↔
    Consistent (days ++ steps pairs 0) ∧ Compatible (days ++ steps pairs 0) pins value ∧
      Consistent (steps pairs 1) := by
  constructor
  · rintro ⟨day,slot,fit,eq,lt⟩
    have both : Fits (days ++ steps pairs 0) day := by
      intro e mem
      rcases List.mem_append.mp mem with m|m
      · exact fit _ m
      · obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp m
        have := lt _ _ hm
        change day u + 0 ≤ day v
        unfold Earlier at this
        omega
    have pair := (extension_iff _ _ _).mp ⟨day,both,eq⟩
    exact ⟨pair.1,pair.2,strict_consistent lt⟩
  · rintro ⟨ok,agree,acyclic⟩
    obtain ⟨day,h,eq⟩ := (extension_iff _ _ _).mpr ⟨ok,agree⟩
    obtain ⟨slot,hs⟩ := (clock_iff _).mpr acyclic
    refine ⟨day,slot,fun _ m => h _ (List.mem_append_left _ m),eq,?_⟩
    intro a b m
    have d := h _ (List.mem_append_right _ (pair_mem m 0))
    have s := hs _ (pair_mem m 1)
    change day a + 0 ≤ day b at d
    change slot a + 1 ≤ slot b at s
    unfold Earlier
    omega

/-- 三段不回到原点的要求独立于各自两两不逆。这也是三个共用味次的极小障碍。 -/
theorem triangle (x y z : Int) : ¬(x < y ∧ y < z ∧ z < x) := by omega

theorem triangle_minimal (ab bc ca : Prop) :
    (∃ a b c : Int, (ab → a < b) ∧ (bc → b < c) ∧ (ca → c < a)) ↔ ¬(ab ∧ bc ∧ ca) := by
  constructor
  · rintro ⟨a,b,c,e,f,g⟩ ⟨p,q,r⟩
    exact triangle a b c ⟨e p,f q,g r⟩
  · intro n
    by_cases p : ab
    · by_cases q : bc
      · exact ⟨0,1,2,fun _ => by decide,fun _ => by decide,fun r => False.elim (n ⟨p,q,r⟩)⟩
      · exact ⟨1,2,0,fun _ => by decide,fun r => False.elim (q r),fun _ => by decide⟩
    · exact ⟨2,0,1,fun r => False.elim (p r),fun _ => by decide,fun _ => by decide⟩

/-- 同一起点、同一病日，未满与已满不能并给。仅给第几日与整日差须另定对应。 -/
theorem threshold (n : Int) (start visit : Int) :
    ¬(visit - start < n ∧ n ≤ visit - start) := by omega

theorem third_day (onset third sixth : Int) (a : third+1 = onset+3)
    (b : sixth+1 = onset+6) :
    third-onset < 3 ∧ sixth-third = 3 ∧ sixth-third+1 ≠ 3 := by omega

/-- 初诊二三日、再诊四五日、末段六日。消去中间点后还须约束间隔之和。 -/
theorem visits (u v : Int) :
    (∃ a b : Int, (a = 2 ∨ a = 3) ∧ (b = 4 ∨ b = 5) ∧ b-a = u ∧ 6-b = v) ↔
    (u+v = 3 ∨ u+v = 4) ∧ (v = 1 ∨ v = 2) := by
  constructor
  · rintro ⟨a,b,h,k,e,f⟩
    omega
  · intro h
    exact ⟨6-v-u,6-v,by omega,by omega,by omega,by omega⟩

/-- 两次相同间隔只占四种排法的一种。 -/
theorem equally_spaced (a b : Int) (ha : a = 2 ∨ a = 3) (hb : b = 4 ∨ b = 5) :
    b-a = 6-b ↔ a = 2 ∧ b = 4 := by omega

/-- 设先厥五日、随后热五日，允许任意空档。「六日」若在两段之后，
    必不从初厥算起。从热起算的第六日恰是热段之后的第一个日位。 -/
theorem recurrence (first heat review : Int) (separate : first+5 ≤ heat)
    (later : heat+5 ≤ review) :
    review+1 ≠ first+6 ∧ (review+1 = heat+6 ↔ review = heat+5) := by omega

/-- 局部时表的端点。公共顶点须列入相应双方的接口。 -/
def Uses (edges : List (Edge V)) (v : V) : Prop :=
  ∃ e ∈ edges, v = e.source ∨ v = e.target

/-- 任意多份有限时表可在给定接口上共同实现的充要条件。
    每份表单独存在某个接口取值，不足以代替同一组取值。 -/
theorem glue {I : Type v} (parts : I → List (Edge V)) (pins : I → List V)
    (value : V → Int)
    (listed : ∀ i x, x ∈ pins i → Uses (parts i) x)
    (shared : ∀ i j x, i ≠ j → Uses (parts i) x → Uses (parts j) x → x ∈ pins i) :
    (∃ t, ∀ i, Fits (parts i) t ∧ ∀ a ∈ pins i, t a = value a) ↔
    ∀ i, Consistent (parts i) ∧ Compatible (parts i) (pins i) value := by
  constructor
  · rintro ⟨t,h⟩ i
    exact (extension_iff _ _ _).mp ⟨t,h i⟩
  · intro ok
    obtain ⟨localTime,spec⟩ := (Core.fixed (fun i t => Fits (parts i) t ∧
      ∀ a ∈ pins i, t a = value a)).mpr fun i => (extension_iff _ _ _).mpr (ok i)
    -- 从“时表、事件”中删去时表编号。只有同一事件在各处取值一致才有共同日位。
    have unique : Core.Determines (fun z : I × V => Uses (parts z.1) z.2)
        Prod.snd (fun z => localTime z.1 z.2) := by
      rintro ⟨i,a⟩ ⟨j,b⟩ hi hj e
      change a = b at e
      subst b
      by_cases eq : i = j
      · subst j; rfl
      exact ((spec i).2 a (shared i j a eq hi hj)).trans
        ((spec j).2 a (shared j i a (Ne.symm eq) hj hi)).symm
    obtain ⟨t,read⟩ := (Core.recover_iff _ _ _).mpr unique
    have agree (i : I) (a : V) (used : Uses (parts i) a) : t a = localTime i a :=
      read (i,a) used
    refine ⟨t,?_⟩
    intro i
    constructor
    · intro e mem
      unfold Edge.Holds
      rw [agree i _ ⟨e,mem,.inl rfl⟩,agree i _ ⟨e,mem,.inr rfl⟩]
      exact (spec i).1 e mem
    · intro a mem
      exact (agree i a (listed i a mem)).trans ((spec i).2 a mem)

/-- 同一口径的日浅、日深以未知切点分开。给定各观察的可选日区间，
    浅者取下端、深者取上端，恰为检验是否存在切点所需的最宽松选择。 -/
theorem cut_iff (early late : List Int) :
    (∃ c, (∀ i ∈ early, i < c) ∧ (∀ j ∈ late, c ≤ j)) ↔
      ∀ i ∈ early, ∀ j ∈ late, i < j := by
  constructor
  · rintro ⟨c,h,k⟩ i a j b
    exact Int.lt_of_lt_of_le (h i a) (k j b)
  · intro h
    induction early with
    | nil =>
      obtain ⟨b,_,range⟩ := envelope late id
      exact ⟨-b,by simp,fun j m => (range j m).1⟩
    | cons x xs ih =>
      obtain ⟨c,p,q⟩ := ih fun i a => h _ (List.mem_cons_of_mem x a)
      refine ⟨max (x+1) c,?_,?_⟩
      · intro i a
        rcases List.mem_cons.mp a with rfl|tail
        · omega
        · have := p _ tail
          omega
      · intro j m
        have := q j m
        have := h x List.mem_cons_self j m
        omega

/-- 「久」仅试设为达到本语境某个正门槛。任意长的给定持续都不能独自识别门槛。 -/
theorem unknown_length (n : Nat) (positive : 0 < n) :
    (∃ k : Nat, 0 < k ∧ k ≤ n) ∧ (∃ k : Nat, 0 < k ∧ ¬ k ≤ n) :=
  ⟨⟨n,positive,Nat.le_refl _⟩,⟨n+1,by omega,by omega⟩⟩

/-- 只要至少一次未作同指，前后两段便能以不同事件实现。
    两个同指各是一条额外前提；不能因一个可行解就认定原文同指。 -/
theorem opposite (left right : Prop) :
    (∃ a b c d : Int, a < b ∧ c < d ∧ (left → a = d) ∧ (right → b = c)) ↔ ¬(left ∧ right) := by
  constructor
  · rintro ⟨a,b,c,d,h,k,f,g⟩ ⟨l,r⟩
    have := f l
    have := g r
    omega
  · intro n
    by_cases p : left
    · exact ⟨1,2,0,1,by decide,by decide,fun _ => rfl,fun q => False.elim (n ⟨p,q⟩)⟩
    · exact ⟨0,1,1,2,by decide,by decide,fun q => False.elim (p q),fun _ => rfl⟩

/-- 同诊可以同日分先后。给定有限整数日差的任意多次复诊，先后不要求每次跨日。 -/
theorem within_day {day slot : V → Int} {a b : V}
    (same : day a = day b) (before : Earlier day slot a b) :
    slot a < slot b ∧ a ≠ b := by
  have lt : slot a < slot b := by unfold Earlier at before; omega
  exact ⟨lt,fun e => Int.lt_irrefl _ (e ▸ lt)⟩

open MedicalHarness.Global.Joint MedicalHarness.Global.Solver

/-- 裁减有号记录时保留必得项与指定的额外项。每个可用的析取见证都保留。
    若一条已触发的律用到额外项，它的后件也须保留，否则所有前件都能独立推出。 -/
theorem trim_model {rules : List (Law Int)} {choices : List Options.Choice}
    {given m : Int → Prop} (old : Derivations.Model rules choices given m)
    (extra : Int → Prop) (sub : ∀ a, extra a → m a)
    (closed : ∀ r ∈ rules, ∀ a, r.gives = some a → m a → contains m r.needs →
      ∀ b ∈ r.needs, extra b → extra a)
    (keep : ∀ o ∈ choices, ∀ p ∈ o.members, m p.1 → ¬m p.2 → extra p.1) :
    let v a := Derived (· ∈ rules) given a ∨ extra a
    Derivations.Model rules choices given v ∧ ∀ a, v a → m a := by
  let v a := Derived (· ∈ rules) given a ∨ extra a
  have part : ∀ a, v a → m a := fun a h => h.elim (least old.1) (sub a)
  refine ⟨⟨⟨fun a h => Or.inl (.input a h),?_⟩,?_,?_⟩,part⟩
  · intro r hr body
    have ready : contains m r.needs := fun b hb => part b (body b hb)
    obtain ⟨a,e,h⟩ := old.1.2 r hr ready
    refine ⟨a,e,?_⟩
    by_cases left : extra a
    · exact Or.inr left
    exact Or.inl (.step r a hr e fun b hb => (body b hb).resolve_right
      (mt (closed r hr a e h ready b hb) left))
  · exact fun a h k => old.2.1 a (part a h) (part (-a) k)
  · intro o ho trigger
    obtain ⟨p,hp,y,n⟩ := old.2.2 o ho (part _ trigger)
    exact ⟨p,hp,Or.inr (keep o ho p hp y n),mt (part _) n⟩

/-- 对给定时标冲突表反向找齐前件。若这些位置不含真析取的可选成员，
    就可从任何原模型中删去该范围内未被强制的额外取值，同时保留原输入。
    公共取值须作为给证固定，或在该范围外。 -/
theorem time_projection (rules : List (Law Int)) (choices : List Options.Choice)
    (given relevant : Int → Prop)
    (closed : ∀ r ∈ rules, ∀ a, r.gives = some a → relevant a → ∀ b ∈ r.needs, relevant b)
    (outside : ∀ o ∈ choices, ∀ p ∈ o.members, ¬relevant p.1)
    (m : Int → Prop) (old : Derivations.Model rules choices given m) :
    ∃ v, Derivations.Model rules choices given v ∧
      (∀ a, relevant a → (v a ↔ Derived (· ∈ rules) given a)) ∧
      ∀ a, ¬relevant a → (v a ↔ m a) := by
  have cut := trim_model old (fun a => m a ∧ ¬relevant a) (fun _ => And.left)
    (fun r hr a e h _ b hb k => ⟨h,fun rel => k.2 (closed r hr a e rel b hb)⟩)
    (fun o ho p hp y _ => ⟨y,outside o ho p hp⟩)
  exact ⟨_,cut.1,fun _ h => ⟨fun q => q.resolve_right (fun k => k.2 h),Or.inl⟩,
    fun a n => ⟨cut.2 a,fun q => .inr ⟨q,n⟩⟩⟩

/-- 任一旧输入可延拓且避开每对冲突，当且仅当旧表有解且没有整对都可推导。
    这不是逐对各选一个模型；反方向构造同一个满足全部条件的模型。 -/
theorem avoids_iff (rules : List (Law Int)) (choices : List Options.Choice)
    (given relevant : Int → Prop) (bad : Int → Int → Prop)
    (closed : ∀ r ∈ rules, ∀ a, r.gives = some a → relevant a → ∀ b ∈ r.needs, relevant b)
    (outside : ∀ o ∈ choices, ∀ p ∈ o.members, ¬relevant p.1)
    (covers : ∀ a b, bad a b → relevant a ∧ relevant b) :
    (∃ m, Derivations.Model rules choices given m ∧
      ∀ a b, bad a b → ¬(m a ∧ m b)) ↔
    (∃ m, Derivations.Model rules choices given m) ∧
      ∀ a b, bad a b → ¬(Derived (· ∈ rules) given a ∧ Derived (· ∈ rules) given b) := by
  constructor
  · rintro ⟨m,h,clean⟩
    exact ⟨⟨m,h⟩,fun a b k p => clean a b k ⟨least h.1 p.1,least h.1 p.2⟩⟩
  · rintro ⟨⟨m,h⟩,clean⟩
    obtain ⟨v,ok,eq,_⟩ := time_projection rules choices given relevant closed outside m h
    refine ⟨v,ok,?_⟩
    intro a b k p
    have both := covers a b k
    exact clean a b k ⟨(eq a both.1).mp p.1,(eq b both.2).mp p.2⟩

/-- 传到中焦与中焦未治不需要同刻。两个首尾同指与中间不倒行已足以
    排除底本末句在同一条路径上取反向首尾，三项逐一必需。 -/
theorem three_stages (upper middle lower : Prop) :
    (∃ u m n l s e : Int, u < m ∧ n < l ∧ s < e ∧
      (upper → e = u) ∧ (middle → m ≤ n) ∧ (lower → l = s)) ↔
    ¬(upper ∧ middle ∧ lower) := by
  classical
  rw [← triangle_minimal]
  constructor
  · rintro ⟨u,m,n,l,s,e,p,q,r,f,g,h⟩
    exact ⟨s,u,n,fun a => f a ▸ r,fun b => Int.lt_of_lt_of_le p (g b),fun c => h c ▸ q⟩
  · rintro ⟨s,u,n,f,g,h⟩
    refine ⟨u,u+1,n,if lower then s else n+1,s,if upper then u else s+1,
      by omega,?_,?_,fun a => if_pos a,fun b => g b,fun c => if_pos c⟩
    · split
      · exact h ‹lower›
      · omega
    · split
      · exact f ‹upper›
      · omega

/-- 七八日间、未周岁不过七日，若另限不晚于结痂，必须两者都在第七日。
    是否共用病日原点、是否须赶在结痂之前，是两项独立释读。 -/
theorem last_window (visit scab : Int) (window : visit = 7 ∨ visit = 8) (limit : scab ≤ 7) :
    (visit ≤ scab ↔ visit = 7 ∧ scab = 7) ∧ ¬visit < scab := by omega

end MedicalHarness.Unified.EventClock
