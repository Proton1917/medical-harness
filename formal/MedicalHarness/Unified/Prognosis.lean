import Std

/-!
预后只在同一对象、病程、截止时点上核对。输入可以是已满足其余条件的
任意病例。断言以来源行决定是否必须兑现。病程上可以另有生存至某时的证据。
-/
namespace MedicalHarness.Unified.Prognosis

section Outcome
variable {X K C : Type}

/-- 同一组预断可逐案有不同的观察时点。每一肯否证据指明同一个结局所系的对象。 -/
structure Evidence (X K C : Type) where
  death : X → K → C → Prop
  survives : X → K → C → Prop
  seen : X → K → Nat

variable (p : Evidence X K C) (hard : C → Prop) (due : X → C → Nat)

/-- 累计死亡记录单调。所给最后在世时点仍须在任何死亡之前。 -/
def Fits (d : X → K → Nat → Prop) : Prop :=
  (∀ x k t u, t ≤ u → d x k t → d x k u) ∧
  (∀ x k, ¬d x k (p.seen x k)) ∧
  (∀ x k c, hard c → p.death x k c → d x k (due x c)) ∧
  (∀ x k c, hard c → p.survives x k c → ¬d x k (due x c))

def Forced (x : X) (k : K) (t : Nat) : Prop :=
  ∃ c, hard c ∧ p.death x k c ∧ due x c ≤ t

def Possible (x : X) (k : K) (t : Nat) : Prop :=
  p.seen x k < t ∧ ∀ c, hard c → p.survives x k c → due x c < t

def Ordered : Prop :=
  (∀ x k b, hard b → p.death x k b → p.seen x k < due x b) ∧
  (∀ x k a b, hard a → hard b → p.survives x k a → p.death x k b → due x a < due x b)

/-- 每条完整病程都位于两端之间。反向只需另查单调性，故能保留整组查询。 -/
theorem bounds (d : X → K → Nat → Prop) :
    Fits p hard due d ↔
      (∀ x k t u, t ≤ u → d x k t → d x k u) ∧
      (∀ x k t, Forced p hard due x k t → d x k t) ∧
      (∀ x k t, d x k t → Possible p hard due x k t) := by
  constructor
  · rintro ⟨mono, obs, yes, no⟩
    refine ⟨mono, ?_, ?_⟩
    · rintro x k t ⟨c, hc, h, le⟩
      exact mono x k _ t le (yes x k c hc h)
    · intro x k t h
      exact ⟨Nat.lt_of_not_ge fun le => obs x k (mono x k _ _ le h),
        fun c hc s => Nat.lt_of_not_ge fun le => no x k c hc s (mono x k _ _ le h)⟩
  · rintro ⟨mono, lo, hi⟩
    exact ⟨mono, fun x k h => Nat.lt_irrefl _ (hi x k _ h).1,
      fun x k c hc h => lo x k _ ⟨c,hc,h,Nat.le_refl _⟩,
      fun x k c hc h d' => Nat.lt_irrefl _ ((hi x k _ d').2 c hc h)⟩

theorem extremes (ord : Ordered p hard due) :
    Fits p hard due (Forced p hard due) ∧ Fits p hard due (Possible p hard due) := by
  have le : ∀ x k t, Forced p hard due x k t → Possible p hard due x k t := by
    rintro x k t ⟨b, hb, h, gt⟩
    exact ⟨Nat.lt_of_lt_of_le (ord.1 x k b hb h) gt,
      fun a ha s => Nat.lt_of_lt_of_le (ord.2 x k a b ha hb s h) gt⟩
  constructor
  · refine (bounds p hard due _).mpr ⟨?_, fun _ _ _ h => h, le⟩
    rintro x k t u tu ⟨b,hb,h,bt⟩
    exact ⟨b,hb,h,Nat.le_trans bt tu⟩
  · refine (bounds p hard due _).mpr ⟨?_, le, fun _ _ _ h => h⟩
    rintro x k t u tu ⟨ht, h⟩
    exact ⟨Nat.lt_of_lt_of_le ht tu, fun c hc s => Nat.lt_of_lt_of_le (h c hc s) tu⟩

theorem compatible_iff : (∃ d, Fits p hard due d) ↔ Ordered p hard due := by
  constructor
  · rintro ⟨d,h⟩
    have hi := ((bounds p hard due d).mp h).2.2
    exact ⟨fun x k b hb de => (hi x k _ (h.2.2.1 x k b hb de)).1,
      fun x k a b ha hb su de => (hi x k _ (h.2.2.1 x k b hb de)).2 a ha su⟩
  · exact fun ord => ⟨_, (extremes p hard due ord).1⟩

/-- 即便预断本身确定，未承诺兑现就不能据此指定病人最后所见以后的死亡。 -/
theorem forecast_gap (x : X) (k : K) (t : Nat) (later : p.seen x k < t) :
    ∃ d e, Fits p (fun _ => False) due d ∧ Fits p (fun _ => False) due e ∧
      ¬d x k t ∧ e x k t := by
  have h : Ordered p (fun _ => False) due :=
    ⟨fun _ _ _ hc => hc.elim, fun _ _ _ _ hc => hc.elim⟩
  obtain ⟨lo,hi⟩ := extremes p _ due h
  exact ⟨_,_,lo,hi,fun ⟨_,f,_⟩ => f, later,fun _ f => f.elim⟩

/-- 边只依据共同前件，不由预断兑现与否倒推。 -/
def Edge (a b : C) := ∃ x k, p.survives x k a ∧ p.death x k b

theorem one_horizon (t : Nat) (past : ∀ x k, p.seen x k < t) :
    (∃ d, Fits p hard (fun _ _ => t) d) ↔
      ∀ a b, Edge p a b → hard a → hard b → False := by
  rw [compatible_iff]
  constructor
  · rintro h a b ⟨x,k,s,d⟩ ha hb
    exact Nat.lt_irrefl _ (h.2 x k a b ha hb s d)
  · intro h
    exact ⟨fun x k _ _ _ => past x k, fun x k a b ha hb s d =>
      (h a b ⟨x,k,s,d⟩ ha hb).elim⟩

/-- 两个相反的先后约束可来自不同病例。按篇固定时限时仍然相撞。 -/
theorem opposite_cases (a b : C) (ab : Edge p a b) (ba : Edge p b a)
    (ha : hard a) (hb : hard b) :
    ¬∃ t : C → Nat, ∃ d, Fits p hard (fun _ c => t c) d := by
  rintro ⟨t,d,h⟩
  obtain ⟨x,k,s,u⟩ := ab
  obtain ⟨y,l,r,v⟩ := ba
  have ord := (compatible_iff p hard _).mp ⟨d,h⟩
  exact Nat.lt_asymm (ord.2 x k a b ha hb s u) (ord.2 y l b a hb ha r v)

/-- 一条原文的两支各有实例，可以是不同病例。 -/
def Both (c : C) : Prop := (∃ x k, p.death x k c) ∧ (∃ x k, p.survives x k c)

/-- 各条内部对举互斥，每两条双向预断的异向前件却可在两例中分别同立。
    在这种条件下，同一起算、逐条固定任意截止点，也只能保留一条双向强读。
    反方向构造同时保留其余所有单向条，只用三个时点。 -/
theorem one_dual_iff (zero : ∀ x k, p.seen x k = 0)
    (apart : ∀ c, ¬Edge p c c)
    (cross : ∀ a b, Both p a → Both p b → a ≠ b → Edge p a b) :
    (∃ t : C → Nat, ∃ d, Fits p hard (fun _ c => t c) d) ↔
      ∀ a b, hard a → hard b → Both p a → Both p b → a = b := by
  constructor
  · intro fit a b ha hb da db
    apply Classical.byContradiction
    intro ne
    exact opposite_cases p hard a b (cross a b da db ne)
      (cross b a db da (Ne.symm ne)) ha hb fit
  · intro only
    classical
    let t := fun c => if ∃ x k, p.death x k c then
      (if ∃ x k, p.survives x k c then 2 else 3) else 1
    refine ⟨t, (compatible_iff p hard _).mpr ⟨?_,?_⟩⟩
    · intro x k b _ _
      rw [zero]
      change 0 < t b
      unfold t
      split <;> first | decide | split <;> decide
    · intro x k a b ha hb sa db
      have sa' : ∃ y l, p.survives y l a := ⟨x,k,sa⟩
      have db' : ∃ y l, p.death y l b := ⟨x,k,db⟩
      change t a < t b
      by_cases da : ∃ y l, p.death y l a
      · have ns : ¬∃ y l, p.survives y l b := by
          intro sb
          have eq := only a b ha hb ⟨da,sa'⟩ ⟨db',sb⟩
          exact apart b ⟨x,k,eq ▸ sa,db⟩
        simp [t,da,sa',db',ns]
      · simp [t,da,db']
        split <;> decide

end Outcome

section Delay
variable {C : Type}

/-- 一条比较从源行的等待时间加上该案的生存断言起点，经严格早于，
    再扣除另一条断死起点。用自然数截断，最低允许追加零个时段。 -/
structure Schedule (C : Type) where
  floor : C → Nat
  step : C → C → Nat → Nat → Prop

variable (s : Schedule C)

def Accept (delay : C → Nat) : Prop :=
  (∀ c, s.floor c ≤ delay c) ∧
  (∀ a b u v, s.step a b u v → u + delay a < v + delay b)

/-- 可沿不同病例的共现关系连续传递对公共等待时间的下界。 -/
inductive Need : C → Nat → Prop
  | start (c : C) : Need c (s.floor c)
  | next {a b : C} {u v n : Nat} : Need a n → s.step a b u v →
      Need b (u + n + 1 - v)

theorem lower {delay : C → Nat} (h : Accept s delay) {b n} (p : Need s b n) :
    n ≤ delay b := by
  induction p with
  | start c => exact h.1 c
  | @next a b u v n _ edge ih =>
    have := h.2 a b u v edge
    omega

private theorem last_number (P : Nat → Prop) (bound : Nat)
    (h : ∃ n, n ≤ bound ∧ P n) :
    ∃ m, P m ∧ ∀ i, i ≤ bound → P i → i ≤ m := by
  induction bound with
  | zero =>
    obtain ⟨n,_,sn⟩ := h
    exact ⟨n,sn,by intros; omega⟩
  | succ k ih =>
    by_cases yes : P (k + 1)
    · exact ⟨k+1,yes,fun _ le _ => le⟩
    obtain ⟨n,hn,sn⟩ := h
    have ne : n ≠ k + 1 := fun eq => yes (eq ▸ sn)
    obtain ⟨m,hm,g⟩ := ih ⟨n,by omega,sn⟩
    refine ⟨m,hm,?_⟩
    intro i le si
    have ni : i ≠ k+1 := fun eq => yes (eq ▸ si)
    exact g i (by omega) si

/-- 任意行集、任意多例的最小公共等待时间。没有整体上界时，逐行有界即够。 -/
theorem earliest_iff :
    (∃ delay, Accept s delay ∧ ∀ other, Accept s other → ∀ c, delay c ≤ other c) ↔
      ∀ c, ∃ limit, ∀ n, Need s c n → n ≤ limit := by
  constructor
  · rintro ⟨d,ok,_⟩ c
    exact ⟨d c,fun _ p => lower s ok p⟩
  · intro h
    have largest (c : C) : ∃ m, Need s c m ∧ ∀ i, Need s c i → i ≤ m := by
      obtain ⟨bound,le⟩ := h c
      obtain ⟨m,hm,g⟩ := last_number (Need s c) bound
        ⟨s.floor c,le _ (.start c),.start c⟩
      exact ⟨m,hm,fun i p => g i (le i p) p⟩
    let d := fun c => Classical.choose (largest c)
    have spec (c : C) : Need s c (d c) ∧ ∀ i, Need s c i → i ≤ d c :=
      Classical.choose_spec (largest c)
    refine ⟨d, ⟨fun c => (spec c).2 _ (.start c),?_⟩,
      fun other ok c => lower s ok (spec c).1⟩
    intro a b u v edge
    have := (spec b).2 _ (.next (spec a).1 edge)
    omega

/-- 同起点时，多一条边至少多等一格。三处条文的两段约束各自可用两格，
    合用至少三格。 -/
theorem three_slots (a b c : C) (ab : s.step a b 0 0) (bc : s.step b c 0 0)
    (initial : 0 < s.floor a) (d : C → Nat) (ok : Accept s d) : 3 ≤ d c := by
  have x := ok.1 a
  have y := ok.2 a b 0 0 ab
  have z := ok.2 b c 0 0 bc
  omega

end Delay

section Link
variable {X K C : Type} (p : Evidence X K C) (hard : C → Prop)
  (origin : X → C → Nat)

/-- 仅对同一人同一病程的两条硬预断提出先后约束，起点可因施术与复诊而异。 -/
def comparison (floor : C → Nat) : Schedule C where
  floor := floor
  step a b u v := hard a ∧ hard b ∧ ∃ x k, p.survives x k a ∧ p.death x k b ∧
    origin x a = u ∧ origin x b = v

theorem schedule_iff (floor delay : C → Nat)
    (past : ∀ x k b, hard b → p.death x k b → p.seen x k < origin x b + floor b) :
    Accept (comparison p hard origin floor) delay ↔
      (∀ c, floor c ≤ delay c) ∧
      ∃ d, Fits p hard (fun x c => origin x c + delay c) d := by
  rw [compatible_iff]
  constructor
  · rintro ⟨lo,hi⟩
    refine ⟨lo,?_,?_⟩
    · intro x k b hb h
      exact Nat.lt_of_lt_of_le (past x k b hb h) (Nat.add_le_add_left (lo b) _)
    · intro x k a b ha hb su de
      exact hi a b _ _ ⟨ha,hb,x,k,su,de,rfl,rfl⟩
  · rintro ⟨lo,_,hi⟩
    refine ⟨lo,?_⟩
    rintro a b _ _ ⟨ha,hb,x,k,su,de,rfl,rfl⟩
    exact hi x k a b ha hb su de

/-- 跨例反序不排除以各次复诊为起点。两例分别先有生断、后有死断，
    将两边都从各自复诊再等一格，即可使用同一规则。 -/
theorem different_origins :
    ∃ (e : Evidence Bool Unit Bool) (o : Bool → Bool → Nat),
      Edge e true false ∧ Edge e false true ∧
      (∃ d, Fits e (fun _ => True) (fun x c => o x c + 1) d) ∧
      ¬∃ t : Bool → Nat, ∃ d, Fits e (fun _ => True) (fun _ c => t c) d := by
  let e : Evidence Bool Unit Bool := ⟨fun x _ c => c ≠ x, fun x _ c => c = x,
    fun _ _ => 1⟩
  let o := fun (x c : Bool) => if c = x then 0 else 1
  have tf : Edge e true false := ⟨true,(),rfl,by decide⟩
  have ft : Edge e false true := ⟨false,(),rfl,by decide⟩
  refine ⟨e,o,tf,ft,?_,opposite_cases e (fun _ => True) _ _ tf ft trivial trivial⟩
  apply (compatible_iff _ _ _).mpr
  constructor
  · intro x k b _ de
    change b ≠ x at de
    change 1 < o x b + 1
    simp [o,de]
  · intro x k a b _ _ su de
    change a = x at su
    change b ≠ x at de
    simp [o,su,de]

end Link

section Coding
variable {A : Type} (bad : (A → Prop) → Prop) (a : A)

def drop (s : A → Prop) (x : A) : A → Prop := fun y => s y ∧ y ≠ x

/-- 单调障碍中逐撤每项都可解即为包含极小。 -/
def Critical (s : A → Prop) :=
  bad s ∧ ∀ x, s x → ¬bad (drop s x)

/-- 一项观察可直给，也可由同诊的语境和另一种写法合给。两项原来都在输入表，
    此处仅抽掉对其余冲突没有独立作用的两个坐标。 -/
def readAs (s : A → Prop) (context alternate : Prop) : A → Prop :=
  fun x => s x ∨ (x = a ∧ context ∧ alternate)

def CriticalPair (s : A → Prop) (c b : Prop) :=
  bad (readAs a s c b) ∧
  (∀ x, s x → ¬bad (readAs a (drop s x) c b)) ∧
  (c → ¬bad (readAs a s False b)) ∧
  (b → ¬bad (readAs a s c False))

/-- 两个新给项只有合用才生效。新极小组恰好以这两项换掉旧极小组中的 a。
    实表须另外核对适用域、其他后继及输入合法性，包括直给肯否非法的情形。 -/
theorem replacement_iff (s : A → Prop) (c b : Prop) :
    CriticalPair bad a s c b ↔
      (¬c ∧ ¬b ∧ Critical bad s) ∨
      (c ∧ b ∧ ¬s a ∧ Critical bad (fun x => s x ∨ x = a)) := by
  unfold CriticalPair readAs
  by_cases hc : c <;> by_cases hb : b
  · simp only [Critical, hc, hb, and_true, true_and, and_false, false_and, or_false,
      false_or, not_true_eq_false, true_implies]
    have remove (hs : ¬s a) : drop (fun x => s x ∨ x = a) a = s := by
      funext x
      by_cases h : x = a <;> simp [drop,h,hs]
    have commute (x : A) (ne : x ≠ a) :
        (fun y => drop s x y ∨ y = a) = drop (fun y => s y ∨ y = a) x := by
      funext y
      by_cases h : y = a <;> simp [drop,h,Ne.symm ne]
    constructor
    · rintro ⟨k,h,safe,_⟩
      have hs : ¬s a := by
        intro sa
        have eq : (fun x => s x ∨ x = a) = s := by
          funext x
          by_cases e : x = a <;> simp [e,sa]
        exact safe (eq ▸ k)
      refine ⟨hs,k,?_⟩
      intro x hx
      by_cases e : x = a
      · rw [e, remove hs]
        exact safe
      · rw [← commute x e]
        exact h x (hx.resolve_right e)
    · rintro ⟨hs,k,h⟩
      have safe := h a (.inr rfl)
      rw [remove hs] at safe
      refine ⟨k,?_,safe,safe⟩
      intro x sx
      have ne : x ≠ a := fun e => hs (e ▸ sx)
      rw [commute x ne]
      exact h x (.inl sx)
  · simp [hc,hb]
    exact fun h _ => h
  · simp [hc,hb]
    exact fun h _ => h
  · simp [Critical,hc,hb]

end Coding
end MedicalHarness.Unified.Prognosis
