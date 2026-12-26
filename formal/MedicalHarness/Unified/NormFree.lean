import MedicalHarness.Global.Solver.Options

/-! 同一次选择中的许可或建议，与另一项禁止是否互斥，可以逐对规定。
    有向闭包先于选择。任何读法都须另核同项肯否，不能改写成两种语气。 -/
namespace MedicalHarness.Unified.NormFree
open Global Global.Joint
open Global.Solver.Options (Choice)

abbrev Pair := Int × Int
abbrev Truth := Int → Prop

/-- 只考察两个判断的真假且保留原来三种相容取值时，
    所有二元关系都只剩「是否也准许两者同真」一个自由度。 -/
theorem binary_policy (r : Prop → Prop → Prop)
    (preserve : ∀ x y, ¬(x ∧ y) → r x y) (a b : Prop) :
    r a b ↔ (¬r True True → a → ¬b) := by
  by_cases h : a ∧ b
  · rw [propext (iff_true_intro h.1),propext (iff_true_intro h.2)]
    simp
  exact ⟨fun _ _ x y => h ⟨x,y⟩, fun _ => preserve _ _ h⟩

/-- 按实参登记各候选。非规范选择以所选项的明否为阻挡。 -/
def member (ops : Choice → Prop) (x : Int) :=
  ∃ o, ops o ∧ ∃ p ∈ o.members, p.1 = x

/-- 从原表暂取出二元互斥和各析取的「全部被阻挡」律。
    余下规则不使用选择结果作前提。受阻项和触发项均不会因补选而改变。 -/
structure Scope (R : Law Int → Prop) (ops : Choice → Prop) (pairs : Pair → Prop) : Prop where
  terminal : ∀ r, R r → ∀ x ∈ r.needs, ¬ member ops x
  stable : ∀ o, ops o → ¬member ops o.trigger
  listed : ∀ o, ops o → ∀ p ∈ o.members, pairs p
  outside : ∀ p, pairs p → ¬member ops p.2
  unique : ∀ p q, pairs p → pairs q → p.1 = q.1 → p.2 = q.2
  separate : ∀ x, member ops x → ¬member ops (-x)

variable {R : Law Int → Prop} {O : Choice → Prop} {P : Pair → Prop}
variable {E F : Pair → Prop} {m s : Truth}

/-- E p 表示本次解释确实要求这两个判断互斥。 -/
def excludes (P E : Pair → Prop) (m : Truth) :=
  ∀ p, P p → E p → m p.1 → ¬m p.2

def free (E : Pair → Prop) (m : Truth) (p : Pair) := E p → ¬m p.2

def available (O : Choice → Prop) (E : Pair → Prop) (m : Truth) :=
  ∀ o, O o → m o.trigger → ∃ p ∈ o.members, free E m p

def realizes (O : Choice → Prop) (m : Truth) :=
  ∀ o, O o → m o.trigger → ∃ p ∈ o.members, m p.1

def valid (R : Law Int → Prop) (O : Choice → Prop) (P E : Pair → Prop)
    (s m : Truth) :=
  fits R s m ∧ Replay.consistent m ∧ excludes P E m ∧ realizes O m

/-- 补入所有未受阻挡的候选，只作为存在见证。 -/
def fill (O : Choice → Prop) (E : Pair → Prop) (m : Truth) (x : Int) :=
  m x ∨ ∃ o, O o ∧ m o.trigger ∧ ∃ p ∈ o.members, free E m p ∧ p.1 = x

theorem unchanged {x : Int} (outside : ¬member O x) (h : fill O E m x) : m x := by
  rcases h with h | ⟨o,ho,_,p,hp,_,eq⟩
  · exact h
  · exact False.elim (outside ⟨o,ho,p,hp,eq⟩)

theorem completion (shape : Scope R O P) (base : fits R s m)
    (sign : Replay.consistent m) (clean : ∀ x, member O x → ¬m (-x))
    (pairs : excludes P E m) (choices : available O E m) :
    valid R O P E s (fill O E m) := by
  refine ⟨⟨fun a ha => .inl (base.1 a ha), ?_⟩, ?_, ?_, ?_⟩
  · intro r hr active
    obtain ⟨x, hx, yes⟩ := base.2 r hr fun y hy =>
      unchanged (shape.terminal r hr y hy) (active y hy)
    exact ⟨x,hx,.inl yes⟩
  · intro x hx hn
    by_cases h : member O x
    · exact clean x h (unchanged (shape.separate x h) hn)
    · have old := unchanged h hx
      by_cases n : member O (-x)
      · exact clean (-x) n (by simpa using old)
      exact sign x old (unchanged n hn)
  · intro p hp on a b
    have old := unchanged (shape.outside p hp) b
    rcases a with a | ⟨o,ho,_,q,hq,hf,eq⟩
    · exact pairs p hp on a old
    have same : q = p := Prod.ext eq (shape.unique q p (shape.listed o ho q hq) hp eq)
    exact (show free E m p from same ▸ hf) on old
  · intro o ho trigger
    have old := unchanged (shape.stable o ho) trigger
    obtain ⟨p, hp, hf⟩ := choices o ho old
    exact ⟨p,hp,.inr ⟨o,ho,old,p,hp,hf,rfl⟩⟩

/-- 精确可解判据。单对互斥和整项析取的阻挡须同时检查。 -/
theorem feasible_iff (shape : Scope R O P)
    (clean : ∀ x, member O x → ¬Derived R s (-x)) :
    (∃ v, valid R O P E s v) ↔
    Safe R s ∧ Replay.consistent (Derived R s) ∧ excludes P E (Derived R s) ∧
      available O E (Derived R s) := by
  constructor
  · rintro ⟨v,fit,sign,pairs,chosen⟩
    refine ⟨(joint_iff _ _).mp ⟨v,fit⟩,
      fun x a b => sign x (least fit a) (least fit b),
      fun p hp on a b => pairs p hp on (least fit a) (least fit b), ?_⟩
    intro o ho trigger
    obtain ⟨p,hp,a⟩ := chosen o ho (least fit trigger)
    exact ⟨p,hp,fun on b => pairs p (shape.listed o ho p hp) on a (least fit b)⟩
  · rintro ⟨safe,sign,pairs,choices⟩
    exact ⟨_,completion shape (canonical safe) sign clean pairs choices⟩

/-- 任意一对规范撤去时同一模型仍成立，析取成员也保留。
    这里不改变有向前件、明否、输入以及同次关系。 -/
theorem relax (sub : ∀ p, E p → F p) (h : valid R O P F s m) :
    valid R O P E s m :=
  ⟨h.1,h.2.1,fun p hp e => h.2.2.1 p hp (sub p e),h.2.2.2⟩

/-- 若已有肯否反证，则任意新语气、优先级或解释语言只要仍能投回该片段，
    都不能为此例提供一致的解释。无需新理论也有最小闭包。 -/
theorem persistent {A : Type} {ok : A → Prop} (read : A → Truth)
    (preserve : ∀ v, ok v → fits R s (read v) ∧ Replay.consistent (read v))
    {x : Int} (yes : Derived R s x) (no : Derived R s (-x)) :
    ¬∃ v, ok v := by
  rintro ⟨v,h⟩
  obtain ⟨fit,sign⟩ := preserve v h
  exact sign x (least fit yes) (least fit no)

/-- 旧极小输入中仅一对相冲而没有任何整项阻挡时，
    这份输入能否补全恰好读出该开关。 -/
theorem single_switch (shape : Scope R O P)
    (clean : ∀ x, member O x → ¬Derived R s (-x))
    (ok : Safe R s) (sign : Replay.consistent (Derived R s))
    (openChoice : available O (fun _ => True) (Derived R s))
    (i : Pair) (listed : P i) (a : Derived R s i.1) (b : Derived R s i.2)
    (sole : ∀ p, P p → Derived R s p.1 → Derived R s p.2 → p = i) :
    (∃ v, valid R O P E s v) ↔ ¬E i := by
  rw [feasible_iff shape clean]
  refine ⟨fun h on => h.2.2.1 i listed on a b, fun off => ⟨ok,sign,?_,?_⟩⟩
  · intro p hp on x y
    exact off (sole p hp x y ▸ on)
  · intro o ho trigger
    obtain ⟨p,hp,h⟩ := openChoice o ho trigger
    exact ⟨p,hp,fun _ => h trivial⟩

/-- 固定同一外给输入。若所有不可辨对能共同满足，且每个已触发的析取
    要么总有未被挡住的成员，要么仅涉及可辨对，可解性只依赖可辨对。 -/
theorem effective_transfer (shape : Scope R O P)
    (clean : ∀ x, member O x → ¬Derived R s (-x))
    (live : Pair → Prop) (same : ∀ p, live p → (E p ↔ F p))
    (inert : excludes P (fun p => ¬live p) (Derived R s))
    (options : ∀ o, O o → Derived R s o.trigger →
      (∃ p ∈ o.members, ¬Derived R s p.2) ∨ (∀ p ∈ o.members, live p))
    (yes : ∃ v, valid R O P E s v) : ∃ v, valid R O P F s v := by
  rw [feasible_iff shape clean] at yes ⊢
  refine ⟨yes.1,yes.2.1,?_,?_⟩
  · intro p hp on
    by_cases h : live p
    · exact yes.2.2.1 p hp ((same p h).mpr on)
    exact inert p hp h
  · intro o ho trigger
    rcases options o ho trigger with ⟨p,hp,k⟩ | allLive
    · exact ⟨p,hp,fun _ => k⟩
    obtain ⟨p,hp,freeP⟩ := yes.2.2.2 o ho trigger
    exact ⟨p,hp,fun h => freeP ((same p (allLive p hp)).mpr h)⟩

/-- 两条直断同时对齐。湿在上焦、药伤与中阳不虚取同一内陷判断；
    或分书各有完整前件，取同一个患者结局。两端都不要求规范律。 -/
theorem opposed (fit : fits R s m) (sign : Replay.consistent m)
    (pos neg : List Int) (out : Int)
    (yes : R ⟨pos,some out⟩) (no : R ⟨neg,some (-out)⟩)
    (first : contains s pos) (second : contains s neg) : False := by
  have posTrue : Derived R s out :=
    .step _ _ yes rfl (fun x hx => .input x (first x hx))
  have negTrue : Derived R s (-out) :=
    .step _ _ no rfl (fun x hx => .input x (second x hx))
  exact sign _ (least fit posTrue) (least fit negTrue)

/-- 把预后理解为至时点 t 为止的死亡。保留单调性时，
    一条预后断死、另一条断不死能共存，恰当后者的截止时间更早。 -/
theorem outcome_windows (death survival : Nat) :
    (∃ diedBy : Nat → Prop, (∀ t u, t ≤ u → diedBy t → diedBy u) ∧
      diedBy death ∧ ¬diedBy survival) ↔ survival < death := by
  constructor
  · rintro ⟨_,mono,yes,no⟩
    exact Nat.lt_of_not_ge fun le => no (mono _ _ le yes)
  · intro lt
    exact ⟨fun t => death ≤ t,fun _ _ u h => Nat.le_trans h u,
      Nat.le_refl _,Nat.not_le.mpr lt⟩

section Domain
variable {I X : Type}

/-- 在输入中同时保留每个可分辨开关的独立证据，就能从全部可解性恢复这些开关。
    反向的依赖性前提要对整个域查，不能只对这些证据查。 -/
def agree (D : X → Prop) (solve : (I → Prop) → X → Prop) (a b : I → Prop) :=
  ∀ x, D x → (solve a x ↔ solve b x)

theorem distinguish (D : X → Prop) (solve : (I → Prop) → X → Prop)
    (live : I → Prop)
    (one : ∀ i, live i → ∃ x, D x ∧ ∀ a, solve a x ↔ ¬a i)
    (only : ∀ a b, (∀ i, live i → (a i ↔ b i)) → agree D solve a b)
    (a b : I → Prop) :
    agree D solve a b ↔ ∀ i, live i → (a i ↔ b i) := by
  refine ⟨?_,only a b⟩
  intro same i hi
  obtain ⟨x,hx,test⟩ := one i hi
  have contra := (test a).symm.trans ((same x hx).trans (test b))
  exact ⟨fun h => Classical.byContradiction fun n => contra.mpr n h,
         fun h => Classical.byContradiction fun n => contra.mp n h⟩

/-- 无损保留所有最宽松输入的最大开关集。可以共同保留需独立回验；
    单项未发现反例不足以充当这个前提。 -/
theorem greatest (D : X → Prop) (solve : (I → Prop) → X → Prop) (keep : I → Prop)
    (mono : ∀ a b : I → Prop, (∀ i, a i → b i) → ∀ x, solve b x → solve a x)
    (joint : agree D solve keep (fun _ => False))
    (witness : ∀ i, ¬keep i → ∃ x, D x ∧ solve (fun _ => False) x ∧ ¬solve (· = i) x)
    (a : I → Prop) :
    agree D solve a (fun _ => False) ↔ ∀ i, a i → keep i := by
  constructor
  · intro h i ha
    apply Classical.byContradiction
    intro n
    obtain ⟨x,hx,h0,h1⟩ := witness i n
    exact h1 (mono (· = i) a (by rintro _ rfl; exact ha) x ((h x hx).mpr h0))
  · intro sub x hx
    exact ⟨mono _ _ (fun _ => False.elim) x,
      fun h => mono _ _ sub x ((joint x hx).mpr h)⟩
end Domain


/-- 只计二值回答。允许下一题取决于前面答了什么，较短的记录补足至最坏长度。 -/
def strings : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (strings n).map (false :: ·) ++ (strings n).map (true :: ·)

theorem count_strings (n : Nat) : (strings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [strings,ih,Nat.pow_succ,Nat.mul_two]

theorem no_repeat (n : Nat) : (strings n).Nodup := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings,List.nodup_append]
    have prefixAll (b : Bool) : ((strings n).map (b :: ·)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) ih
    refine ⟨prefixAll _, prefixAll _,?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp

theorem listed_string (v : List Bool) (n : Nat) (size : v.length = n) : v ∈ strings n := by
  subst n
  induction v with
  | nil => simp [strings]
  | cons b v ih =>
    cases b <;> simp [strings,ih]

theorem capacity (u v : List (List Bool)) (nodup : u.Nodup)
    (inside : ∀ x ∈ u, x ∈ v) : u.length ≤ v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nodup
    have head := inside a (by simp)
    have sub : ∀ x ∈ u, x ∈ v.erase a := by
      intro x hx
      have neq : x ≠ a := fun eq => fresh (eq ▸ hx)
      exact (List.mem_erase_of_ne neq).mpr (inside x (by simp [hx]))
    have h := ih _ distinct sub
    rw [List.length_erase_of_mem head] at h
    cases v with
    | nil => simp at head
    | cons => simp at h ⊢; omega

/-- 若 n 个可辨开关任取，任何能区分全部回答域的二值问法最坏至少要问 n 次。 -/
theorem query_bound (n k : Nat) (answers : List Bool → List Bool)
    (size : ∀ v ∈ strings n, (answers v).length = k)
    (separates : ∀ u ∈ strings n, ∀ v ∈ strings n, answers u = answers v → u = v) :
    n ≤ k := by
  have distinct : ((strings n).map answers).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun ha hb ne eq => ne (separates _ ha _ hb eq)) (no_repeat n)
  have subsetAll : ∀ x ∈ (strings n).map answers, x ∈ strings k := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact listed_string _ _ (size v hv)
  have h := capacity _ _ distinct subsetAll
  rw [List.length_map,count_strings,count_strings] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end MedicalHarness.Unified.NormFree
