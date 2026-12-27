import MedicalHarness.Unified.Transmission
import MedicalHarness.Unified.Rounds

/-! 平行条文的来源、整律及作用域。位置不充当病人属性。
以下定理处理给定解释所产生的单向约束，异文及引述者的采纳另给。 -/
namespace MedicalHarness.Unified.Reuse

open Global Global.Joint

variable {A L O : Type}

/-- 使用旧的转引关系，按问题是整条律的情形取忘掉出处后的结果。 -/
def Sent (d : Transmission.Register L (Law A) O)
    (use : L → Law A → Prop) (sites : L → Prop) (r : Law A) :=
  ∃ origin, Transmission.Applied d r origin sites use

/-- 给足一条律的前件时，随有号证据增加而保持的问题只须在最小模型上查一次。
    此处也允许问题恒假，空后件据此检验前件能否实现。 -/
private theorem on_closure (rules : Law A → Prop) (needs : List A)
    (P : (A → Prop) → Prop) (up : Irredundance.Queries.increasing P) :
    (∀ m, fits rules (· ∈ needs) m → P m) ↔
      (Safe rules (· ∈ needs) → P (Derived rules (· ∈ needs))) :=
  ⟨fun h ok => h _ (canonical ok), fun h m hm =>
    up _ m (fun _ => least hm) (h ((joint_iff _ _).mp ⟨m,hm⟩))⟩

/-- 对所有初始资料和全部赋值，少一批来源后保持模型不变的充要条件。
    把每条待回收的律的全部前件放入较小系统。若仍可满足，就必须有正向证明。
    即使没有字面相同的律，其他路径也可能已经给出该证明。 -/
theorem preservation_iff (small big : Law A → Prop) (sub : ∀ r, small r → big r) :
    (∀ (input m : A → Prop), fits small input m ↔ fits big input m) ↔
    ∀ r, big r → Safe small (· ∈ r.needs) →
      ∃ a, r.gives = some a ∧ Derived small (· ∈ r.needs) a := by
  have test (r : Law A) := on_closure small r.needs
    (fun m => ∃ a, r.gives = some a ∧ m a)
    (fun _ _ sub ⟨a,e,h⟩ => ⟨a,e,sub a h⟩)
  constructor
  · intro h r hr
    exact (test r).mp fun m hm => ((h _ m).mp hm).2 r hr hm.1
  · intro h input m
    constructor
    · intro hm
      refine ⟨hm.1, ?_⟩
      intro r hr ready
      exact (test r).mpr (h r hr) m ⟨ready,hm.2⟩
    · exact fun hm => ⟨hm.1, fun r hr => hm.2 r (sub r hr)⟩

theorem after_deletion (d : Transmission.Register L (Law A) O)
    (use : L → Law A → Prop) (keep all : L → Prop) (sub : ∀ l, keep l → all l) :
    (∀ (input m : A → Prop), fits (Sent d use keep) input m ↔ fits (Sent d use all) input m) ↔
    ∀ r, Sent d use all r → Safe (Sent d use keep) (· ∈ r.needs) →
      ∃ a, r.gives = some a ∧ Derived (Sent d use keep) (· ∈ r.needs) a := by
  apply preservation_iff
  rintro r ⟨o,l,h,f,u⟩
  exact ⟨o,l,sub l h,f,u⟩

/-- 有独立的前件见证，却失去一条正向证明时，给出不能扩充的同一赋值。 -/
theorem lost_support (small big : Law A → Prop) (r : Law A) (target : A)
    (sent : big r) (out : r.gives = some target) (ok : Safe small (· ∈ r.needs))
    (lost : ¬Derived small (· ∈ r.needs) target) :
    ∃ m, fits small (· ∈ r.needs) m ∧ ¬m target ∧ ¬fits big (· ∈ r.needs) m := by
  refine ⟨_,canonical ok,lost,?_⟩
  intro h
  obtain ⟨a,e,p⟩ := h.2 r sent (fun x hx => Derived.input _ hx)
  exact lost (Option.some.inj (e.symm.trans out) ▸ p)

/-- 比较同后件两律，先停用待比的两律。给足甲的前件后，乙能否在每个模型中
    启动，取决于背景下能否推出乙的所有前件。要求甲前件在背景下有例。 -/
theorem forward_test (bg : Law A → Prop) (a b : List A) (ok : Safe bg (· ∈ a)) :
    (∀ m, fits bg (· ∈ a) m → contains m b) ↔ contains (Derived bg (· ∈ a)) b := by
  rw [on_closure bg a (fun m => contains m b) (fun _ _ sub h x hx => sub x (h x hx))]
  exact ⟨fun h => h ok,fun h _ => h⟩

/-! 固定同一人、同一次太阳中热、脉微弱及身热疼重的记录。
0、1 从伤寒或金匮称名转入太阳中暍范围。2 至 5 投影汗、恶寒、身热、渴。
6 至 8 在该范围拆出身热、身痛、身重。这九个数只是开关位置。 -/
abbrev Links := Fin 9 → Prop

def scope (k : Links) := k 0 ∨ k 1

def heat (k : Links) := k 4 ∨ (scope k ∧ k 6)

def first (k : Links) := k 2 ∧ k 3 ∧ heat k ∧ k 5
def second (k : Links) := scope k ∧ heat k ∧ k 7 ∧ k 8

/-- a、b 是《金匮》2.26、2.27 的所主记录，u 是吴氏上焦篇二十三的“可”。
    x、y 是共同的中暍范围及身热判断，在所有用途上各使用一个值。 -/
def Model (k : Links) (x y a b u : Prop) :=
  (k 0 → x) ∧ (k 1 → x) ∧ (k 4 → y) ∧ (x → k 6 → y) ∧
  (k 2 → k 3 → y → k 5 → a) ∧ (x → y → k 7 → k 8 → b) ∧ (x → u)

theorem canonical_model (k : Links) :
    Model k (scope k) (heat k) (first k) (second k) (scope k) :=
  ⟨Or.inl,Or.inr,Or.inl,fun x b => .inr ⟨x,b⟩,
   fun s c h t => ⟨s,c,h,t⟩,fun x y p w => ⟨x,y,p,w⟩,id⟩

/-- 三个问题的联合回答。只要求包含必要判断，未记不等于否定。 -/
theorem exact_answers (k : Links) (a b u : Prop) :
    (∃ x y, Model k x y a b u) ↔ ((first k → a) ∧ (second k → b) ∧ (scope k → u)) := by
  constructor
  · rintro ⟨x,y,d,e,h,v,f,g,l⟩
    have sx : scope k → x := fun z => z.elim d e
    have hy : heat k → y := fun z => z.elim h (fun r => v (sx r.1) r.2)
    exact ⟨fun r => f r.1 r.2.1 (hy r.2.2.1) r.2.2.2,
           fun r => g (sx r.1) (hy r.2.1) r.2.2.1 r.2.2.2,fun z => l (sx z)⟩
  · rintro ⟨f,g,l⟩
    obtain ⟨d,e,h,v,p,q,u⟩ := canonical_model k
    exact ⟨scope k,heat k,d,e,h,v,fun s c y t => f (p s c y t),
      fun x y a b => g (q x y a b),fun z => l (u z)⟩

/-- 两处称名任一路已够。取消其中一个位置与取消整项解释会得到不同结果。 -/
theorem no_isolated_second (k : Links) :
    (∀ x y a b u, Model k x y a b u → b) →
    (∀ x y a b u, Model k x y a b u → u) := by
  intro h x y a b u m
  exact ((exact_answers k a b u).mp ⟨x,y,m⟩).2.2 (h _ _ _ _ _ (canonical_model k)).1

/-- 留下第一支而关闭两处称名，既有第一支正面见证，又可不给第二支和吴氏许可。 -/
theorem partial_use : ∃ k, first k ∧ Model k False True True False False := by
  refine ⟨fun i => i ∈ ([2,3,4,5] : List (Fin 9)), ?_⟩
  simp [first,Model,heat,scope]

/-- 不把称名接给所有后文。只在选定的一组接收律内共用临时前件，
    它可由原作用域或任一合格称名提供。逐律代入等价于消去这一个局部量。
    其余各律继续读取原作用域，不在代入范围内。 -/
theorem local_elimination {I : Type} (original named : Prop) (p q : I → Prop) :
    (∃ x : Prop, (original → x) ∧ (named → x) ∧ ∀ i, x → p i → q i) ↔
      (∀ i, original → p i → q i) ∧ (∀ i, named → p i → q i) := by
  constructor
  · rintro ⟨x,a,b,h⟩
    exact ⟨fun i e => h i (a e), fun i e => h i (b e)⟩
  · rintro ⟨a,b⟩
    exact ⟨original ∨ named,Or.inl,Or.inr,fun i e => e.elim (a i) (b i)⟩

/-- 独立给出的中暍范围，与两个称名来源作析取。 -/
def includeGiven (k : Links) (outside : Prop) : Links :=
  fun i => k i ∨ (i = 0 ∧ outside)

/-- 局部称名可同时恢复两处所主而保留第三问的自由。原作用域若有独立资料，
    三问仍然受其约束。这里的“可不取”只说前件不强制它。 -/
theorem scoped_answers (k : Links) (outside a b u : Prop) :
    ((∃ x y, Model (includeGiven k outside) x y a b True) ∧ (outside → u)) ↔
      ((first (includeGiven k outside) → a) ∧
       (second (includeGiven k outside) → b) ∧ (outside → u)) := by
  rw [exact_answers]
  simp [and_assoc]

theorem strict_difference :
    ∃ k, first k ∧ second k ∧ (∃ x y, Model k x y True True True) ∧
      ¬∃ x y, Model k x y True True False := by
  refine ⟨fun _ => True, ?_⟩
  simp [exact_answers, first, second, heat, scope]

abbrev Packet := List (Fin 9)
def covers (sets : List Packet) (k : Links) := ∃ s ∈ sets, ∀ i ∈ s, k i
def one : List Packet := [[2,3,4,5],[0,2,3,5,6],[1,2,3,5,6]]
def two : List Packet := [[0,4,7,8],[1,4,7,8],[0,6,7,8],[1,6,7,8]]
def both : List Packet :=
  [[0,2,3,4,5,7,8],[1,2,3,4,5,7,8],[0,2,3,5,6,7,8],[1,2,3,5,6,7,8]]

/-- 对任意开关配置，单项及两项合取的一切充分集必含表中一组。 -/
theorem support_cover (k : Links) :
    (first k ↔ covers one k) ∧ (second k ↔ covers two k) ∧
    ((first k ∧ second k) ↔ covers both k) := by
  simp [first,second,heat,scope,covers,one,two,both]
  grind only

def essential (sets : List Packet) :=
  ∀ s ∈ sets, ∀ i ∈ s, ¬covers sets (· ∈ s.erase i)

theorem irreducible : essential one ∧ essential two ∧ essential both := by
  have test (sets : List Packet)
      (h : ∀ s ∈ sets, ∀ i ∈ s, ∀ r ∈ sets, ¬∀ j ∈ r, j ∈ s.erase i) : essential sets := by
    rintro s hs i hi ⟨r,hr,a⟩
    exact h s hs i hi r hr a
  exact ⟨test one (by decide), test two (by decide), test both (by decide)⟩

theorem both_minimum (k : Links) (h : first k ∧ second k) (xs : Packet)
    (record : ∀ i, k i → i ∈ xs) : 7 ≤ xs.length := by
  obtain ⟨s,member,t⟩ := (support_cover k).2.2.mp h
  have info : ∀ u ∈ both, u.Nodup ∧ u.length = 7 := by unfold both; decide
  obtain ⟨nd,sz⟩ := info s member
  rw [← sz]
  exact Transmission.distinct_bound _ _ nd (fun i hi => record i (t i hi))

/-! 对照方本 354。两个禁令均须给定该方本。
    在同一人同一处置上强读“可”为最终许可，才与相应禁用相斥。 -/
def Decision (scopeGiven d e named formula excess dry hot allow banA banB aligned : Prop)
    (x u v w : Prop) :=
  (scopeGiven → x) ∧ (named → d → x) ∧ (named → e → x) ∧ (allow → x → u) ∧
  (formula → banA → v) ∧ (formula → dry → hot → banB → w) ∧
  (aligned → formula → excess → u → v → False) ∧
  (aligned → formula → dry → hot → u → w → False)

theorem decision_iff (s d e n f z r h a p q aligned : Prop) :
    (∃ x u v w, Decision s d e n f z r h a p q aligned x u v w) ↔
    ¬((s ∨ n ∧ (d ∨ e)) ∧ a ∧ aligned ∧ f ∧ ((z ∧ p) ∨ (r ∧ h ∧ q))) := by
  constructor
  · rintro ⟨x,u,v,w,g,i,j,l,b,c,t,o⟩ ⟨name,permit,same,form,block⟩
    have has : x := name.elim g (fun y => y.2.elim (i y.1) (j y.1))
    rcases block with ⟨ex,k⟩|⟨dry,hot,k⟩
    · exact t same form ex (l permit has) (b form k)
    · exact o same form dry hot (l permit has) (c form dry hot k)
  · intro ok
    let x := s ∨ n ∧ (d ∨ e)
    refine ⟨x,a ∧ x,f ∧ p,f ∧ r ∧ h ∧ q,Or.inl,
      fun n' d' => Or.inr ⟨n',.inl d'⟩,fun n' e' => Or.inr ⟨n',.inr e'⟩,
      fun a' x' => ⟨a',x'⟩,fun f' p' => ⟨f',p'⟩,
      fun f' r' h' q' => ⟨f',r',h',q'⟩,?_,?_⟩
    · exact fun m f' z' u v => ok ⟨u.2,u.1,m,f',.inl ⟨z',v.2⟩⟩
    · exact fun m f' r' h' u w => ok ⟨u.2,u.1,m,f',.inr ⟨r',h',w.2.2.2⟩⟩

/-- 姜辛方后“渴反止”要求前后变化。单读现时不渴无法恢复更早的状态。 -/
theorem thirst_history :
    ¬∃ decode : Prop → Prop, ∀ earlier now, decode now ↔ earlier ∧ ¬now := by
  rintro ⟨f,h⟩
  exact Rounds.indistinguishable (Prod.snd : Prop × Prop → Prop) (fun p => p.1 ∧ ¬p.2)
    (True,False) (False,False) rfl (by simp) ⟨f,fun p => propext (h p.1 p.2)⟩

/-- 对照方案把同次身热分成两份互不相通的输入。
    第一支只认开关 4，第二支只认开关 6。 -/
def split (k : Links) :=
  (k 2 ∧ k 3 ∧ k 4 ∧ k 5) ∧ (scope k ∧ k 6 ∧ k 7 ∧ k 8)

theorem split_minimum (k : Links) (h : split k) (xs : Packet)
    (record : ∀ i, k i → i ∈ xs) : 8 ≤ xs.length := by
  obtain ⟨⟨s,c,u,t⟩,n,v,p,w⟩ := h
  obtain ⟨i,hi,a⟩ : ∃ i, (i = 0 ∨ i = 1) ∧ k i :=
    n.elim (fun a => ⟨0,.inl rfl,a⟩) (fun a => ⟨1,.inr rfl,a⟩)
  apply Transmission.distinct_bound ([i,2,3,4,5,6,7,8] : Packet) _
    (by rcases hi with rfl|rfl <;> decide)
  simp [record _ a,record _ s,record _ c,record _ u,record _ t,
        record _ v,record _ p,record _ w]

theorem saving :
    (∃ xs : Packet, xs.length = 8 ∧ split (· ∈ xs)) ∧
    (∃ ys : Packet, ys.length = 7 ∧ first (· ∈ ys) ∧ second (· ∈ ys) ∧ ¬split (· ∈ ys)) := by
  refine ⟨⟨[0,2,3,4,5,6,7,8],rfl,?_⟩,⟨[0,2,3,4,5,7,8],rfl,?_⟩⟩
  · unfold split scope
    decide
  · unfold first second split heat scope
    decide

end MedicalHarness.Unified.Reuse
