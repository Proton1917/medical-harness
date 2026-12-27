import MedicalHarness.Unified.Irredundance

/-!
同一份观察有多种解释。先定整表读法，再问某一输入可否补全。
把支持分成必要观察和必要解释条件，二者的包含关系不能互相替代。
-/
namespace MedicalHarness.Unified.Residual
open MedicalHarness.Global.Joint

variable {X G I R M : Type}

abbrev Sub (u v : X → Prop) := Within u v

/-- 只许把读法参数放在前件。医学判断、选项和原有共享值均在左侧。 -/
def indexed (r : Law X) (keys : List G) : Law (X ⊕ G) :=
  ⟨r.needs.map Sum.inl ++ keys.map Sum.inr,r.gives.map Sum.inl⟩

def together (m : X → Prop) (a : G → Prop) : X ⊕ G → Prop
  | .inl x => m x
  | .inr g => a g

theorem index_iff (r : Law X) (keys : List G) (m : X → Prop) (a : G → Prop) :
    obey (together m a) (indexed r keys) ↔ (contains a keys → obey m r) := by
  constructor
  · intro h live body
    obtain ⟨v,e,hv⟩ := h (by
      intro z hz
      rcases List.mem_append.mp hz with f | k
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp f
        exact body x hx
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp k
        exact live g hg)
    change r.gives.map Sum.inl = some v at e
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨x,hx,hv⟩
  · intro h b
    obtain ⟨x,hx,yes⟩ := h
      (fun g hg => b (.inr g) (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩)))
      (fun y hy => b (.inl y) (List.mem_append_left _ (List.mem_map.mpr ⟨y,hy,rfl⟩)))
    exact ⟨.inl x,by simp [indexed,hx],yes⟩

/-- 给足开启项而不强制其余开关为假，也不会多出一个医学模型。
    反向扩充取指定的同一张开关表。额外检查可以限制共享量、时点和真实选择。 -/
theorem projection_iff (law : I → Law X) (keys : I → List G)
    (a : G → Prop) (given m : X → Prop) (check : (X → Prop) → Prop) :
    (∃ b : G → Prop, Sub a b ∧ check m ∧
       fits (fun r => ∃ i, indexed (law i) (keys i) = r)
         (together given a) (together m b)) ↔
    check m ∧ fits (fun r => ∃ i, contains a (keys i) ∧ law i = r) given m := by
  constructor
  · rintro ⟨b,sub,ok,h⟩
    refine ⟨ok,fun x hx => h.1 (.inl x) hx,?_⟩
    rintro _ ⟨i,on,rfl⟩
    exact (index_iff _ _ _ _).mp (h.2 _ ⟨i,rfl⟩) (fun g hg => sub g (on g hg))
  · rintro ⟨ok,h⟩
    refine ⟨a,fun _ ha => ha,ok,?_,?_⟩
    · rintro (x|g) hx
      · exact h.1 x hx
      · exact hx
    · rintro _ ⟨i,rfl⟩
      exact (index_iff _ _ _ _).mpr (fun on => h.2 _ ⟨i,on,rfl⟩)

/-- 每条证明有两种支持，obs 是给证，need 是这条证明须启用的解释。 -/
def blocks (obs : I → X → Prop) (need : I → G → Prop)
    (s : X → Prop) (mask : G → Prop) :=
  ∃ i, Sub (obs i) s ∧ Sub (need i) mask

theorem monotone {obs : I → X → Prop} {need : I → G → Prop}
    {s t : X → Prop} {a b : G → Prop} (st : Sub s t) (ab : Sub a b)
    (bad : blocks obs need s a) : blocks obs need t b := by
  obtain ⟨i,hi,gi⟩ := bad
  exact ⟨i,fun x hx => st x (hi x hx),fun x hx => ab x (gi x hx)⟩

/-- 存在一个最弱取法时，所有读法都受阻的范围恰为这个取法的障碍。
    仅有若干两两不可比的弱读不能使用此式。 -/
theorem least_iff (obs : I → X → Prop) (need : I → G → Prop)
    (mask : R → G → Prop) (lo : R) (bottom : ∀ r, Sub (mask lo) (mask r))
    (s : X → Prop) :
    (∀ r, blocks obs need s (mask r)) ↔ blocks obs need s (mask lo) :=
  ⟨fun f => f lo,fun h r => monotone (fun _ p => p) (bottom r) h⟩

/-- 无须有最弱读法。可以选出一族证明，所需观察的并集都应已给，
    每个允许读法至少启用其中一条。证明索引与读法都可为无穷。 -/
theorem all_readings_iff (obs : I → X → Prop) (need : I → G → Prop)
    (mask : R → G → Prop) (s : X → Prop) :
    (∀ r, blocks obs need s (mask r)) ↔
    ∃ take : I → Prop, (∀ x, (∃ i, take i ∧ obs i x) → s x) ∧
      ∀ r, ∃ i, take i ∧ Sub (need i) (mask r) := by
  constructor
  · intro h
    refine ⟨fun i => Sub (obs i) s, ?_, h⟩
    rintro x ⟨i,hi,hx⟩
    exact hi x hx
  · rintro ⟨take,sub,h⟩ r
    obtain ⟨i,hi,gi⟩ := h r
    exact ⟨i, fun x hx => sub x ⟨i,hi,hx⟩, gi⟩

/-- 一个未标受事的肯定项，限于心、脾中的一处。若同时有两份排除证据，
    无论该项究竟指向谁都不行。未给此项不阻断，亦不能按两个受事同给。 -/
def siteFits (given heart spleen : Prop) (site : Bool) :=
  given → if site then ¬heart else ¬spleen

theorem site_iff (given heart spleen : Prop) :
    (¬∃ site, siteFits given heart spleen site) ↔ given ∧ heart ∧ spleen := by
  simp [siteFits,Bool.exists_bool]
  grind

theorem two_cases :
    (∃ b, siteFits True True False b) ∧ (∃ b, siteFits True False True b) ∧
    ¬∃ b, siteFits True True False b ∧ siteFits True False True b := by
  refine ⟨⟨false,fun _ h => h⟩, ⟨true,fun _ h => h⟩, ?_⟩
  rintro ⟨b,h,s⟩
  cases b
  · exact s trivial trivial
  · exact h trivial trivial

/-- 选中的观察可能继续触发后件。必须回代整个模型，不能仅看它的反面是否出现。 -/
theorem option_iff (fits : M → Prop) (read : M → X → Prop) (pick : X → Prop) :
    (¬∃ m, fits m ∧ ∃ x, pick x ∧ read m x) ↔
      ∀ x, pick x → ¬∃ m, fits m ∧ read m x := by
  constructor
  · rintro h x hx ⟨m,hm,yes⟩
    exact h ⟨m,hm,x,hx,yes⟩
  · rintro h ⟨m,hm,x,hx,yes⟩
    exact h x hx ⟨m,hm,yes⟩

/-- 补一项后受阻，恰须先有某条证明除该项外的全部观察。 -/
theorem residual_iff (obs : I → X → Prop) (need : I → G → Prop)
    (s : X → Prop) (mask : G → Prop) (x : X) :
    blocks obs need (fun y => s y ∨ y = x) mask ↔
    ∃ i, Sub (fun y => obs i y ∧ y ≠ x) s ∧ Sub (need i) mask := by
  exact exists_congr fun i => and_congr_left fun _ =>
    Irredundance.remaining_iff (obs i) s (· = x)

/-- 已给心热争和暑温第二十二条除面赤外的前件。
    未明否面赤，面赤仍可能通过另一条推论被排除。 -/
theorem summer_block {head face sweat summer : Prop}
    (one : head ∨ face ∨ ¬sweat) (noHead : ¬head) (wet : sweat)
    (classify : face → summer) (excluded : ¬summer) : False := by
  rcases one with h | f | dry
  · exact noHead h
  · exact excluded (classify f)
  · exact dry wet

/-- 若形似伤寒在这一诊已直接保证头痛，较小的反证就足够。
    并不从其他篇的同一用字推出本诊头痛。 -/
theorem gloss_boundary {same shape head : Prop}
    (gloss : same → shape → head) (here : same) (sh : shape) (noHead : ¬head) :
    False := noHead (gloss here sh)

/-- 第234条传文与补热读法。先给所需的阳明、脉迟、汗量、微恶寒及表已解。
    只关涉该条时，两读共同的阻断还须发热。条内许可和表未解共用前件。 -/
def exteriorFits (plain fever premises resolved ban : Prop) :=
  ∃ unresolved permitted : Prop,
    ((premises ∧ (plain ∨ fever)) → unresolved ∧ permitted) ∧
    (resolved → ¬unresolved) ∧ (ban → ¬permitted)

theorem exterior_iff (plain fever premises resolved ban : Prop) :
    (¬exteriorFits plain fever premises resolved ban) ↔
    premises ∧ (plain ∨ fever) ∧ (resolved ∨ ban) := by
  constructor
  · intro bad
    have rule : premises ∧ (plain ∨ fever) := by
      apply Classical.byContradiction
      intro h
      exact bad ⟨False,False,fun p => False.elim (h p),fun _ => id,fun _ => id⟩
    refine ⟨rule.1,rule.2,?_⟩
    apply Classical.byContradiction
    intro h
    exact bad ⟨True,True,fun _ => ⟨trivial,trivial⟩,
      fun e _ => h (.inl e),fun b _ => h (.inr b)⟩
  · rintro ⟨p,r,h⟩ ⟨_,_,law,res,stop⟩
    exact h.elim (fun v => res v (law ⟨p,r⟩).1) (fun v => stop v (law ⟨p,r⟩).2)

theorem fever_needed (fever : Prop) :
    (∀ plain ban : Prop, ¬exteriorFits plain fever True True ban) ↔ fever := by
  constructor
  · intro deny
    exact ((exterior_iff _ _ _ _ _).mp (deny False False)).2.1.resolve_left id
  · intro f p b
    exact (exterior_iff _ _ _ _ _).mpr ⟨trivial,.inr f,.inl trivial⟩

/-- 一个已固定的读法先给两条不死支是否启用。八处死支各在两列共用开关。
    自对可另由短与自和的同诊限制触发。 -/
def paired (joint self : Bool) (left right : I → Bool) :=
  ∃ a b k : Bool, ∃ x : I → Bool, joint = (a && b) ∧ self = (a || k) ∧
    left = (fun i => a && x i) ∧ right = (fun i => b && x i)

/-- 联合答型的精确刻画。两列各有所见时必须逐位相同，不能另行拼对。 -/
theorem paired_iff (joint self : Bool) (left right : I → Bool) :
    paired joint self left right ↔
    (joint = true ∧ self = true ∧ left = right) ∨
    (joint = false ∧ left = (fun _ => false)) ∨
    (joint = false ∧ self = true ∧ right = (fun _ => false)) := by
  constructor
  · rintro ⟨a,b,k,x,rfl,rfl,rfl,rfl⟩
    cases a <;> cases b <;> simp
  · rintro (⟨rfl,rfl,h⟩|⟨rfl,h⟩|⟨rfl,rfl,h⟩)
    · exact ⟨true,true,false,right,rfl,rfl,h,rfl⟩
    · exact ⟨false,true,self,right,rfl,by simp,h,rfl⟩
    · exact ⟨true,false,false,left,rfl,rfl,rfl,h⟩

/-- 二值树允许根据已经问到的答复选择下一问。 -/
inductive Plan (Q : Type) where
  | done
  | ask (q : Q) (next : Bool → Plan Q)

variable {Q A : Type}

def route (answer : Q → Bool) : Plan Q → List Q
  | .done => []
  | .ask q next => q :: route answer (next (answer q))

def transcript (answer : Q → Bool) : Plan Q → List Bool
  | .done => []
  | .ask q next => answer q :: transcript answer (next (answer q))

theorem follow (p : Plan Q) (a b : Q → Bool)
    (same : ∀ q ∈ route a p, a q = b q) :
    transcript a p = transcript b p := by
  induction p with
  | done => rfl
  | ask q next ih =>
    have eq := same q (by simp [route])
    rw [transcript,transcript,←eq]
    exact congrArg (a q :: ·) (ih _ fun x h => same x (by simp [route,h]))

/-- 固定同一个中心答卷。若每组都能只改变这一组，沿中心答卷运行的任何
    完整问法都须逐组命中。这比仅按可能答卷总数给出的信息量下界强。 -/
theorem adaptive_bound [DecidableEq A] (p : Plan Q) (a : Q → Bool)
    (classes : List A) (fresh : classes.Nodup) (group : Q → A)
    (vary : A → Q → Bool)
    (locality : ∀ i ∈ classes, ∀ q, group q ≠ i → a q = vary i q)
    (distinct : ∀ i ∈ classes, transcript a p ≠ transcript (vary i) p) :
    classes.length ≤ (route a p).length := by
  apply Irredundance.count fresh (fun i q => group q = i)
  · intro i hi
    exact Classical.byContradiction fun miss =>
      distinct i hi (follow p a _ fun q h => locality i hi q fun e => miss ⟨q,h,e⟩)
  · exact fun _ _ _ _ _ x y => x.symm.trans y

/-- 反向构造。只要每一旧例都是某组所问例的合取，问这一组即可恢复整列。
    空合取表示所有解释下都受阻。 -/
theorem reconstruct (ask : Q → Prop) (parts : Q → Q → Prop)
    (a b : Q → Prop) (direct : ∀ q x, parts q x → ask x)
    (pa : ∀ q, a q ↔ ∀ x, parts q x → a x)
    (pb : ∀ q, b q ↔ ∀ x, parts q x → b x)
    (same : ∀ x, ask x → (a x ↔ b x)) : ∀ q, a q ↔ b q := by
  intro q
  rw [pa q,pb q]
  exact ⟨fun h x hx => (same x (direct q x hx)).mp (h x hx),
         fun h x hx => (same x (direct q x hx)).mpr (h x hx)⟩

/-- 只列一个二值问答策略在 n 次以内可到的终点。
    允许某些回答提前结束，也允许下一问依赖此前全部答复。 -/
def leaves : Nat → Plan Q → List (List Bool)
  | 0, .done => [[]]
  | 0, .ask _ _ => []
  | _+1, .done => [[]]
  | n+1, .ask _ next =>
    (leaves n (next false)).map (false :: ·) ++ (leaves n (next true)).map (true :: ·)

/-- 至少要区分多少种联合回答，与现有诊次实际问了多少次是两种不同计数。 -/
theorem binary_bound (p : Plan Q) (a : A → Q → Bool) (cases : List A) (n : Nat)
    (distinct : cases.Nodup)
    (separate : ∀ x ∈ cases, ∀ y ∈ cases, transcript (a x) p = transcript (a y) p → x = y)
    (short : ∀ x ∈ cases, (transcript (a x) p).length ≤ n) :
    cases.length ≤ 2^n := by
  have h : ∀ k, ∀ t : Plan Q, (leaves k t).length ≤ 2^k ∧
      ∀ r, (transcript r t).length ≤ k → transcript r t ∈ leaves k t := by
    intro k
    induction k with
    | zero => intro t; cases t <;> simp [leaves,transcript]
    | succ k ih =>
      rintro (_ | ⟨q,next⟩)
      · exact ⟨by simpa [leaves] using (Nat.two_pow_pos (k+1)), by simp [leaves,transcript]⟩
      · constructor
        · simp only [leaves,List.length_append,List.length_map,Nat.pow_succ]
          have a₀ := (ih (next false)).1
          have a₁ := (ih (next true)).1
          omega
        · intro r
          simp only [transcript,List.length_cons,Nat.succ_le_succ_iff,leaves,List.mem_append]
          intro bound
          have ok := (ih (next (r q))).2 r bound
          generalize r q = b at ok ⊢
          cases b
          · exact .inl (List.mem_map.mpr ⟨_,ok,rfl⟩)
          · exact .inr (List.mem_map.mpr ⟨_,ok,rfl⟩)
  refine Nat.le_trans (Irredundance.count distinct (fun x y => transcript (a x) p = y)
    (fun x hx => ⟨_, (h n p).2 _ (short x hx),rfl⟩) ?_) (h n p).1
  exact fun x hx y hy _ e f => separate x hx y hy (e.trans f.symm)

end MedicalHarness.Unified.Residual
