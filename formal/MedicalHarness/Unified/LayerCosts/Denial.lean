import MedicalHarness.Unified.LayerCosts.Section

/-! 正向闭包与拒绝律。原表的前件是否可达，按全部原模型判断。
    显项和隐项都可由规则产生。求闭包时不因正反相抵而添加额外结论。 -/
namespace MedicalHarness.Unified.LayerCosts.Denial
open Global Global.Joint Irredundance Irredundance.Factor Section
open scoped Classical

variable {A B : Type}

/-- 给定可见前件后，允许继续推导可见和隐藏两类后件。 -/
def closure (f : List (Clause A B)) (s : List A) : Val (A ⊕ B) :=
  Derived (· ∈ f) (Sum.elim (· ∈ s) (fun _ => False))

def pack (f : List (Clause A B)) (ds : List (List (A ⊕ B))) :=
  f ++ ds.map (fun d => (⟨d,none⟩ : Clause A B))

private theorem models {f : List (Clause A B)} {ds : List (List (A ⊕ B))}
    {v : Val A} {w : Val B} :
    Models (pack f ds) v w ↔ Models f v w ∧ ∀ d ∈ ds, ¬contains (Sum.elim v w) d := by
  simp only [Models,pack,List.forall_mem_append]
  simp [obey]

private theorem least_full {f : List (Clause A B)} {s : List A} {v : Val A} {w : Val B}
    (ok : Models f v w) (ready : contains v s) : sub (closure f s) (Sum.elim v w) := by
  intro z hz
  exact Joint.least (m := Sum.elim v w)
    ⟨fun a => by cases a with
      | inl x => exact ready x
      | inr _ => exact False.elim, ok⟩ hz

variable {b : Alphabet} {bg : Val A → Prop} {t : List (Law A)}
  {f : List (Clause A b.sym)} {ds : List (List (A ⊕ b.sym))}

def accepts (b : Alphabet) (bg : Val A → Prop) (f : List (Clause A b.sym))
    (ds : List (List (A ⊕ b.sym))) (v : Val A) :=
  bg v ∧ ∃ w, b.legal w ∧ Models (pack f ds) v w

/-- 三类阻碍分别来自显项背景、隐项正反配对、另列的拒绝前件。 -/
def clear (b : Alphabet) (bg : Val A → Prop) (ds : List (List (A ⊕ b.sym)))
    (m : Val (A ⊕ b.sym)) :=
  bg (fun x => m (.inl x)) ∧ b.legal (fun y => m (.inr y)) ∧ ∀ d ∈ ds, ¬contains m d

private theorem realize (pos : ∀ r ∈ f, r.gives ≠ none) {s : List A}
    (ok : clear b bg ds (closure f s)) :
    accepts b bg f ds (fun x => closure f s (.inl x)) := by
  let m := closure f s
  refine ⟨ok.1,fun y => m (.inr y),ok.2.1,models.mpr ?_⟩
  have same : Sum.elim (fun x => m (.inl x)) (fun y => m (.inr y)) = m := by
    funext z; cases z <;> rfl
  change Models f (fun x => m (.inl x)) _ ∧ ∀ d ∈ ds, ¬contains
    (Sum.elim (fun x => m (.inl x)) (fun y => m (.inr y))) d
  unfold Models
  rw [same]
  exact ⟨(Joint.canonical (rules := (· ∈ f)) (given := Sum.elim (· ∈ s) (fun _ => False))
    (fun r h bad => (pos r h bad).elim)).2,ok.2.2⟩

/-- 前件能扩充为某个模型，当且仅当其正向闭包没有三类阻碍。
    这里允许增加可见项，与固定整份可见赋值求隐扩充不同。 -/
theorem extend_iff (down : ∀ v w, bg w → sub v w → bg v)
    (pos : ∀ r ∈ f, r.gives ≠ none) (s : List A) :
    (∃ v, accepts b bg f ds v ∧ contains v s) ↔ clear b bg ds (closure f s) := by
  constructor
  · rintro ⟨v,⟨leg,w,legal,m⟩,ready⟩
    obtain ⟨ok,avoid⟩ := models.mp m
    have le := least_full ok ready
    exact ⟨down _ v leg (fun x => le (.inl x)),
      fun y hy hn => legal y (le (.inr y) hy) (le (.inr (b.neg y)) hn),
      fun d hd on => avoid d hd (fun z hz => le z (on z hz))⟩
  · exact fun h => ⟨_,realize pos h, fun x hx => .input _ hx⟩

def live (old : Val A → Prop) (s : List A) := ∃ v, old v ∧ contains v s

def checks (b : Alphabet) (bg : Val A → Prop) (t : List (Law A))
    (f : List (Clause A b.sym)) (ds : List (List (A ⊕ b.sym))) :=
  (∀ v, table bg t v → accepts b bg f ds v) ∧
  (∀ r ∈ t, live (table bg t) r.needs →
    ∃ x, r.gives = some x ∧ closure f r.needs (.inl x)) ∧
  (∀ r ∈ t, ¬live (table bg t) r.needs → ¬clear b bg ds (closure f r.needs))

/-- 保住原模型、推出每个可达后件后，只剩逐个阻断不可达前件。 -/
theorem exact_iff (down : ∀ v w, bg w → sub v w → bg v)
    (pos : ∀ r ∈ f, r.gives ≠ none) :
    Exact (pack f ds) (table bg t) bg b.legal ↔ checks b bg t f ds := by
  constructor
  · intro e
    refine ⟨fun v => (e.iff v).mp,?_,?_⟩
    · rintro r hr ⟨v,m,ready⟩
      have ok := (extend_iff down pos r.needs).mp ⟨v,(e.iff v).mp m,ready⟩
      exact ((e.iff _).mpr (realize pos ok)).2 r hr (fun x hx => .input _ hx)
    · intro r _ dead ok
      obtain ⟨v,m,on⟩ := (extend_iff down pos r.needs).mpr ok
      exact dead ⟨v,(e.iff v).mpr m,on⟩
  · rintro ⟨keep,replay,block⟩
    refine ⟨fun _ _ ok le y hy hn => ok y (le y hy) (le _ hn),fun v => ⟨keep v,?_⟩⟩
    rintro ⟨leg,w,valid,m⟩
    refine ⟨leg,?_⟩
    intro r hr on
    have active : live (table bg t) r.needs := Classical.byContradiction fun no =>
      block r hr no ((extend_iff down pos r.needs).mp ⟨v,⟨leg,w,valid,m⟩,on⟩)
    obtain ⟨x,h,hx⟩ := replay r hr active
    exact ⟨x,h,least_full (models.mp m).1 on (.inl x) hx⟩

/-- 只保留能在一份原模型的最小隐扩充上触发的正向律。 -/
def active (old : Val A → Prop) (rs : List (Clause A B)) (r : Clause A B) :=
  ∃ v, old v ∧ contains (Sum.elim v (H rs v)) r.needs

private theorem split {rs : List (Clause A b.sym)} {old : Val A → Prop}
    (e : Exact rs old bg b.legal) :
    ∃ (g : List (Clause A b.sym)) (ds : List (List (A ⊕ b.sym))),
      g.length + ds.length = rs.length ∧
      (∀ r ∈ g, r.gives ≠ none ∧ active old g r) ∧ Exact (pack g ds) old bg b.legal := by
  let p := fun r => decide (active old rs r)
  let g := rs.filter p
  let h := rs.filter fun r => !p r
  have restore {v} (hv : old v) : sub (H rs v) (H g v) := by
    intro z hz
    induction hz with
    | step r y hr eq a k ih =>
      have use : active old rs r := ⟨v,hv,body.mpr ⟨a,k⟩⟩
      exact .step r y (List.mem_filter.mpr ⟨hr,decide_eq_true use⟩) eq a ih
  refine ⟨g,h.map Law.needs,?_,?_,e.down,?_⟩
  · simpa [g,h] using (List.filter_append_perm p rs).length_eq
  · intro r hr
    obtain ⟨m,on⟩ := List.mem_filter.mp hr
    obtain ⟨v,ok,ready⟩ := show active old rs r from of_decide_eq_true on
    obtain ⟨x,eq,_⟩ := e.model ok r m ready
    obtain ⟨a,k⟩ := body.mp ready
    exact ⟨by simp [eq],v,ok,body.mpr ⟨a,fun z hz => restore ok z (k z hz)⟩⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨legal,w,valid,ok⟩ := (e.iff v).mp hv
      refine ⟨legal,H rs v,e.down _ _ valid (h_sound ok),models.mpr ⟨?_,?_⟩⟩
      · exact fun r hr => e.model hv r (List.mem_filter.mp hr).1
      · intro d hd ready
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
        have use : active old rs r := ⟨v,hv,ready⟩
        have off := (List.mem_filter.mp hr).2
        simp [p,use] at off
    · rintro ⟨legal,w,valid,ok⟩
      obtain ⟨good,avoid⟩ := models.mp ok
      apply (e.iff v).mpr
      refine ⟨legal,w,valid,?_⟩
      intro r hr on
      by_cases use : active old rs r
      · exact good r (List.mem_filter.mpr ⟨hr,decide_eq_true use⟩) on
      exact (avoid _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [p,use]⟩,rfl⟩) on).elim

/-- 对每个条数上限，两种计数等价。量化有限隐字母表时也同时量化其正反配对。 -/
theorem cost_iff (down : ∀ v w, bg w → sub v w → bg v) (n : Nat) :
    Cost bg (table bg t) n ↔
    ∃ (b : Alphabet) (f : List (Clause A b.sym)) (ds : List (List (A ⊕ b.sym))),
      f.length + ds.length ≤ n ∧
      (∀ r ∈ f, r.gives ≠ none ∧ active (table bg t) f r) ∧ checks b bg t f ds := by
  constructor
  · rintro ⟨b,rs,e,le⟩
    obtain ⟨f,ds,size,ok,ex⟩ := split e
    exact ⟨b,f,ds,size ▸ le,ok,(exact_iff down (fun r hr => (ok r hr).1)).mp ex⟩
  · rintro ⟨b,f,ds,le,ok,c⟩
    exact ⟨b,pack f ds,(exact_iff down (fun r hr => (ok r hr).1)).mpr c,
      by simpa [pack] using le⟩

/-- 若一批不可达前件各自没有免费冲突，且任意两份闭包的交能同见于一个
    原模型的最小扩充，单条拒绝不能覆盖两份，因而至少逐份计一条。 -/
theorem separate_bound (c : checks b bg t f ds) (bad : List (Law A)) (nd : bad.Nodup)
    (blocked : ∀ r ∈ bad, r ∈ t ∧ ¬live (table bg t) r.needs)
    (noConflict : ∀ r ∈ bad, clear b bg [] (closure f r.needs))
    (joint : ∀ r ∈ bad, ∀ s ∈ bad, r ≠ s →
      ∃ v, table bg t v ∧ sub (meet (closure f r.needs) (closure f s.needs))
        (Sum.elim v (H f v))) :
    bad.length ≤ ds.length := by
  apply count nd (fun r d => d ∈ ds ∧ contains (closure f r.needs) d)
  · intro r hr
    obtain ⟨mem,dead⟩ := blocked r hr
    have ok := noConflict r hr
    apply Classical.byContradiction
    intro none
    exact c.2.2 r mem dead ⟨ok.1,ok.2.1,fun d hd hit => none ⟨d,hd,hd,hit⟩⟩
  · rintro r hr s hs d ⟨hd,a⟩ ⟨_,k⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,hv,le⟩ := joint r hr s hs ne
    obtain ⟨_,w,_,m⟩ := c.1 v hv
    obtain ⟨ok,avoid⟩ := models.mp m
    apply avoid d hd
    intro x hx
    have h := le x ⟨a x hx,k x hx⟩
    cases x with
    | inl _ => exact h
    | inr z => exact h_sound ok z h

end MedicalHarness.Unified.LayerCosts.Denial

namespace MedicalHarness.Unified.LayerCosts.Stars
open Global Global.Joint Irredundance Irredundance.Factor

variable {A B I : Type}

def touches (u : A → Prop) (r : Law (A ⊕ B)) :=
  ∀ a, Sum.inl a ∈ r.needs → u a

/-- 给一个合法单项加入另一个显项，若两项合起来不合法，保留原隐值就能找出一条
    读新增项的律。它的其余可见前件只能读这两个端点，拒绝律和隐后件律一并允许。 -/
theorem endpoint {visible old : Val A → Prop} {hidden : Val B → Prop}
    {rs : List (Law (A ⊕ B))}
    (exactly : ∀ v, old v ↔ visible v ∧ ∃ w, hidden w ∧ ∀ r ∈ rs, obey (Sum.elim v w) r)
    (a b : A) (base : old (fun x => x=b))
    (legal : visible (fun x => x=a ∨ x=b)) (fail : ¬old (fun x => x=a ∨ x=b)) :
    ∃ r ∈ rs, Sum.inl a ∈ r.needs ∧ touches (fun x => x=a ∨ x=b) r := by
  obtain ⟨_,w,ok,all⟩ := (exactly _).mp base
  let v := fun x => x=a ∨ x=b
  have missed : ¬∀ r ∈ rs, obey (Sum.elim v w) r :=
    fun h => fail ((exactly _).mpr ⟨legal,w,ok,h⟩)
  obtain ⟨r,hr,n⟩ : ∃ r ∈ rs, ¬obey (Sum.elim v w) r := by
    simpa only [Classical.not_forall,exists_prop] using missed
  obtain ⟨need,deny⟩ := miss n
  refine ⟨r,hr,?_,fun x m => need (.inl x) m⟩
  apply Classical.byContradiction
  intro no
  have prior : contains (Sum.elim (fun x => x=b) w) r.needs := by
    rintro (x|y) m
    · exact (show v x from need (.inl x) m).resolve_left fun e => no (e ▸ m)
    · exact need (.inr y) m
  obtain ⟨x,hx,on⟩ := all _ hr prior
  apply deny x hx
  cases x with
  | inl y => exact Or.inr on
  | inr y => exact on

/-- 各边分到自己读叶的律。若某星有边不能用同一律读两端，就还需要一条
    可见部分只读该中心的律。把不读任何端点的旧律预先从账中移开即可。 -/
theorem charge (rs : List (Law (A ⊕ B))) (es : List I) (extra : List A)
    (leaf hub : I → A) (ie : es.Nodup) (ih : extra.Nodup)
    (uniq : ∀ i ∈ es, ∀ j ∈ es, leaf i = leaf j → i=j)
    (apart : ∀ i ∈ es, ∀ j ∈ es, leaf i ≠ hub j)
    (readLeaf : ∀ i ∈ es, ∃ r ∈ rs, Sum.inl (leaf i) ∈ r.needs ∧
      touches (fun x => x=leaf i ∨ x=hub i) r)
    (readHub : ∀ i ∈ es, ∃ r ∈ rs, Sum.inl (hub i) ∈ r.needs ∧
      touches (fun x => x=hub i ∨ x=leaf i) r)
    (missing : ∀ a ∈ extra, ∃ i ∈ es, a=hub i ∧
      ∀ r ∈ rs, touches (fun x => x=hub i ∨ x=leaf i) r →
        Sum.inl (hub i) ∈ r.needs → Sum.inl (leaf i) ∉ r.needs) :
    es.length + extra.length ≤ rs.length := by
  classical
  let pays (r : Law (A ⊕ B)) := ∃ i ∈ es, Sum.inl (leaf i) ∈ r.needs
  have split : (rs.filter (fun r => decide (pays r))).length +
      (rs.filter (fun r => !decide (pays r))).length = rs.length := by
    simpa only [List.length_append] using
      (List.filter_append_perm (fun r => decide (pays r)) rs).length_eq
  rw [←split]
  apply Nat.add_le_add
  · apply count ie (fun i r => Sum.inl (leaf i) ∈ r.needs ∧
      touches (fun x => x=leaf i ∨ x=hub i) r)
    · intro i hi
      obtain ⟨r,hr,x,u⟩ := readLeaf i hi
      exact ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true ⟨i,hi,x⟩⟩,x,u⟩
    · rintro i hi j hj r ⟨x,_⟩ ⟨_,u⟩
      exact uniq i hi j hj ((u _ x).resolve_right (apart i hi j hj))
  · apply count ih (fun a r => Sum.inl a ∈ r.needs ∧ touches (· = a) r)
    · intro a ha
      obtain ⟨i,hi,rfl,no⟩ := missing a ha
      obtain ⟨r,hr,x,u⟩ := readHub i hi
      have only : touches (· = hub i) r :=
        fun y m => (u _ m).resolve_right fun e => no r hr u x (e ▸ m)
      have free : ¬pays r := by
        rintro ⟨j,hj,y⟩
        exact apart j hj i hi (only _ y)
      exact ⟨r,List.mem_filter.mpr ⟨hr,by simp [free]⟩,x,only⟩
    · rintro a _ b _ r ⟨x,_⟩ ⟨_,u⟩
      exact u _ x

end MedicalHarness.Unified.LayerCosts.Stars
