import MedicalHarness.Unified.LayerCosts.Section

/-! 纯输入的逆代。输入只在原表中按前件使用，任意待比较实现仍可以写该项。
    把代表项与新条件一起读，或把两条同向入口合并到同一位置。 -/
namespace MedicalHarness.Unified.LayerCosts.Section.Inputs
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {A B X : Type}

def setAt (x : X) (p : Prop) (v : Val X) : Val X :=
  fun i => (i = x ∧ p) ∨ (i ≠ x ∧ v i)

def guard (arms : List (List X)) (v : Val X) := ∃ t ∈ arms, contains v t

private def allAt (rs : List (Law X)) (v : Val X) := ∀ r ∈ rs, obey v r

private noncomputable def reader (x : X) (r : Law X) := decide (x ∈ r.needs)

private theorem split (rs : List (Law X)) (x : X) :
    let read := rs.filter (reader x)
    let other := rs.filter (fun r => !reader x r)
    read.length + other.length = rs.length ∧
    (∀ r ∈ read, x ∈ r.needs) ∧ (∀ r ∈ other, x ∉ r.needs) ∧
    ∀ v, allAt rs v ↔ allAt read v ∧ allAt other v := by
  have order := List.filter_append_perm (reader x) rs
  refine ⟨by simpa only [List.length_append] using order.length_eq,?_,?_,?_⟩
  · exact fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  · intro r h
    simpa [reader] using (List.mem_filter.mp h).2
  · intro v
    simp only [allAt,←order.mem_iff,List.forall_mem_append]

private theorem need {x : X} {terms : List X} (n : x ∉ terms) (v : Val X) (p : Prop) :
    contains (setAt x p v) terms ↔ contains v terms := by
  have ne : ∀ i ∈ terms, i ≠ x := fun i m eq => n (eq ▸ m)
  exact ⟨fun h i m => ((h i m).resolve_left fun e => ne i m e.1).2,
    fun h i m => .inr ⟨ne i m,h i m⟩⟩

private theorem conclusion {x : X} {r : Law X} (n : r.gives ≠ some x)
    (v : Val X) (p : Prop) :
    (∃ i, r.gives = some i ∧ setAt x p v i) ↔ ∃ i, r.gives = some i ∧ v i := by
  constructor
  · rintro ⟨i,e,on⟩
    exact ⟨i,e,(on.resolve_left (fun k => n (k.1 ▸ e))).2⟩
  · rintro ⟨i,e,on⟩
    exact ⟨i,e,.inr ⟨fun eq => n (eq ▸ e),on⟩⟩

private theorem unchanged {x : X} {r : Law X} (n : x ∉ r.needs) (out : r.gives ≠ some x)
    (v : Val X) (p : Prop) : obey (setAt x p v) r ↔ obey v r := by
  unfold obey
  rw [need n,conclusion out]

private def bind (xs : List X) (r : Law X) : Law X := ⟨xs ++ r.needs,r.gives⟩

private theorem bind_iff (v : Val X) (xs : List X) (r : Law X) :
    obey v (bind xs r) ↔ (contains v xs → obey v r) := by
  simp only [obey,bind,contains,List.forall_mem_append,and_imp]

/-- 将读 x 的一条律写成 x 与其余前件分开的形式。 -/
private theorem reader_iff {x : X} {r : Law X} (read : x ∈ r.needs)
    (out : r.gives ≠ some x) (v : Val X) (p : Prop) :
    obey (setAt x p v) r ↔
      (p → obey v ⟨r.needs.filter (fun i => decide (i ≠ x)), r.gives⟩) := by
  have eq : contains (setAt x p v) r.needs ↔
      p ∧ contains v (r.needs.filter fun i => decide (i ≠ x)) := by
    constructor
    · intro ok
      refine ⟨by simpa [setAt] using ok x read,?_⟩
      intro i m
      obtain ⟨h,n⟩ := List.mem_filter.mp m
      exact ((ok i h).resolve_left fun e => of_decide_eq_true n e.1).2
    · rintro ⟨hp,h⟩ i hi
      by_cases a : i = x
      · exact .inl ⟨a,hp⟩
      exact .inr ⟨a,h i (List.mem_filter.mpr ⟨hi,decide_eq_true a⟩)⟩
  unfold obey
  rw [eq,conclusion out,and_imp]

/-- 唯一读律消去。每条写 x 的律改接该出口并保留两边的其余条件。
    反向令 x 恰当新入口或任一写入前件成立时为真，不按推导顺序猜值。 -/
private theorem resolve_one (x : X) (arms : List (List X)) (r : Law X) (rs : List (Law X))
    (read : x ∈ r.needs) (out : r.gives ≠ some x)
    (other : ∀ t ∈ rs, x ∉ t.needs) :
    ∃ ss : List (Law X), ss.length = rs.length + arms.length ∧
      ∀ v, allAt ss v ↔ ∃ p : Prop, (guard arms v → p) ∧
        obey (setAt x p v) r ∧ allAt rs (setAt x p v) := by
  let tail : Law X := ⟨r.needs.filter (fun i => decide (i ≠ x)),r.gives⟩
  let change (t : Law X) := if t.gives = some x then bind t.needs tail else t
  refine ⟨rs.map change ++ arms.map (fun a => bind a tail),by simp,?_⟩
  intro v
  simp only [allAt,List.forall_mem_append,List.forall_mem_map,bind_iff,reader_iff read out]
  constructor
  · rintro ⟨ok,k⟩
    let p := guard arms v ∨ ∃ t ∈ rs, t.gives = some x ∧ contains v t.needs
    refine ⟨p,Or.inl,?_,?_⟩
    · rintro (⟨a,m,h⟩|⟨t,m,e,h⟩)
      · exact k a m h
      have o := ok t m
      simp only [change,if_pos e,bind_iff] at o
      exact o h
    · intro t m
      by_cases e : t.gives = some x
      · intro on
        exact ⟨x,e,.inl ⟨rfl,.inr ⟨t,m,e,(need (other t m) v p).mp on⟩⟩⟩
      · exact (unchanged (other t m) e v p).mpr (by simpa [change,e] using ok t m)
  · rintro ⟨p,trigger,send,ok⟩
    constructor
    · intro t m
      by_cases e : t.gives = some x
      · simp only [change,if_pos e,bind_iff]
        intro on
        obtain ⟨i,g,yes⟩ := ok t m ((need (other t m) v p).mpr on)
        obtain rfl := Option.some.inj (g.symm.trans e)
        exact send (by simpa [setAt] using yes)
      · simpa [change,e] using (unchanged (other t m) e v p).mp (ok t m)
    · exact fun a m h => send (trigger ⟨a,m,h⟩)

private def lifted (arms : List (List A)) : List (List (A ⊕ B)) :=
  arms.map (List.map Sum.inl)

private theorem guard_eq (arms : List (List A)) (v : Val A) (w : Val B) :
    guard (lifted arms) (Sum.elim v w) ↔ guard arms v := by
  constructor
  · rintro ⟨_,m,h⟩
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact ⟨a,ma,fun i hi => h _ (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩
  · rintro ⟨a,m,h⟩
    refine ⟨_,List.mem_map.mpr ⟨a,m,rfl⟩,?_⟩
    intro i hi
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
    exact h j m

private theorem reader_zero (x : X) (arms : List (List X)) (rs : List (Law X))
    (none : ∀ r ∈ rs, x ∉ r.needs) :
    ∃ ss : List (Law X), ss.length ≤ rs.length ∧
      ∀ v, allAt ss v ↔ ∃ p : Prop, (guard arms v → p) ∧ allAt rs (setAt x p v) := by
  refine ⟨rs.filter (fun t => decide (t.gives ≠ some x)),List.length_filter_le _ _,?_⟩
  intro v
  constructor
  · intro h
    refine ⟨True,fun _ => trivial,?_⟩
    intro r m
    by_cases e : r.gives = some x
    · exact fun _ => ⟨x,e,.inl ⟨rfl,trivial⟩⟩
    exact (unchanged (none r m) e v _).mpr (h _ (List.mem_filter.mpr ⟨m,decide_eq_true e⟩))
  · rintro ⟨p,_,h⟩ r m
    obtain ⟨m,n⟩ := List.mem_filter.mp m
    exact (unchanged (none r m) (of_decide_eq_true n) v p).mp (h r m)

private theorem sparse (x : X) (arms : List (List X)) (rs : List (Law X))
    (few : (rs.filter (reader x)).length ≤ 1) :
    ∃ ss : List (Law X), ss.length ≤ rs.length + (arms.length - 1) ∧
      ∀ v, allAt ss v ↔ ∃ p : Prop, (guard arms v → p) ∧ allAt rs (setAt x p v) := by
  have facts := split rs x
  dsimp only at facts
  generalize rs.filter (reader x) = seen at facts few
  generalize rs.filter (fun r => !reader x r) = rest at facts
  obtain ⟨len,read,none,eq⟩ := facts
  cases seen with
  | nil =>
    obtain ⟨ss,size,h⟩ := reader_zero x arms rest none
    have zero (v) : allAt ([] : List (Law X)) v := by simp [allAt]
    exact ⟨ss,by simp at len; omega,fun v => by simpa only [eq,zero,true_and] using h v⟩
  | cons r tail =>
    have emp : tail = [] := by simpa using few
    subst tail
    have use := read r (.head _)
    simp only [List.length_cons,List.length_nil] at len
    have decomp (v) : allAt rs v ↔ obey v r ∧ allAt rest v := by
      rw [eq]
      simp [allAt]
    by_cases e : r.gives = some x
    · obtain ⟨ss,size,h⟩ := reader_zero x arms rest none
      have taut (v) : obey v r := fun hit => ⟨x,e,hit x use⟩
      exact ⟨ss,by omega,fun v => by simpa only [decomp,taut,true_and] using h v⟩
    obtain ⟨ss,size,h⟩ := resolve_one x arms r rest use e none
    exact ⟨ss,by omega,fun v => by simpa only [decomp] using h v⟩

/-- 不读某组项的截面。写到关闭项的律还要保留为拒绝。
    这里对全部布尔赋值给等价，之后才要求显项和隐项分别合法。 -/
def clear (off : Val X) (v : Val X) : Val X := fun x => v x ∧ ¬off x

private noncomputable def blocked (off : Val X) (r : Law X) :=
  decide (∃ x ∈ r.needs, off x)
private noncomputable def suppress (off : Val X) (rs : List (Law X)) :=
  (rs.filter fun r => !blocked off r).map fun r =>
    (⟨r.needs,r.gives.filter (fun x => decide (¬off x))⟩ : Law X)

private theorem prune (off : Val X) (rs : List (Law X)) :
    (rs.filter (blocked off)).length + (suppress off rs).length = rs.length ∧
    ∀ v, allAt (suppress off rs) v ↔ allAt rs (clear off v) := by
  refine ⟨by simpa [suppress] using (List.filter_append_perm (blocked off) rs).length_eq,?_⟩
  intro v
  simp only [suppress,allAt,List.forall_mem_map,obey,Option.filter_eq_some_iff]
  constructor
  · intro h r m ready
    have away : ¬∃ i ∈ r.needs, off i := fun ⟨i,hi,on⟩ => (ready i hi).2 on
    obtain ⟨i,⟨e,n⟩,yes⟩ := h r (List.mem_filter.mpr ⟨m,by simp [blocked,away]⟩)
      (fun i hi => (ready i hi).1)
    exact ⟨i,e,yes,of_decide_eq_true n⟩
  · intro h r m ready
    obtain ⟨m,n⟩ := List.mem_filter.mp m
    have away : ¬∃ i ∈ r.needs, off i := by simpa [blocked] using n
    obtain ⟨i,e,on,off'⟩ := h r m (fun i hi => ⟨ready i hi,fun p => away ⟨i,hi,p⟩⟩)
    exact ⟨i,⟨e,decide_eq_true off'⟩,on⟩

/-- 先把代表位置改作一项任取真假的变量 p。新入口为真时该变量必须为真。 -/
def Implements (b : Alphabet) (rs : List (Clause A b.sym))
    (visible large : Val A → Prop) (x : A) (arms : List (List A)) :=
  ∀ v, large v ↔ visible v ∧
    ∃ (p : Prop) (w : Val b.sym), (guard arms v → p) ∧ b.legal w ∧ Models rs (setAt x p v) w

variable {b : Alphabet} {rs : List (Clause A b.sym)}
    {visible small large : Val A → Prop} {x : A} {arms : List (List A)}

private theorem grow {m n : Nat} (a : Cost visible large m) (h : m ≤ n) :
    Cost visible large n := by
  obtain ⟨b,r,e,l⟩ := a
  exact ⟨b,r,e,Nat.le_trans l h⟩

private theorem under {v : Val A} {p : Prop} {w : Val B} :
    Sum.elim (setAt x p v) w = setAt (.inl x) p (Sum.elim v w) := by
  funext z
  cases z <;> simp [setAt]

private theorem few (impl : Implements b rs visible large x arms)
    (smallRead : (rs.filter (reader (.inl x))).length ≤ 1) :
    Cost visible large (rs.length + (arms.length-1)) := by
  obtain ⟨ss,n,spec⟩ := sparse (.inl x) (lifted arms) rs smallRead
  refine ⟨b,ss,⟨fun _ _ h le z u v => h z (le z u) (le _ v),?_⟩,by simpa [lifted] using n⟩
  intro v
  rw [impl v]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,w,g,h,m⟩
    rw [Models,under] at m
    exact ⟨w,h,(spec _).mpr ⟨p,fun t => g ((guard_eq _ _ _).mp t),m⟩⟩
  · rintro ⟨w,h,m⟩
    obtain ⟨p,g,on⟩ := (spec (Sum.elim v w)).mp m
    exact ⟨p,w,fun a => g ((guard_eq _ _ _).mpr a),h,by rw [Models,under]; exact on⟩

private def extend (b : Alphabet) : Alphabet where
  sym := b.sym ⊕ Bool
  neg := Sum.map b.neg Bool.not
  flip := by rintro (v|v) <;> simp [Sum.map,b.flip]
  different := by
    rintro (v|v)
    · simp [Sum.map,b.different]
    · cases v <;> simp [Sum.map]
  names := b.names.map Sum.inl ++ [.inr false,.inr true]
  full := by
    rintro (v|v)
    · simp [b.full]
    · cases v <;> simp

private noncomputable def rotate (x : A) : A ⊕ B → A ⊕ (B ⊕ Bool)
  | .inl a => if a = x then .inr (.inr true) else .inl a
  | .inr z => .inr (.inl z)

private def move {U V : Type} (f : U → V) (r : Law U) : Law V :=
  ⟨r.needs.map f,r.gives.map f⟩

private theorem moved {U V : Type} (f : U → V) (r : Law U) (v : Val V) :
    obey v (move f r) ↔ obey (v ∘ f) r := by
  simp only [obey,move,contains,List.forall_mem_map,Option.map_eq_some_iff]
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨_,⟨z,m,rfl⟩,h⟩
    exact ⟨z,m,h⟩
  · rintro ⟨z,m,h⟩
    exact ⟨_,⟨z,m,rfl⟩,h⟩

/-- 任意数目的读写都能用一个新隐标记，每个入口各计一律。
    新标记的另一符号不读不写，仍按同一正反相斥背景检查。 -/
theorem supply (impl : Implements b rs visible large x arms) :
    Cost visible large (rs.length+arms.length) := by
  let add (u : List A) : Clause A (b.sym ⊕ Bool) := ⟨u.map Sum.inl, some (.inr (.inr true))⟩
  let rules := rs.map (move (rotate x)) ++ arms.map add
  have ok (v : Val A) (w : Val (b.sym ⊕ Bool)) :
      Models rules v w ↔ Models rs (setAt x (w (.inr true)) v) (w ∘ Sum.inl) ∧
        (guard arms v → w (.inr true)) := by
    have eq : (Sum.elim v w) ∘ (rotate x : A ⊕ b.sym → A ⊕ (b.sym ⊕ Bool)) =
        Sum.elim (setAt x (w (.inr true)) v) (w ∘ Sum.inl) := by
      funext z
      cases z with
      | inl a => by_cases h : a = x <;> simp [rotate,setAt,h]
      | inr a => rfl
    simp only [Models,rules,List.forall_mem_append,List.forall_mem_map,moved,eq]
    apply and_congr_right
    intro _
    simp [add,obey,guard,contains]
  refine ⟨extend b,rules,⟨fun _ _ h le z u v => h z (le z u) (le _ v),?_⟩,by simp [rules]⟩
  intro v
  rw [impl v]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,w,g,legal,model⟩
    let w' : Val (b.sym ⊕ Bool) := Sum.elim w (fun a => a = true ∧ p)
    have h : w' (.inr true) = p := by simp [w']
    refine ⟨w',?_,(ok v w').mpr ?_⟩
    · rintro (u|u)
      · exact legal u
      · cases u <;> simp [w',extend,Sum.map]
    · rw [h]
      exact ⟨model,g⟩
  · rintro ⟨w,legal,model⟩
    obtain ⟨a,g⟩ := (ok v w).mp model
    exact ⟨_,_,g,fun z => legal (.inl z),a⟩

/-- d 表示在旧表端关闭的有号项，通常含代表的反项。两路对举时还关闭另一入口。
    改写前的任意候选都可读写这些项；这里的条件仅约束要恢复的可见关系。 -/
structure Port (visible large small : Val A → Prop) (d : Val A) (x : A)
    (arms : List (List A)) : Prop where
  valid : ∀ v, visible v → ∀ p, visible (clear d (setAt x p v))
  pure : ∀ v, visible v → ∀ p q : Prop, (p → q) →
    small (clear d (setAt x q v)) → small (clear d (setAt x p v))
  read : ∀ v, large v ↔ visible v ∧ small (clear d (setAt x (guard arms v) v))

variable {d : Val A}

private def stop (d : Val A) : Val (A ⊕ B) := Sum.elim d (fun _ => False)

private theorem prepared (e : Exact rs small visible b.legal) (v : Val A) (h : visible (clear d v)) :
    small (clear d v) ↔ ∃ w, b.legal w ∧ Models (suppress (stop d) rs) v w := by
  rw [e.iff,and_iff_right h]
  apply exists_congr
  intro w
  have eq : clear (stop d) (Sum.elim v w) = Sum.elim (clear d v) w := by
    funext i
    cases i <;> simp [clear,stop]
  apply and_congr_right
  intro _
  have hs := (prune (stop d) rs).2 (Sum.elim v w)
  rw [eq] at hs
  exact hs.symm

theorem Port.implements (port : Port visible large small d x arms)
    (e : Exact rs small visible b.legal) :
    Implements b (suppress (stop d) rs) visible large x arms := by
  intro v
  rw [port.read]
  apply and_congr_right
  intro leg
  constructor
  · intro valid
    obtain ⟨w,safe,m⟩ := (prepared e _ (port.valid _ leg _)).mp valid
    exact ⟨_,w,id,safe,m⟩
  · rintro ⟨p,w,g,safe,m⟩
    exact port.pure _ leg _ p g ((prepared e _ (port.valid _ leg p)).mpr ⟨w,safe,m⟩)

def Slice (visible large small : Val A → Prop) :=
  ∃ f : Pin A, (∀ v, visible v → visible (f.fill v)) ∧ (∃ v, large (f.fill v)) ∧
    small = projection visible large f

/-- 多个代表允许共用附加条件。逐个复原只需费用不增；全部复原后再统一取截面。 -/
def Restore (visible large small : Val A → Prop) :=
  ∀ n, Cost visible small n → Cost visible large n

theorem Restore.trans {middle : Val A → Prop}
    (outer : Restore visible large middle) (inner : Restore visible middle small) :
    Restore visible large small := fun n plan => outer n (inner n plan)

theorem Restore.equal_cost (restore : Restore visible large small)
    (cut : Slice visible large small) :
    Gap visible large small 0 := by
  obtain ⟨f,a,h,eq⟩ := cut
  exact discount (fun _ _ _ => ⟨f,fun _ => False,a,h,fun _ _ _ _ u => u.elim,eq,Nat.zero_le _⟩)
    (fun _ p => restore _ p)

private theorem never_read (impl : Implements b rs visible large x arms)
    (n : ∀ r ∈ rs, Sum.inl x ∉ r.needs) :
    Cost visible large rs.length := by
  obtain ⟨ss,size,spec⟩ := reader_zero (.inl x) (lifted arms) rs n
  refine ⟨b,ss,⟨fun _ _ h le z u v => h z (le z u) (le _ v),?_⟩,size⟩
  intro v
  rw [impl v]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,w,g,ok,m⟩
    rw [Models,under] at m
    exact ⟨w,ok,(spec _).mpr ⟨p,fun t => g ((guard_eq _ _ _).mp t),m⟩⟩
  · rintro ⟨w,ok,m⟩
    obtain ⟨p,g,on⟩ := (spec (Sum.elim v w)).mp m
    exact ⟨p,w,fun a => g ((guard_eq _ _ _).mpr a),ok,by rw [Models,under]; exact on⟩

private theorem cut_source (e : Exact rs small visible b.legal)
    (port : Port visible large small d x arms) :
    let ss := suppress (stop d) rs
    let j := (ss.filter (reader (.inl x))).length
    ∃ k, k+j ≤ rs.length ∧ Cost visible
      (fun v => visible v ∧ small (clear d (setAt x False v))) k := by
  let ss := suppress (stop d) rs
  let block := stop (B:=b.sym) (· = x)
  have count : blocked block = reader (.inl x) := by
    funext r
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨a,h,ha⟩
      cases a with
      | inl a => exact (show a = x from ha) ▸ h
      | inr a => exact ha.elim
    · exact fun h => ⟨.inl x,h,rfl⟩
  have n := (prune block ss).1
  rw [count] at n
  have sub : ss.length ≤ rs.length := by
    have le := (prune (stop d) rs).1
    unfold ss
    omega
  refine ⟨(suppress block ss).length,?_,b,suppress block ss,
    ⟨fun _ _ h le z u v => h z (le z u) (le _ v),?_⟩,Nat.le_refl _⟩
  · exact Nat.le_trans (Nat.le_of_eq ((Nat.add_comm ..).trans n)) sub
  intro v
  apply and_congr_right
  intro leg
  rw [prepared e _ (port.valid v leg False)]
  apply exists_congr
  intro w
  have eq : clear block (Sum.elim v w) = Sum.elim (setAt x False v) w := by
    funext i
    cases i <;> simp [block,clear,stop,setAt,and_comm]
  have same := (prune block ss).2 (Sum.elim v w)
  rw [eq] at same
  exact and_congr_right fun _ => same.symm

private theorem direct (visible : Val A → Prop) (rows : List (Law A)) :
    Cost visible (fun v => visible v ∧ ∀ r ∈ rows, obey v r) rows.length := by
  let a : Alphabet := ⟨Empty,id,fun x => x.elim,fun x => x.elim,[],fun x => x.elim⟩
  refine ⟨a,rows.map (move Sum.inl),⟨fun _ _ _ _ x => Empty.elim x,?_⟩,by simp⟩
  intro v
  constructor
  · rintro ⟨hv,f⟩
    refine ⟨hv,fun _ => False,fun x => Empty.elim x,?_⟩
    intro r m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact (moved _ _ _).mpr (f t mt)
  · rintro ⟨hv,w,_,f⟩
    exact ⟨hv,fun r m => (moved _ _ (Sum.elim v w)).mp
      (f _ (List.mem_map.mpr ⟨r,m,rfl⟩))⟩

/-- 原表至多两条律读代表项。给出关闭该项后保留的关系及这两条的实际写法。
    任意候选若至少两读，关闭即可腾出直接接回的费用；否则只需唯一读律消元。 -/
theorem at_most_two {g : List A}
    (port : Port visible large small d x [g])
    (rows : List (Law A)) (size : rows.length ≤ 2)
    (split : ∀ v, large v ↔ (visible v ∧ small (clear d (setAt x False v))) ∧
      (visible v ∧ ∀ r ∈ rows, obey v r)) :
    Restore visible large small := by
  rintro n ⟨b,rs,e,cost⟩
  let ss := suppress (stop d) rs
  by_cases le : (ss.filter (reader (.inl x))).length ≤ 1
  · apply grow (few (port.implements e) le)
    have bound := (prune (stop d) rs).1
    simp only [List.length_cons,List.length_nil]
    omega
  · obtain ⟨m,cheap,part⟩ := cut_source e port
    apply grow (attach split part (direct visible rows))
    unfold ss at le
    omega

private theorem cross_cost {d' : Val A} (x : A) (d : Val A) (on : d' x)
    (rs : List (Clause A B)) :
    ((suppress (stop d) rs).filter (reader (.inl x))).length ≤
      (rs.filter (blocked (stop d'))).length := by
  unfold suppress
  rw [List.filter_map,List.length_map,List.filter_filter,←List.countP_eq_length_filter,
    ←List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro r _ h
  have seen : Sum.inl x ∈ r.needs := by simpa [reader] using (Bool.and_eq_true_iff.mp h).1
  exact decide_eq_true (show ∃ a ∈ r.needs, stop d' a from ⟨.inl x,seen,on⟩)

private theorem two_ports (impl : Implements b rs visible large x arms)
    (size : arms.length ≤ 2) {k : Nat}
    (le : (rs.filter (reader (.inl x))).length ≤ k) :
    Cost visible large (rs.length+k) := by
  by_cases many : 2 ≤ k
  · exact grow (supply impl) (by omega)
  by_cases none : k = 0
  · have off (r) (m : r ∈ rs) : Sum.inl x ∉ r.needs := by
      intro on
      have mem : r ∈ rs.filter (reader (.inl x)) :=
        List.mem_filter.mpr ⟨m,by simp [reader,on]⟩
      have pos := List.length_pos_of_mem mem
      omega
    exact grow (never_read impl off) (by omega)
  exact grow (few impl (by omega)) (by omega)

/-- 仅差入口名的两组原律。可保留任一边，另一边的独占读数抵付新增两路。
    若两边都无读律，旧关系已不需要该输入，无须额外假设两路都有实例。 -/
theorem parallel {x' : A} {d' : Val A}
    (left : Port visible large small d x arms) (right : Port visible large small d' x' arms)
    (size : arms.length ≤ 2) (a : d' x) (c : d x') : Restore visible large small := by
  rintro n ⟨b,rs,e,cost⟩
  have u := (prune (stop d) rs).1
  have v := (prune (stop d') rs).1
  rcases Nat.le_total (rs.filter (blocked (stop d'))).length
      (rs.filter (blocked (stop d))).length with h|h
  · exact grow (two_ports (left.implements e) size (Nat.le_trans (cross_cost x d a rs) h))
      (by omega)
  · exact grow (two_ports (right.implements e) size (Nat.le_trans (cross_cost x' d' c rs) h))
      (by omega)

private noncomputable def exceptKey (x : X) (r : Law X) :=
  r.needs.filter (fun i => decide (i ≠ x))

private theorem no_write {g : List A} (e : Exact rs small visible b.legal)
    (port : Port visible large small d x [g])
    (pure : ¬∃ r ∈ rs, r.gives = some (.inl x)) :
    Cost visible large rs.length := by
  let ss := suppress (stop d) rs
  let key : A ⊕ b.sym := .inl x
  let change (r : Clause A b.sym) :=
    if key ∈ r.needs then bind (g.map Sum.inl)
      ⟨exceptKey key r,r.gives⟩ else r
  have lift (v : Val A) (w : Val b.sym) :
      Models (ss.map change) v w ↔ Models ss (setAt x (guard [g] v) v) w := by
    simp only [Models,List.forall_mem_map,under]
    apply forall_congr'
    intro r
    apply forall_congr'
    intro m
    have no : r.gives ≠ some key := by
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp m
      exact fun eq => pure ⟨_,(List.mem_filter.mp mem).1,(Option.filter_eq_some_iff.mp eq).1⟩
    by_cases h : key ∈ r.needs
    · rw [reader_iff h no]
      have body : contains (Sum.elim v w) (g.map Sum.inl) ↔ guard [g] v := by
        simp [guard,contains]
      simp only [change,if_pos h,bind_iff,body,exceptKey]
    · rw [unchanged h no]
      simp only [change,if_neg h]
  refine ⟨b,ss.map change,⟨e.down,?_⟩,?_⟩
  · intro v
    rw [port.read]
    apply and_congr_right
    intro hv
    rw [prepared e _ (port.valid _ hv _)]
    exact exists_congr fun w => and_congr_right fun _ => (lift v w).symm
  · have size := (prune (stop d) rs).1
    rw [List.length_map]
    unfold ss
    omega

/-- 同时使用的两个代表。若候选从不写 x，可直接替换前件。否则将 x 固定为真，
    至少省去一个后件，再把另一代表改作隐项，用新合取给它一条入口。 -/
theorem paired {g g' : List A} {d' : Val A} {y : A}
    (plain : Port visible large small d x [g])
    (f : Pin A) (on : f.yes x)
    (valid : ∀ v, visible v → visible (f.fill v))
    (live : ∃ v, small (f.fill v))
    (joint : Port visible large (projection visible small f) d' y [g']) :
    Restore visible large small := by
  rintro n ⟨b,rs,e,cost⟩
  by_cases writer : ∃ r ∈ rs, r.gives = some (.inl x)
  · obtain ⟨r,m,h⟩ := writer
    let off : Val b.sym := fun _ => False
    let frame := f.both (hiddenPin b rs f off)
    have mem : r ∈ frame.gone rs :=
      List.mem_filter.mpr ⟨m,decide_eq_true (.inl ⟨_,h,on⟩)⟩
    have pos := List.length_pos_of_mem mem
    obtain ⟨after,eq⟩ := restrict e f off valid live (fun _ _ _ _ n => n.elim)
    apply grow (supply (joint.implements after))
    have size := (prune (stop d') (frame.rest rs)).1
    simp only [List.length_cons,List.length_nil]
    unfold frame at pos size
    omega
  · exact grow (no_write e plain writer) cost

end MedicalHarness.Unified.LayerCosts.Section.Inputs

namespace MedicalHarness.Unified.LayerCosts.Section.Inputs
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {A : Type} {b : Alphabet} {rs : List (Clause A b.sym)}
    {visible small large : Val A → Prop} {x y : A}
    {d d' : Val A} {arms : List (List A)}

private theorem many_ports (impl : Implements b rs visible large x arms) {k : Nat}
    (le : (rs.filter (reader (.inl x))).length ≤ k) :
    Cost visible large (rs.length+k+(arms.length-2)) := by
  by_cases two : 2 ≤ k
  · exact grow (supply impl) (by omega)
  by_cases zero : k = 0
  · have off (r) (m : r ∈ rs) : Sum.inl x ∉ r.needs := by
      intro on
      have mem : r ∈ rs.filter (reader (.inl x)) :=
        List.mem_filter.mpr ⟨m,by simp [reader,on]⟩
      have pos := List.length_pos_of_mem mem
      omega
    exact grow (never_read impl off) (by omega)
  exact grow (few impl (by omega)) (by omega)

/-- 两代表互相可替时，任意多路入口的恢复费用至多为路数减二。
    各路可带自己的合取条件，允许不同路共用条件。 -/
theorem parallel_many
    (left : Port visible large small d x arms) (right : Port visible large small d' y arms)
    (a : d' x) (c : d y) {n : Nat} (plan : Cost visible small n) :
    Cost visible large (n+(arms.length-2)) := by
  obtain ⟨b,rs,e,cost⟩ := plan
  have u := (prune (stop d) rs).1
  have v := (prune (stop d') rs).1
  rcases Nat.le_total (rs.filter (blocked (stop d'))).length
      (rs.filter (blocked (stop d))).length with h|h
  · exact grow (many_ports (left.implements e) (Nat.le_trans (cross_cost x d a rs) h))
      (by omega)
  · exact grow (many_ports (right.implements e) (Nat.le_trans (cross_cost y d' c rs) h))
      (by omega)

end MedicalHarness.Unified.LayerCosts.Section.Inputs
