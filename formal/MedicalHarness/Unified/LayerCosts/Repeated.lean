import MedicalHarness.Unified.LayerCosts.Recovery
import MedicalHarness.Unified.LayerCosts.Separation

/-! 同组可见项截为二项。关系只读组外资料和组内是否全取或是否有入口触发这一位。
    候选律仍可任意读写组内各项及其反号，允许多层和环。 -/
namespace MedicalHarness.Unified.LayerCosts.Section.Repeated
open Global Global.Joint Irredundance Irredundance.Factor Inputs
open scoped Classical

variable {A B : Type} {s t : List Int} {x y : Int} {more : List Int}
    {v : Val Int} {R : Val Int → Prop → Prop}

/-- 组内不重名，不同时列入某项和它的反号，特别地不含零。 -/
structure Group (s : List Int) : Prop where
  unique : s.Nodup
  safe : ∀ i ∈ s, -i ∉ s

def mask (s : List Int) : Val Int := fun i => i ∈ s ∨ -i ∈ s

def core (s : List Int) (v : Val Int) := clear (mask s) v

def pin (s : List Int) : Pin Int := ⟨(· ∈ s),mask s⟩

/-- s 及其反号均不进入组外资料。实际保留的各项由 t 指定。 -/
def allOf (s t : List Int) (R : Val Int → Prop → Prop) (v : Val Int) :=
  Replay.consistent v ∧ R (core s v) (contains v t)

private theorem legal (g : Group s) (incl : t ⊆ s) :
    ∀ v, Replay.consistent v → Replay.consistent ((pin t).fill v) := by
  apply Panel.signed
  intro i hi
  exact ⟨.inr (by simpa using (show i ∈ t from hi)),fun h => g.safe i (incl hi) (incl h)⟩

private theorem core_eq {w : Val Int} (agree : ∀ i, ¬mask s i → (w i ↔ v i)) :
    core s w = core s v := by
  funext i
  apply propext
  exact and_congr_left (agree i)

private theorem core_fill (incl : t ⊆ s) (v : Val Int) :
    core s ((pin t).fill v) = core s v := by
  apply core_eq
  intro i h
  have a : i ∉ t := fun p => h (.inl (incl p))
  have b : -i ∉ t := fun p => h (.inr (incl p))
  simp [Pin.fill,pin,mask,a,b]

private theorem all_fill (g : Group s) (incl : t ⊆ s) (hi : x ∈ s) (v : Val Int) :
    (pin t).fill v x ↔ x ∈ t ∨ v x := by
  have b : -x ∉ t := fun p => g.safe x hi (incl p)
  by_cases a : x ∈ t <;> simp [Pin.fill,pin,mask,a,b]

private theorem same (g : Group s) (incl : t ⊆ s) (v : Val Int) (leg : Replay.consistent v)
    (u : List Int) :
    allOf s u R ((pin t).fill v) ↔ R (core s v) (contains ((pin t).fill v) u) := by
  rw [allOf,core_fill incl,and_iff_right (legal g incl v leg)]

private theorem more_subset : more ⊆ x :: y :: more := by simp

private theorem pair_subset : [x] ⊆ x :: y :: more := by simp

private theorem reduce (g : Group (x::y::more)) :
    allOf (x::y::more) [x,y] R =
      projection Replay.consistent (allOf (x::y::more) (x::y::more) R) (pin more) := by
  funext v
  apply propext
  apply and_congr_right
  intro hv
  rw [same g more_subset v hv]
  have m : contains ((pin more).fill v) more := fun _ h => .inl h
  have hx := all_fill g more_subset (by simp : x ∈ x::y::more) v
  have hy := all_fill g more_subset (by simp : y ∈ x::y::more) v
  have a := List.nodup_cons.mp g.unique
  have b := List.nodup_cons.mp a.2
  have c : x ∉ more := fun h => a.1 (List.mem_cons_of_mem y h)
  have eq : contains ((pin more).fill v) (x::y::more) ↔ contains v [x,y] := by
    simp only [contains,List.forall_mem_cons,hx,hy,b.1,c]
    simpa [contains] using (show v x ∧ v y ∧ contains ((pin more).fill v) more ↔ v x ∧ v y
      from by simp [m])
  rw [eq]

private theorem one (g : Group (x::y::more)) :
    projection Replay.consistent (allOf (x::y::more) [x,y] R) (pin [x]) =
      allOf (x::y::more) [y] R := by
  funext v
  apply propext
  apply and_congr_right
  intro hv
  rw [same g pair_subset v hv]
  have a : y ≠ x := fun eq => (List.nodup_cons.mp g.unique).1 (by simp [eq])
  have hx := all_fill g pair_subset (by simp : x ∈ x::y::more) v
  have hy := all_fill g pair_subset (by simp : y ∈ x::y::more) v
  simp only [contains,List.forall_mem_cons,hx,hy]
  simp [a]

/-- 将每个键代为一个合取。无头律仍为一条拒绝，有头律逐个产生合取的各项。 -/
private def expand (f : A → List B) (r : Law A) : List (Law B) :=
  match r.gives with
  | none => [⟨r.needs.flatMap f,none⟩]
  | some i => (f i).map fun j => ⟨r.needs.flatMap f,some j⟩

private theorem expand_iff (f : A → List B) (w : Val B) (r : Law A) :
    (∀ t ∈ expand f r, obey w t) ↔ obey (fun i => contains w (f i)) r := by
  cases r with
  | mk a h =>
    have ready : contains w (a.flatMap f) ↔ contains (fun i => contains w (f i)) a :=
      List.forall_mem_flatMap
    cases h <;> simp [expand,obey,ready]
    unfold contains
    exact ⟨fun h m i hi => h i hi m,fun h i hi m => h m i hi⟩

private noncomputable def bundle (x : Int) (more : List Int) (i : Int ⊕ A) :=
  if i = .inl x then (x::more).map Sum.inl else [i]

private theorem bundle_iff (x : Int) (more : List Int) (rs : List (Clause Int A))
    (v : Val Int) (w : Val A) :
    Models (rs.flatMap (expand (bundle x more))) v w ↔
      Models rs (setAt x (contains v (x::more)) v) w := by
  have eq : (fun i => contains (Sum.elim v w) (bundle x more i)) =
      Sum.elim (setAt x (contains v (x::more)) v) w := by
    funext i
    cases i with
    | inl j => by_cases h : j = x <;> simp [bundle,h,contains,setAt]
    | inr j => simp [bundle,contains]
  simp only [Models,List.forall_mem_flatMap,expand_iff,eq]

private theorem bundle_size (f : Pin (Int ⊕ A)) (on : f.yes (.inl x)) (more : List Int)
    (rs : List (Clause Int A)) :
    (rs.flatMap (expand (bundle x more))).length ≤ rs.length + (f.gone rs).length * more.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have size : (expand (bundle x more) r).length ≤ 1 + (if f.drop r then more.length else 0) := by
      cases h : r.gives with
      | none => simp [expand,h]
      | some j =>
        by_cases eq : j = .inl x
        · have hit : f.drop r := .inl ⟨j,h,eq ▸ on⟩
          simp [expand,h,bundle,eq,hit,Nat.add_comm]
        · simp [expand,h,bundle,eq]
    by_cases d : f.drop r <;>
      simp only [Pin.gone,List.flatMap_cons,List.length_append,List.length_cons,List.filter_cons,
        decide_eq_true_eq,d,if_true,if_false,Nat.add_mul,Nat.one_mul] at size ih ⊢ <;> omega

private theorem core_set (hx : x ∈ s) (p : Prop) (v : Val Int) :
    core s (setAt x p v) = core s v := by
  apply core_eq
  intro i h
  have a : i ≠ x := by rintro rfl; exact h (.inl hx)
  simp [setAt,a]

private theorem leg_set (h : Replay.consistent v) {p : Prop} (le : p → v x) :
    Replay.consistent (setAt x p v) := by
  have a : sub (setAt x p v) v := by
    rintro _ (⟨rfl,hp⟩ | ⟨_,hv⟩)
    · exact le hp
    · exact hv
  exact fun i hi hn => h i (a i hi) (a _ hn)

variable {b : Alphabet} {rs : List (Clause Int b.sym)}

/-- 若固定 x 截去至多一律，每条写 x 的律也必在其中。仅将 x 本身与
    额外项合取，另一代表 y 仍留在原位。 -/
private theorem sparse (g : Group (x::y::more))
    (e : Exact rs (allOf (x::y::more) [x,y] R) Replay.consistent b.legal)
    (f : Pin (Int ⊕ b.sym)) (on : f.yes (.inl x)) (few : (f.gone rs).length ≤ 1) :
    Cost Replay.consistent (allOf (x::y::more) (x::y::more) R) (rs.length+more.length) := by
  refine ⟨b,rs.flatMap (expand (bundle x more)),⟨e.down,?_⟩,?_⟩
  · intro v
    apply and_congr_right
    intro hv
    have ok := leg_set (x := x) (p := contains v (x::more)) hv (fun p => p _ (by simp))
    have a : y ≠ x := fun eq => (List.nodup_cons.mp g.unique).1 (by simp [eq])
    have eq : contains (setAt x (contains v (x::more)) v) [x,y] =
        contains v (x::y::more) := by
      simp [contains,setAt,a,and_left_comm,and_comm]
    simp only [bundle_iff]
    have ht := e.iff (setAt x (contains v (x::more)) v)
    rw [allOf,and_iff_right ok,and_iff_right ok,eq,core_set (by simp)] at ht
    exact ht
  · exact Nat.le_trans (bundle_size f on more rs)
      (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right more.length few) _)

/-- 新隐项只用正向，反号保留在字母表中，原有每一对仍互斥。 -/
private def extra (b : Alphabet) : Alphabet where
  sym := b.sym ⊕ Bool
  neg := Sum.map b.neg Bool.not
  flip := by rintro (i|i) <;> simp [Sum.map,b.flip]
  different := by
    rintro (i|i)
    · simp [Sum.map,b.different]
    · cases i <;> simp [Sum.map]
  names := b.names.map Sum.inl ++ [.inr false,.inr true]
  full := by
    rintro (i|i)
    · simp [b.full]
    · cases i <;> simp

private def shift (y : Int) : Int ⊕ A → Int ⊕ (A ⊕ Bool)
  | .inl i => if i = y then .inr (.inr true) else .inl i
  | .inr i => .inr (.inl i)

private def rename (f : A → B) (r : Law A) : Law B :=
  ⟨r.needs.map f,r.gives.map f⟩

private theorem rename_iff (f : A → B) (r : Law A) (w : Val B) :
    obey w (rename f r) ↔ obey (w ∘ f) r := by
  cases r with
  | mk a h => cases h <;> simp [obey,rename,contains,Function.comp]

/-- 只在合法背景上要求这一位向上封闭。 -/
def Up (s : List Int) (R : Val Int → Prop → Prop) :=
  ∀ v, Replay.consistent v → ∀ p q : Prop, (p → q) → R (core s v) p → R (core s v) q

/-- 组外确有一个可行取值，强制组内全取。 -/
def Forces (s : List Int) (R : Val Int → Prop → Prop) :=
  ∃ v, Replay.consistent v ∧ R (core s v) True ∧ ¬R (core s v) False

private theorem single (hy : y ∈ s) (hv : Replay.consistent v)
    {p : Prop} (h : p → v y) :
    allOf s [y] R (setAt y p v) ↔ R (core s v) p := by
  rw [allOf,and_iff_right (leg_set hv h),core_set hy]
  simp [contains,setAt]

/-- 已只剩 y 时，将它改作一个新隐项。新项若为真就产生全组，
    任一合法赋值均能用是否全取为新项选值。 -/
private theorem dense (hy : y ∈ s) (up : Up s R)
    (e : Exact rs (allOf s [y] R) Replay.consistent b.legal) :
    Cost Replay.consistent (allOf s s R) (rs.length+s.length) := by
  let out (i : Int) : Clause Int (b.sym ⊕ Bool) := ⟨[.inr (.inr true)],some (.inl i)⟩
  let table := rs.map (rename (shift y)) ++ s.map out
  have eq (v : Val Int) (w : Val (b.sym ⊕ Bool)) :
      Models table v w ↔ Models rs (setAt y (w (.inr true)) v) (w ∘ Sum.inl) ∧
      (w (.inr true) → contains v s) := by
    have f : Sum.elim v w ∘ (shift y : Int ⊕ b.sym → _) =
        Sum.elim (setAt y (w (.inr true)) v) (w ∘ Sum.inl) := by
      funext i
      cases i with
      | inl j => by_cases a : j = y <;> simp [shift,setAt,a]
      | inr j => rfl
    simp only [Models,table,List.forall_mem_append,List.forall_mem_map,rename_iff,f]
    apply and_congr_right
    intro _
    simp [out,obey,contains]
    exact ⟨fun h p i hi => h i hi p,fun h i hi p => h p i hi⟩
  refine ⟨extra b,table,⟨fun _ _ h le z u a => h z (le z u) (le _ a),?_⟩,by simp [table]⟩
  intro v
  apply and_congr_right
  intro hv
  constructor
  · intro m
    have a := (single (R := R) hy hv (p := contains v s) (fun p => p y hy)).mpr m
    obtain ⟨_,w,leg,model⟩ := (e.iff _).mp a
    let t : Val (b.sym ⊕ Bool) := Sum.elim w (fun j => j = true ∧ contains v s)
    refine ⟨t,?_,(eq v t).mpr ?_⟩
    · rintro (i|i)
      · exact leg i
      · cases i <;> simp [t,extra,Sum.map]
    · have u : t (.inr true) = contains v s := by simp [t]
      rw [u]
      exact ⟨model,id⟩
  · rintro ⟨w,leg,all⟩
    obtain ⟨model,yes⟩ := (eq v w).mp all
    have le : w (.inr true) → v y := fun p => yes p y hy
    apply up v hv _ _ yes
    apply (single hy hv le).mp
    exact (e.iff _).mpr ⟨leg_set hv le,_,fun i => leg (.inl i),model⟩

private theorem forced_point (g : Group s) (force : Forces s R) :
    ∃ v, allOf s s R v ∧ contains v s ∧
      ∀ i ∈ s, ¬allOf s s R (clear (· = i) v) := by
  obtain ⟨v,hv,a,u⟩ := force
  have refl : s ⊆ s := fun _ h => h
  let w := (pin s).fill v
  have h : contains w s := fun _ hi => .inl hi
  have eq : core s w = core s v := core_fill refl v
  refine ⟨w,⟨legal g refl v hv,by rw [eq,propext (iff_true_intro h)];exact a⟩,h,?_⟩
  intro i hi bad
  have same' : core s (clear (· = i) w) = core s w := by
    apply core_eq
    intro j n
    have ne : j ≠ i := by rintro rfl;exact n (.inl hi)
    simp [clear,ne]
  have fail : ¬contains (clear (· = i) w) s := fun p => (p i hi).2 rfl
  have r := bad.2
  rw [same',eq,propext (iff_false_intro fail)] at r
  exact u r

/-- 在同一截面按被删的不同可见后件计数。 -/
private theorem remove (g : Group (x::y::more)) (force : Forces (x::y::more) R) :
    Removal Replay.consistent (allOf (x::y::more) (x::y::more) R)
      (allOf (x::y::more) [x,y] R) more.length := by
  intro b rs e
  obtain ⟨w,model,yes,no⟩ := forced_point g force
  have smaller : allOf (x::y::more) [x,y] R w := by
    have incl : [x,y] ⊆ x::y::more := by simp
    have a : contains w [x,y] := fun i hi => yes i (incl hi)
    exact ⟨model.1,by rw [propext (iff_true_intro a),← propext (iff_true_intro yes)];exact model.2⟩
  rw [reduce g] at smaller
  refine ⟨pin more,fun _ => False,legal g more_subset,⟨w,smaller.2⟩,
    fun _ _ _ _ h => h.elim,reduce g,?_⟩
  apply count (List.nodup_cons.mp (List.nodup_cons.mp g.unique).2).2
    (fun i r => r.gives = some (.inl i))
  · intro i hi
    have inside := more_subset (x := x) (y := y) hi
    have reset : put (clear (· = i) w) i = w := by
      funext j
      by_cases a : j = i <;> simp [put,clear,a,yes i inside]
    have ok : Replay.consistent (clear (· = i) w) :=
      fun z hz hn => model.1 z hz.1 hn.1
    obtain ⟨r,m,h,_⟩ := e.fire (x := i) (no i inside) ok (by rw [reset];exact model)
    exact ⟨r,List.mem_filter.mpr ⟨m,decide_eq_true (.inl ⟨_,h,hi⟩)⟩,h⟩
  · intro i _ j _ r a d
    exact Sum.inl.inj (Option.some.inj (a.symm.trans d))

/-- 共同出口截为两个，恰少其余项数那么多律。结论逐预算成立，
    不预设候选律的方向，也不假设存在最优表。 -/
theorem outputs (g : Group (x::y::more)) (up : Up (x::y::more) R)
    (force : Forces (x::y::more) R) :
    Gap Replay.consistent (allOf (x::y::more) (x::y::more) R)
      (allOf (x::y::more) [x,y] R) more.length := by
  apply discount (remove g force)
  rintro m ⟨b,rs,e,cost⟩
  let f := (pin [x]).both (hiddenPin b rs (pin [x]) (fun _ => False))
  by_cases few : (f.gone rs).length ≤ 1
  · obtain ⟨a,ss,ok,n⟩ := sparse g e f (show x ∈ [x] by simp) few
    exact ⟨a,ss,ok,by omega⟩
  · obtain ⟨v,hv,on,_⟩ := forced_point g force
    have h : allOf (x::y::more) [y] R v := by
      have a : contains v [y] := by simpa [contains] using (on y (by simp))
      exact ⟨hv.1,by rw [propext (iff_true_intro a),← propext (iff_true_intro on)];exact hv.2⟩
    rw [← one g] at h
    obtain ⟨after,split⟩ := restrict e (pin [x]) (fun _ => False) (legal g pair_subset)
      ⟨v,h.2⟩ (fun _ _ _ _ u => u.elim)
    rw [one g] at after
    obtain ⟨a,ss,ok,n⟩ := dense (y := y) (by simp) up after
    unfold f at few
    simp only [List.length_cons] at n
    exact ⟨a,ss,ok,by omega⟩

/-- 纯入口在是否触发这一位上向下封闭。 -/
def Down (s : List Int) (R : Val Int → Prop → Prop) :=
  ∀ v, Replay.consistent v → ∀ p q : Prop, (p → q) → R (core s v) q → R (core s v) p

private def edit (x : Int) (p : Prop) (v : Val Int) := clear (· = -x) (setAt x p v)

private theorem neq_neg (g : Group s) (hi : x ∈ s) (hj : y ∈ s) :
    x ≠ -y := fun h => g.safe y hj (h ▸ hi)

private theorem edit_valid (g : Group s) (hx : x ∈ s) (v : Val Int)
    (hv : Replay.consistent v) (p : Prop) : Replay.consistent (edit x p v) := by
  rintro i ⟨a|b,c⟩ ⟨d|e,f⟩
  · exact g.safe x hx (by rw [← a.1,d.1];exact hx)
  · exact f (congrArg Neg.neg a.1)
  · exact c (by rw [← d.1,Int.neg_neg])
  · exact hv i b.2 e.2

private theorem core_edit (hx : x ∈ s) (p : Prop) (v : Val Int) :
    core s (edit x p v) = core s v := by
  apply core_eq
  intro i n
  have a : i ≠ x := by rintro rfl;exact n (.inl hx)
  have b : i ≠ -x := by rintro rfl;exact n (.inr (by simpa using hx))
  simp [edit,clear,setAt,a,b]

private theorem edit_on (g : Group s) (hx : x ∈ s) (p : Prop) (v : Val Int) :
    edit x p v x ↔ p := by
  simp [edit,clear,setAt,neq_neg g hx hx]

private theorem edit_else (g : Group s) (hx : x ∈ s) (hy : y ∈ s) (ne : y ≠ x)
    (p : Prop) (v : Val Int) : edit x p v y ↔ v y := by
  simp [edit,clear,setAt,ne,neq_neg g hy hx]

private theorem port {u a : List Int} (g : Group s) (hx : x ∈ s) (down : Down s R)
    (test : ∀ v, contains (edit x (Inputs.guard [a] v) v) u ↔ contains v s) :
    Port Replay.consistent (allOf s s R) (allOf s u R) (· = -x) x [a] := by
  have ok (v : Val Int) (hv : Replay.consistent v) (p : Prop) :
      allOf s u R (edit x p v) ↔ R (core s v) (contains (edit x p v) u) := by
    rw [allOf,and_iff_right (edit_valid g hx v hv p),core_edit hx]
  refine ⟨edit_valid g hx,?_,?_⟩
  · intro v hv p q le h
    apply (ok v hv p).mpr
    refine down v hv _ _ ?_ ((ok v hv q).mp h)
    intro original i hi
    obtain ⟨⟨eq,yes⟩|a,b⟩ := original i hi
    · exact ⟨.inl ⟨eq,le yes⟩,b⟩
    · exact ⟨.inr a,b⟩
  · intro v
    apply and_congr_right
    intro hv
    exact ((ok v hv _).trans (by rw [test])).symm

/-- 共同输入截为两个，最少律数不变。给出一个可行组外背景即可，
    不要求输入真的改变模型。 -/
private theorem inputs_live (g : Group (x::y::more)) (down : Down (x::y::more) R)
    (live : ∃ v, Replay.consistent v ∧ R (core (x::y::more) v) False) :
    Gap Replay.consistent (allOf (x::y::more) (x::y::more) R)
      (allOf (x::y::more) [x,y] R) 0 := by
  have hx : x ∈ x::y::more := by simp
  have hy : y ∈ x::y::more := by simp
  have ne : y ≠ x := fun h => (List.nodup_cons.mp g.unique).1 (by simp [h])
  obtain ⟨v,hv,m⟩ := live
  let w := edit y False v
  have hw := edit_valid g hy v hv False
  have single' : allOf (x::y::more) [y] R w := by
    refine ⟨hw,?_⟩
    have no : ¬contains w [y] := fun p => (edit_on g hy _ _).mp (p y (by simp))
    rw [propext (iff_false_intro no),core_edit hy]
    exact m
  have pair : allOf (x::y::more) [x,y] R w := by
    refine ⟨hw,?_⟩
    exact down w hw _ _ (fun p => fun i hi => p i ((show [y] ⊆ [x,y] by simp) hi)) single'.2
  rw [← one g] at single'
  rw [reduce g] at pair
  apply Restore.equal_cost _ ⟨pin more,legal g more_subset,⟨w,pair.2⟩,reduce g⟩
  apply Inputs.paired (x := x) (y := y) (g := x::more) (g' := x::y::more)
    (d := (· = -x)) (d' := (· = -y)) _ (pin [x]) (show x ∈ [x] by simp)
    (legal g pair_subset) ⟨w,single'.2⟩
  · rw [one g]
    apply port g hy down
    intro v
    simp only [contains,List.forall_mem_cons,edit_on g hy]
    simp [Inputs.guard,contains]
  · apply port g hx down
    intro v
    simp only [contains,List.forall_mem_cons,edit_on g hx,edit_else g hx hy ne]
    simp [Inputs.guard,contains,and_left_comm,and_comm]

/-- 共同输入的截二只要求向下封闭。若连未触发的合法背景都没有，
    则两边可见关系都为空，费用也相同。 -/
theorem inputs (g : Group (x::y::more)) (down : Down (x::y::more) R) :
    Gap Replay.consistent (allOf (x::y::more) (x::y::more) R)
      (allOf (x::y::more) [x,y] R) 0 := by
  by_cases live : ∃ v, Replay.consistent v ∧ R (core (x::y::more) v) False
  · exact inputs_live g down live
  · have empty (t : List Int) : allOf (x::y::more) t R = fun _ => False := by
      funext v
      apply propext
      exact iff_false_intro fun h =>
        live ⟨v,h.1,down v h.1 False _ False.elim h.2⟩
    intro n
    simp only [empty,Nat.zero_le,true_and,Nat.sub_zero]

/-- 互相替代的入口。每路有一个独占的 i，可带本路合取条件。 -/
def routes (keys : List Int) (aux : Int → List Int) :=
  keys.map (fun i => i::aux i)

def anyOf (s : List Int) (arms : List (List Int)) (R : Val Int → Prop → Prop) (v : Val Int) :=
  Replay.consistent v ∧ R (core s v) (Inputs.guard arms v)

/-- 有一个组外背景，在无路触发时可行，触发时不可行。 -/
def Rejects (s : List Int) (R : Val Int → Prop → Prop) :=
  ∃ v, Replay.consistent v ∧ R (core s v) False ∧ ¬R (core s v) True

/-- 固定附加条件为真，关闭截去的入口。 -/
def routePin (more extra : List Int) : Pin Int :=
  ⟨(· ∈ extra),fun i => mask extra i ∨ i ∈ more⟩

variable {keys extra : List Int} {aux : Int → List Int}

private theorem disjoint (g : Group (keys ++ extra)) (hi : x ∈ keys) : x ∉ extra :=
  fun hj => (List.nodup_append.mp g.unique).2.2 x hi x hj rfl

private theorem route_legal (g : Group (keys ++ extra)) (more : List Int) :
    ∀ v, Replay.consistent v → Replay.consistent ((routePin more extra).fill v) := by
  apply Panel.signed
  intro i h
  have a : i ∈ extra := h
  exact ⟨.inl (.inr (by simpa using a)),
    fun b => g.safe i (List.mem_append_right _ a) (List.mem_append_right _ b)⟩

private theorem trigger (v : Val Int) (on : contains v extra)
    (incl : ∀ i ∈ keys, aux i ⊆ extra) :
    Inputs.guard (routes keys aux) v ↔ ∃ i ∈ keys, v i := by
  constructor
  · rintro ⟨_,m,yes⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact ⟨i,hi,yes i (by simp)⟩
  · rintro ⟨i,hi,p⟩
    refine ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact p
    · exact on j (incl i hi h)

private theorem both (x y : Int) (v : Val Int) : Inputs.guard [[x],[y]] v ↔ v x ∨ v y := by
  simp [Inputs.guard,contains]

private theorem route_reduce (g : Group ((x::y::more) ++ extra))
    (incl : ∀ i ∈ x::y::more, aux i ⊆ extra) :
    anyOf ((x::y::more) ++ extra) [[x],[y]] R = projection Replay.consistent
      (anyOf ((x::y::more) ++ extra) (routes (x::y::more) aux) R) (routePin more extra) := by
  funext v
  apply propext
  apply and_congr_right
  intro hv
  let w := (routePin more extra).fill v
  have on : contains w extra := fun _ h => .inl h
  have same : core ((x::y::more) ++ extra) w = core ((x::y::more) ++ extra) v := by
    apply core_eq
    intro i away
    have u : i ∉ extra := fun h => away (.inl (List.mem_append_right _ h))
    have a : -i ∉ extra := fun h => away (.inr (List.mem_append_right _ h))
    have d : i ∉ more := fun h => away (.inl (List.mem_append_left _ (more_subset h)))
    simp [w,routePin,Pin.fill,mask,u,a,d]
  have value (i : Int) (hi : i ∈ x::y::more) : w i ↔ v i ∧ i ∉ more := by
    have a := disjoint g hi
    have c : -i ∉ extra := fun h =>
      g.safe i (List.mem_append_left _ hi) (List.mem_append_right _ h)
    simp [w,routePin,Pin.fill,mask,a,c]
  have u := List.nodup_cons.mp (List.nodup_append.mp g.unique).1
  have a : x ∉ more := fun h => u.1 (List.mem_cons_of_mem y h)
  have c := (List.nodup_cons.mp u.2).1
  have eq : (∃ i ∈ x::y::more, w i) ↔ v x ∨ v y := by
    constructor
    · rintro ⟨i,m,yes⟩
      obtain ⟨p,no⟩ := (value i m).mp yes
      simp at m
      rcases m with rfl|rfl|h
      · exact .inl p
      · exact .inr p
      · exact (no h).elim
    · rintro (p|p)
      · exact ⟨x,by simp,(value x (by simp)).mpr ⟨p,a⟩⟩
      · exact ⟨y,by simp,(value y (by simp)).mpr ⟨p,c⟩⟩
  rw [anyOf,and_iff_right (route_legal g more v hv),same,trigger w on incl,eq,both]

/-- 沿用未添加 i 时的隐见证，添加后必有一条读 i 的律新失效。
    该律的所有其他显前件都在旧点成立。 -/
private theorem direct_reader {old : Val Int → Prop}
    (e : Exact rs old Replay.consistent b.legal) (ok : old v) (leg : Replay.consistent (put v x))
    (bad : ¬old (put v x)) :
    ∃ r ∈ rs, Sum.inl x ∈ r.needs ∧ vis r (put v x) := by
  obtain ⟨_,w,hw,m⟩ := (e.iff _).mp ok
  apply Classical.byContradiction
  intro no
  apply bad
  refine (e.iff _).mpr ⟨leg,w,hw,?_⟩
  intro r mem h
  obtain ⟨front,back⟩ := body.mp h
  have before : vis r v := fun j mj =>
    (front _ mj).resolve_right fun eq => no ⟨r,mem,eq ▸ mj,front⟩
  obtain ⟨i,a,on⟩ := m r mem (body.mpr ⟨before,back⟩)
  cases i with
  | inl i => exact ⟨_,a,.inl on⟩
  | inr i => exact ⟨_,a,on⟩

private theorem route_point (g : Group (keys ++ extra))
    (incl : ∀ i ∈ keys, aux i ⊆ extra) (fail : Rejects (keys ++ extra) R) :
    let old := anyOf (keys ++ extra) (routes keys aux) R
    ∃ w, old w ∧ ∀ i ∈ keys, ¬w i ∧ Replay.consistent (put w i) ∧ ¬old (put w i) := by
  obtain ⟨v,hv,ok,no⟩ := fail
  let w := (pin extra).fill (core (keys ++ extra) v)
  have leg : Replay.consistent w :=
    legal g (List.subset_append_right _ _) _ (fun i a c => hv i a.1 c.1)
  have same : core (keys ++ extra) w = core (keys ++ extra) v := by
    unfold w
    rw [core_fill (List.subset_append_right keys extra)]
    exact core_eq (fun i n => by simp [core,clear,n])
  have on : contains w extra := fun _ h => .inl h
  have off (i) (hi : i ∈ keys) : ¬w i := by
    rintro (a|b)
    · exact disjoint g hi a
    · exact b.1.2 (.inl (List.mem_append_left _ hi))
  have cold : ¬Inputs.guard (routes keys aux) w :=
    fun h => let ⟨i,hi,p⟩ := (trigger w on incl).mp h;off i hi p
  refine ⟨w,⟨leg,by rw [same,propext (iff_false_intro cold)];exact ok⟩,?_⟩
  intro i hi
  have inside := List.mem_append_left extra hi
  have neg : ¬w (-i) := by
    rintro (a|b)
    · exact g.safe i inside (List.mem_append_right _ a)
    · exact b.1.2 (.inr (by simpa using inside))
  refine ⟨off i hi,?_,?_⟩
  · rintro j (p|rfl) (q|a)
    · exact leg j p q
    · exact neg (by rw [← a,Int.neg_neg];exact p)
    · exact neg q
    · exact g.safe j inside (by rw [a];exact inside)
  · intro yes
    have hot : Inputs.guard (routes keys aux) (put w i) :=
      (trigger _ (fun j hj => Or.inl (on j hj)) incl).mpr ⟨i,hi,.inr rfl⟩
    have same' : core (keys ++ extra) (put w i) = core (keys ++ extra) w := by
      apply core_eq
      intro j n
      have ne : j ≠ i := by rintro rfl;exact n (.inl inside)
      simp [put,ne]
    have a := yes.2
    rw [same',same,propext (iff_true_intro hot)] at a
    exact no a

/-- 每条被截去的路都要有一条只读该独占入口的律。各路共用同一背景，
    因此收费位置不同。 -/
theorem route_remove (g : Group ((x::y::more) ++ extra))
    (incl : ∀ i ∈ x::y::more, aux i ⊆ extra) (fail : Rejects ((x::y::more) ++ extra) R) :
    Removal Replay.consistent (anyOf ((x::y::more) ++ extra) (routes (x::y::more) aux) R)
      (anyOf ((x::y::more) ++ extra) [[x],[y]] R) more.length := by
  intro b rs e
  obtain ⟨w,ok,step⟩ := route_point g incl fail
  have reduced := route_reduce (R := R) g incl
  have live : anyOf ((x::y::more) ++ extra) [[x],[y]] R w := by
    have cold : ¬Inputs.guard (routes (x::y::more) aux) w := by
      rintro ⟨_,hm,h⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      exact (step i hi).1 (h i (by simp))
    have off : ¬(w x ∨ w y) := fun h =>
      h.elim (step x (by simp)).1 (step y (by simp)).1
    refine ⟨ok.1,?_⟩
    rw [both,propext (iff_false_intro off),← propext (iff_false_intro cold)]
    exact ok.2
  rw [reduced] at live
  refine ⟨routePin more extra,fun _ => False,route_legal g more,⟨w,live.2⟩,
    fun _ _ _ _ h => h.elim,reduced,?_⟩
  have nd := (List.nodup_append.mp g.unique).1
  apply count (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    (fun i r => Sum.inl i ∈ r.needs ∧ vis r (put w i))
  · intro i hi
    have inGroup := more_subset (x := x) (y := y) hi
    obtain ⟨_,leg,bad⟩ := step i inGroup
    obtain ⟨r,m,read,front⟩ := direct_reader e ok leg bad
    have off : (routePin more extra).off i := ⟨.inr hi,disjoint g inGroup⟩
    exact ⟨r,List.mem_filter.mpr ⟨m,decide_eq_true (.inr ⟨_,read,off⟩)⟩,read,front⟩
  · rintro i hi j _ r ⟨read,_⟩ ⟨_,front⟩
    exact (front i read).resolve_left (step i (more_subset hi)).1

private def exclude (x y : Int) : Val Int := fun i => i = -x ∨ i = y

private theorem alt_port (g : Group s) (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y)
    (down : Down s R) {simple : List (List Int)}
    (shape : ∀ v, Inputs.guard simple v ↔ v x ∨ v y) (arms : List (List Int)) :
    Port Replay.consistent (anyOf s arms R) (anyOf s simple R) (exclude x y) x arms := by
  let change (v : Val Int) (p : Prop) := clear (exclude x y) (setAt x p v)
  have leg (v : Val Int) (hv : Replay.consistent v) (p : Prop) : Replay.consistent (change v p) := by
    have mon : sub (change v p) (edit x p v) := fun _ h => ⟨h.1,fun a => h.2 (.inl a)⟩
    exact fun i a c => edit_valid g hx v hv p i (mon _ a) (mon _ c)
  have eq (v : Val Int) (hv : Replay.consistent v) (p : Prop) :
      anyOf s simple R (change v p) ↔ R (core s v) p := by
    have same : core s (change v p) = core s v := by
      apply core_eq
      intro i n
      have a : i ≠ x := by rintro rfl;exact n (.inl hx)
      have c : i ≠ -x := by rintro rfl;exact n (.inr (by simpa using hx))
      have d : i ≠ y := by rintro rfl;exact n (.inl hy)
      simp [change,clear,setAt,exclude,a,c,d]
    rw [anyOf,and_iff_right (leg v hv p),same,shape]
    simp [change,clear,setAt,exclude,neq_neg g hx hx,ne]
  refine ⟨leg,?_,?_⟩
  · intro v hv p q le m
    exact (eq v hv p).mpr (down v hv p q le ((eq v hv q).mp m))
  · intro v
    apply and_congr_right
    intro hv
    exact (eq v hv _).symm

/-- 任选保留的代表都能承接整个析取。另一代表及所选代表的反号关闭。 -/
theorem route_ports (g : Group s) (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y)
    (down : Down s R) (arms : List (List Int)) :
    ∃ d d', d' x ∧ d y ∧
      Port Replay.consistent (anyOf s arms R) (anyOf s [[x],[y]] R) d x arms ∧
      Port Replay.consistent (anyOf s arms R) (anyOf s [[x],[y]] R) d' y arms := by
  exact ⟨exclude x y,exclude y x,.inr rfl,.inr rfl,
    alt_port g hx hy ne down (both _ _) _,
    alt_port g hy hx (Ne.symm ne) down (fun v => (both x y v).trans or_comm) _⟩

end MedicalHarness.Unified.LayerCosts.Section.Repeated

namespace MedicalHarness.Unified.LayerCosts.Section.Repeated
open Global Global.Joint Irredundance Irredundance.Factor Inputs
open scoped Classical

variable {x y : Int} {more extra : List Int} {aux : Int → List Int}
    {R : Val Int → Prop → Prop}

/-- 各路附加项可重叠。固定附加条件为真且只保留两个独占入口时，
    最少律数恰少其余独占入口的个数。 -/
theorem alternatives (g : Group ((x::y::more) ++ extra))
    (incl : ∀ i ∈ x::y::more, aux i ⊆ extra)
    (down : Down ((x::y::more) ++ extra) R) (fail : Rejects ((x::y::more) ++ extra) R) :
    Gap Replay.consistent (anyOf ((x::y::more) ++ extra) (routes (x::y::more) aux) R)
      (anyOf ((x::y::more) ++ extra) [[x],[y]] R) more.length := by
  have ne : x ≠ y :=
    fun h => (List.nodup_cons.mp (List.nodup_append.mp g.unique).1).1 (by simp [h])
  obtain ⟨d,d',a,c,left,right⟩ := route_ports g (by simp) (by simp) ne down (routes (x::y::more) aux)
  apply discount (route_remove g incl fail)
  intro n plan
  simpa [routes] using Inputs.parallel_many left right a c plan

/-- 只含独占项的通常析取。 -/
theorem disjunction (g : Group (x::y::more)) (down : Down (x::y::more) R)
    (fail : Rejects (x::y::more) R) :
    Gap Replay.consistent (anyOf (x::y::more) (routes (x::y::more) (fun _ => [])) R)
      (anyOf (x::y::more) [[x],[y]] R) more.length := by
  simpa using alternatives (x := x) (y := y) (more := more) (extra := []) (R := R)
    (aux := fun _ => []) (by simpa using g) (by simp) (by simpa using down) (by simpa using fail)

/-- 仅去掉每路自带的附加条件，全部独占项仍留在原表上，最少律数相等。
    附加项没有从可见字母表消失，正反互斥仍检查。 -/
theorem without_extras (g : Group ((x::y::more) ++ extra))
    (incl : ∀ i ∈ x::y::more, aux i ⊆ extra)
    (down : Down ((x::y::more) ++ extra) R) (fail : Rejects ((x::y::more) ++ extra) R) :
    Gap Replay.consistent (anyOf ((x::y::more) ++ extra) (routes (x::y::more) aux) R)
      (anyOf ((x::y::more) ++ extra) (routes (x::y::more) (fun _ => [])) R) 0 := by
  intro n
  simp only [Nat.zero_le,true_and,Nat.sub_zero]
  exact (alternatives g incl down fail n).trans
    (alternatives (aux := fun _ => []) g (by simp) down fail n).symm

end MedicalHarness.Unified.LayerCosts.Section.Repeated
