import MedicalHarness.Unified.Projection
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-! 有限子句表的消元、逆填及分书减项证书。
    一个 Nat 是一个有号证据键。第二位 Bool 指此键在模型中有无，
    不能把没有正证据读成有明否证据。 -/
namespace MedicalHarness.Unified.Elimination

open Projection

abbrev Lit := Nat × Bool
abbrev Row := List Lit
abbrev Rows := List Row
abbrev Model := Std.HashSet Nat

def decode (m : Model) : Nat → Prop := fun a => a ∈ m

def clause (r : Row) : Clause Nat := fun a b => (a,b) ∈ r

def theory (rs : Rows) : System Nat := fun c => ∃ r ∈ rs, clause r = c

def holds (m : Model) (t : Lit) := m.contains t.1 == t.2

def satisfied (m : Model) (r : Row) := r.any (holds m)

theorem holds_iff (m : Model) (a : Nat) (b : Bool) :
    holds m (a,b) = true ↔ (decode m a ↔ b = true) := by
  unfold decode
  rw [← Std.HashSet.contains_iff_mem]
  cases b <;> simp [holds]

theorem satisfied_iff (m : Model) (r : Row) :
    satisfied m r = true ↔ sat (decode m) (clause r) := by
  simp [satisfied,List.any_eq_true,Prod.exists,holds_iff,sat,clause]

theorem models_iff (m : Nat → Prop) (rs : Rows) :
    models (theory rs) m ↔ ∀ r ∈ rs, sat m (clause r) := by
  constructor
  · exact fun h r hr => h _ ⟨r,hr,rfl⟩
  · rintro h _ ⟨r,hr,rfl⟩
    exact h _ hr

theorem all_iff (m : Model) (rs : Rows) :
    rs.all (satisfied m) = true ↔ models (theory rs) (decode m) := by
  simp only [List.all_eq_true,models_iff,satisfied_iff]

/-- 仅丢弃同键在同一行上同时要求有和无的恒真行。 -/
def clean (r : Row) := !(r.any fun t => t.2 && r.contains (t.1,false))

theorem clean_iff (r : Row) : clean r = true ↔ ¬taut (clause r) := by
  have h : (r.any fun t => t.2 && r.contains (t.1,false)) = true ↔ taut (clause r) := by
    simp [taut,clause,List.any_eq_true,Prod.exists]
  rw [clean,Bool.not_eq_true']
  exact Bool.eq_false_iff.trans (not_congr h)

def side (x : Nat) (b : Bool) (rs : Rows) := rs.filter (·.contains (x,b))

theorem mem_side {x : Nat} {b : Bool} {rs : Rows} {r : Row} :
    r ∈ side x b rs ↔ r ∈ rs ∧ clause r x b := by simp [side,clause]

/-- 新行按键排序去重。逻辑只用成员关系，不依赖散列表的迭代顺序。 -/
def combine (x : Nat) (r s : Row) : Row :=
  (Std.HashSet.ofList ((r ++ s).filter (·.1 != x))).toList.mergeSort
    (fun a b => a.1 < b.1 || (a.1 == b.1 && (!a.2 || b.2)))

theorem combine_eq (x : Nat) (r s : Row) :
    clause (combine x r s) = merge x (clause r) (clause s) := by
  funext a b
  simp [combine,clause,merge,Std.HashSet.mem_ofList,and_comm,and_or_left]

def pairs (x : Nat) (rs : Rows) : Rows :=
  let neg := side x false rs
  ((side x true rs).flatMap fun r => neg.map (combine x r)).filter clean

theorem pair_iff {x : Nat} {rs : Rows} {e : Clause Nat} :
    theory (pairs x rs) e ↔ ¬taut e ∧ ∃ r ∈ rs, clause r x true ∧
      ∃ s ∈ rs, clause s x false ∧ e = merge x (clause r) (clause s) := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨ht,ok⟩ := List.mem_filter.mp ht
    refine ⟨(clean_iff _).mp ok,?_⟩
    obtain ⟨r,hr,k⟩ := List.mem_flatMap.mp ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp k
    exact ⟨r,(mem_side.mp hr).1,(mem_side.mp hr).2,s,(mem_side.mp hs).1,
           (mem_side.mp hs).2,combine_eq x r s⟩
  · rintro ⟨h,r,hr,p,s,hs,n,rfl⟩
    refine ⟨_,List.mem_filter.mpr ⟨?_,(clean_iff _).mpr ?_⟩,combine_eq x r s⟩
    · exact List.mem_flatMap.mpr ⟨r,mem_side.mpr ⟨hr,p⟩,
        List.mem_map.mpr ⟨s,mem_side.mpr ⟨hs,n⟩,rfl⟩⟩
    · rwa [combine_eq]



/-- 每行只进最早会动到它的那一桶。末桶保留所有剩余行，包括空行。 -/
structure Order where
  stop : Nat
  rank : Nat → Nat

def slot (o : Order) : Row → Nat
  | [] => o.stop
  | t :: r => min (o.rank t.1) (slot o r)

theorem slot_le (o : Order) (r : Row) : slot o r ≤ o.stop := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons t r ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

theorem slot_le_lit {o : Order} {r : Row} {a : Nat} {b : Bool}
    (h : clause r a b) : slot o r ≤ o.rank a := by
  unfold clause at h
  induction r with
  | nil => contradiction
  | cons t r ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih hr)

abbrev Table := Std.HashMap Nat Rows

def push (o : Order) (db : Table) (r : Row) : Table :=
  let i := slot o r
  db.insert i (r :: db.getD i [])

def load (o : Order) (db : Table) (rs : Rows) : Table := rs.foldl (push o) db

theorem push_iff (o : Order) (db : Table) (r s : Row) (i : Nat) :
    r ∈ (push o db s).getD i [] ↔ r ∈ db.getD i [] ∨ r = s ∧ slot o r = i := by
  unfold push
  rw [Std.HashMap.getD_insert]
  by_cases h : slot o s = i
  · simp [h]
    grind
  · simp [h]
    grind

theorem load_iff (o : Order) (db : Table) (rs : Rows) (r : Row) (i : Nat) :
    r ∈ (load o db rs).getD i [] ↔ r ∈ db.getD i [] ∨ r ∈ rs ∧ slot o r = i := by
  unfold load
  induction rs generalizing db with
  | nil => simp
  | cons s rs ih =>
    rw [List.foldl_cons,ih,push_iff,List.mem_cons]
    grind

def Valid (o : Order) (db : Table) :=
  ∀ i r, r ∈ db.getD i [] → slot o r = i ∧ ¬taut (clause r)

theorem load_valid {o : Order} {db : Table} {rs : Rows} (h : Valid o db)
    (ok : ∀ r ∈ rs, clean r = true) : Valid o (load o db rs) := by
  intro i r hr
  rcases (load_iff _ _ _ _ _).mp hr with hold | ⟨new,k⟩
  · exact h _ _ hold
  · exact ⟨k,(clean_iff _).mp (ok r new)⟩

def live (db : Table) (k : Nat) : System Nat :=
  fun c => ∃ i, k ≤ i ∧ theory (db.getD i []) c

theorem start (o : Order) (rs : Rows) : live (load o ∅ rs) 0 = theory rs := by
  funext c
  apply propext
  constructor
  · rintro ⟨i,_,r,hr,rfl⟩
    rcases (load_iff _ _ _ _ _).mp hr with h | h
    · simp at h
    · exact ⟨r,h.1,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨_,Nat.zero_le _,r,(load_iff _ _ _ _ _).mpr (.inr ⟨hr,rfl⟩),rfl⟩

theorem finish {o : Order} {db : Table} (h : Valid o db) :
    live db o.stop = theory (db.getD o.stop []) := by
  funext c
  apply propext
  constructor
  · rintro ⟨i,hi,r,hr,rfl⟩
    have e : i = o.stop := Nat.le_antisymm (by rw [← (h i r hr).1]; exact slot_le _ _) hi
    exact ⟨r,e ▸ hr,rfl⟩
  · exact fun hc => ⟨_,Nat.le_refl _,hc⟩

/-- 只要当前变量位置正确，含它的任意生效行必在本桶。 -/
theorem in_bucket {o : Order} {db : Table} {k x : Nat} {b : Bool}
    {c : Clause Nat} (h : Valid o db) (hx : o.rank x = k)
    (hc : live db k c) (p : c x b) : theory (db.getD k []) c := by
  obtain ⟨i,hi,r,hr,rfl⟩ := hc
  have e : i = k := Nat.le_antisymm (by
    rw [← (h i r hr).1,← hx]
    exact slot_le_lit p) hi
  exact ⟨r,e ▸ hr,rfl⟩


def ready (o : Order) (k x : Nat) (rs : Rows) :=
  o.rank x == k && rs.all (fun r => r.contains (x,true) || r.contains (x,false)) &&
    (pairs x rs).all (fun r => k < slot o r)

theorem remove_bucket {o : Order} {db : Table} {k x : Nat}
    (h : Valid o db) (test : ready o k x (db.getD k []) = true) :
    live (load o db (pairs x (db.getD k []))) (k+1) = remove x (live db k) := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true,
             List.contains_iff_mem,decide_eq_true_eq] at test
  obtain ⟨⟨hx,touch⟩,later⟩ := test
  funext c
  apply propext
  constructor
  · rintro ⟨i,hi,t,ht,rfl⟩
    rcases (load_iff _ _ _ _ _).mp ht with old | ⟨fresh,_⟩
    · obtain ⟨e,ok⟩ := h _ _ old
      refine ⟨ok,.inl ⟨⟨i,by omega,t,old,rfl⟩,?_⟩⟩
      intro b p
      have bound : slot o t ≤ o.rank x := slot_le_lit p
      omega
    · obtain ⟨ok,r,hr,p,s,hs,n,e⟩ := pair_iff.mp
        (show theory (pairs x (db.getD k [])) (clause t) from ⟨t,fresh,rfl⟩)
      exact ⟨ok,.inr ⟨_,_,⟨k,Nat.le_refl _,r,hr,rfl⟩,(h _ _ hr).2,p,
                         ⟨k,Nat.le_refl _,s,hs,rfl⟩,(h _ _ hs).2,n,e⟩⟩
  · rintro ⟨ok,⟨⟨i,hi,r,hr,rfl⟩,u⟩|⟨c,d,hc,_,p,hd,_,n,rfl⟩⟩
    · have ne : i ≠ k := by
        rintro rfl
        exact (touch _ hr).elim (u true) (u false)
      exact ⟨i,by omega,r,(load_iff _ _ _ _ _).mpr (.inl hr),rfl⟩
    · obtain ⟨r,hr,rfl⟩ := in_bucket h hx hc p
      obtain ⟨s,hs,rfl⟩ := in_bucket h hx hd n
      obtain ⟨t,ht,he⟩ := (pair_iff (x:=x) (rs:=db.getD k [])).mpr
        ⟨ok,r,hr,p,s,hs,n,rfl⟩
      exact ⟨_,later _ ht,t,(load_iff _ _ _ _ _).mpr (.inr ⟨ht,rfl⟩),he⟩


/-- 逆序只看正侧。输入可能在待填位置已有旧值，故显式忽略，再覆盖。 -/
abbrev Step := Nat × Rows

def other (m : Model) (x : Nat) (r : Row) :=
  r.any fun t => t.1 != x && holds m t

def needed (m : Model) (step : Step) :=
  step.2.any fun r => !(other m step.1 r)

def fill (m : Model) (step : Step) : Model :=
  if needed m step then m.insert step.1 else m.erase step.1

def extend (steps : List Step) (m : Model) := steps.foldl fill m

theorem other_iff (m : Model) (x : Nat) (r : Row) :
    other m x r = true ↔ outside x (decode m) (clause r) := by
  simp [other,List.any_eq_true,Prod.exists,holds_iff,outside,clause,and_left_comm]

theorem needed_iff {o : Order} {db : Table} {k x : Nat} (m : Model)
    (h : Valid o db) (hx : o.rank x = k) :
    needed m (x,side x true (db.getD k [])) = true ↔ demand x (live db k) (decode m) := by
  unfold needed
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r,hr,n⟩
    obtain ⟨a,p⟩ := mem_side.mp hr
    refine ⟨_,⟨k,Nat.le_refl _,r,a,rfl⟩,(h _ _ a).2,p,?_⟩
    exact fun w => Bool.eq_false_iff.mp (Bool.not_eq_true' _ ▸ n) ((other_iff _ _ _).mpr w)
  · rintro ⟨c,hc,_,p,miss⟩
    obtain ⟨r,hr,rfl⟩ := in_bucket h hx hc p
    refine ⟨r,mem_side.mpr ⟨hr,p⟩,?_⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact fun w => miss ((other_iff _ _ _).mp w)

theorem fill_eq {o : Order} {db : Table} {k x : Nat} (m : Model)
    (h : Valid o db) (hx : o.rank x = k) :
    decode (fill m (x,side x true (db.getD k []))) = supply x (live db k) (decode m) := by
  funext a
  apply propext
  rw [supply,← needed_iff m h hx]
  unfold fill decode
  split <;> rename_i t <;> simp [t,Std.HashSet.mem_insert,Std.HashSet.mem_erase] <;> grind

structure Result where
  rows : Rows
  steps : List Step

/-- 消元过程只读当前桶，写入尚未经过的桶，不再扫描整表。 -/
def scan (o : Order) (db : Table) (k : Nat) (acc : List Step) : List Nat → Option Result
  | [] => some ⟨db.getD o.stop [],acc⟩
  | x :: xs =>
    let rs := db.getD k []
    if ready o k x rs then
      scan o (load o db (pairs x rs)) (k+1) ((x,side x true rs) :: acc) xs
    else none

theorem scan_sound {o : Order} {db : Table} {k : Nat} {acc : List Step} {xs : List Nat}
    {out : Result} (h : Valid o db) (len : k + xs.length = o.stop)
    (ok : scan o db k acc xs = some out) :
    theory out.rows = project (live db k) xs ∧
      ∀ m, ∃ t, extend out.steps m = extend acc t ∧
        decode t = restore (live db k) xs (decode m) := by
  induction xs generalizing k db acc with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    simp only [scan,Option.some.injEq] at ok
    subst out
    exact ⟨by rw [len,finish h]; rfl, fun m => ⟨m,rfl,rfl⟩⟩
  | cons x xs ih =>
    rw [scan] at ok
    split at ok
    · rename_i test
      have valid : Valid o (load o db (pairs x (db.getD k []))) :=
        load_valid h fun r hr => (List.mem_filter.mp hr).2
      have pos : o.rank x = k := by
        exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1
      obtain ⟨e,steps⟩ := ih valid (by simp only [List.length_cons] at len; omega) ok
      rw [remove_bucket h test] at e steps
      refine ⟨e,fun m => ?_⟩
      obtain ⟨t,ext,rt⟩ := steps m
      refine ⟨fill t (x,side x true (db.getD k [])),ext,?_⟩
      rw [fill_eq t h pos,rt,restore]
    · contradiction

def schedule (xs : List Nat) : Order :=
  let n := xs.length
  let pos := Std.HashMap.ofList xs.zipIdx
  ⟨n,fun x => pos.getD x n⟩

def run (rs : Rows) (xs : List Nat) : Option Result :=
  let o := schedule xs
  if rs.all clean then scan o (load o ∅ rs) 0 [] xs else none

/-- 计算出的整张剩余表恰等于抽象消元，实际逆填函数逐值实现抽象逆填。 -/
theorem run_sound {rs : Rows} {xs : List Nat} {out : Result} (ok : run rs xs = some out) :
    theory out.rows = project (theory rs) xs ∧
      ∀ m, decode (extend out.steps m) = restore (theory rs) xs (decode m) := by
  unfold run at ok
  dsimp only at ok
  split at ok
  · rename_i cleanRows
    have valid : Valid (schedule xs) ∅ := by simp [Valid]
    obtain ⟨e,h⟩ := scan_sound (load_valid valid (List.all_eq_true.mp cleanRows))
      (Nat.zero_add _) ok
    rw [start] at e h
    refine ⟨e,fun m => ?_⟩
    obtain ⟨t,t₁,t₂⟩ := h m
    rw [t₁]
    exact t₂
  · contradiction



/-- 每一组共用一个值。方本按同一方次取一值，病日按同一起点取一值，
    未启用的键不限制它。零只是无启用项时的任意见证。 -/
abbrev Group := List (Nat × List Nat)

def compatible (gs : List Group) (m : Nat → Prop) : Prop :=
  ∀ g ∈ gs, ∃ v, ∀ t ∈ g, m t.1 → v ∈ t.2

def accepts (m : Model) (g : Group) : Bool :=
  (0 :: g.flatMap Prod.snd).any fun v =>
    g.all fun t => !m.contains t.1 || t.2.contains v

theorem accepts_iff (m : Model) (gs : List Group) :
    gs.all (accepts m) = true ↔ compatible gs (decode m) := by
  simp only [List.all_eq_true,accepts,List.any_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Std.HashSet.contains_iff_mem,
    List.contains_iff_mem,compatible,decode]
  constructor
  · intro h g hg
    obtain ⟨v,_,hv⟩ := h g hg
    exact ⟨v,fun t ht e => (hv t ht).resolve_left (fun f => f e)⟩
  · intro h g hg
    obtain ⟨v,hv⟩ := h g hg
    by_cases active : ∃ t ∈ g, t.1 ∈ m
    · obtain ⟨s,hs,y⟩ := active
      refine ⟨v,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s,hs,hv s hs y⟩),?_⟩
      exact fun t ht => Classical.or_iff_not_imp_left.mpr fun u => hv t ht (Classical.byContradiction u)
    · exact ⟨0,List.mem_cons_self,fun t ht => .inl fun e => active ⟨t,ht,e⟩⟩

structure Input where
  full : Rows
  pivots : List Nat
  visible : Model
  groups : List Group

def protectedKeys (gs : List Group) : Model :=
  Std.HashSet.ofList (gs.flatMap fun g => g.map Prod.fst)

theorem mem_protected {gs : List Group} {g : Group} {t : Nat × List Nat}
    (hg : g ∈ gs) (ht : t ∈ g) : t.1 ∈ protectedKeys gs := by
  rw [protectedKeys,Std.HashSet.mem_ofList,List.contains_iff_mem]
  exact List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨t,ht,rfl⟩⟩

/-- 仅限制隐去的方本或时间等测试键。若新表能推出其中一项，拒绝套用此证书。 -/
def safe (p : Input) : Bool :=
  let keys := protectedKeys p.groups
  let hidden := Std.HashSet.ofList p.pivots
  p.pivots.all (fun x => !p.visible.contains x) &&
  keys.toList.all (fun x => p.visible.contains x || hidden.contains x) &&
  p.full.all (fun r => r.all fun t =>
    !t.2 || p.visible.contains t.1 || !keys.contains t.1)

def computed (p : Input) : Option Result :=
  if safe p then
    match run p.full p.pivots with
    | none => none
    | some out =>
      if out.rows.all (fun r => r.all fun t => p.visible.contains t.1) then some out else none
  else none

def visibleOnly (p : Input) (m : Nat → Prop) (a : Nat) := a ∈ p.visible ∧ m a

def agrees (p : Input) (u v : Nat → Prop) : Prop := ∀ a ∈ p.visible, u a ↔ v a

def realizes (p : Input) (v : Nat → Prop) : Prop :=
  ∃ u, models (theory p.full) u ∧ compatible p.groups u ∧ agrees p u v

theorem safe_iff (p : Input) :
    safe p = true ↔ (∀ x ∈ p.pivots, x ∉ p.visible) ∧
      (∀ x ∈ protectedKeys p.groups, x ∈ p.visible ∨ x ∈ p.pivots) ∧
      ∀ x ∈ protectedKeys p.groups, x ∉ p.visible → neverPositive (theory p.full) x := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,Std.HashSet.contains_iff_mem,Std.HashSet.mem_toList,
      Std.HashSet.mem_ofList,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨a,b⟩,d⟩
    refine ⟨a,b,?_⟩
    rintro x hk nx _ ⟨r,hr,rfl⟩ hit
    exact (d r hr (x,true) hit).elim
      (fun h => h.elim (fun f => f rfl) nx) (fun h => h hk)
  · rintro ⟨a,b,d⟩
    refine ⟨⟨a,b⟩,?_⟩
    rintro r hr ⟨x,_|_⟩ hit
    · exact .inl (.inl (by simp))
    · by_cases hv : x ∈ p.visible
      · exact .inl (.inr hv)
      · exact .inr fun hk => d x hk hv _ ⟨r,hr,rfl⟩ hit

theorem computed_spec {p : Input} {out : Result} (ok : computed p = some out) :
    safe p = true ∧ run p.full p.pivots = some out ∧
    ∀ r ∈ out.rows, ∀ t ∈ r, t.1 ∈ p.visible := by
  unfold computed at ok
  split at ok
  · rename_i h
    split at ok
    · contradiction
    · rename_i val e
      split at ok
      · rename_i hv
        cases ok
        exact ⟨h,e,by simpa only [List.all_eq_true,Std.HashSet.contains_iff_mem] using hv⟩
      · contradiction
  · contradiction



theorem projects {s : System Nat} {u : Nat → Prop} (h : models s u) (xs : List Nat) :
    models (project s xs) u := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih (forward x s u h)

theorem compatible_mono {gs : List Group} {u v : Nat → Prop}
    (hu : compatible gs u) (e : ∀ a ∈ protectedKeys gs, v a → u a) :
    compatible gs v := by
  intro g hg
  obtain ⟨d,h⟩ := hu g hg
  exact ⟨d,fun t ht y => h _ ht (e _ (mem_protected hg ht) y)⟩

theorem reverse {p : Input} {v : Nat → Prop} (safeTable : safe p = true)
    (h : models (project (theory p.full) p.pivots) v)
    (d : compatible p.groups (visibleOnly p v)) :
    let u := restore (theory p.full) p.pivots v
    models (theory p.full) u ∧ compatible p.groups u ∧ agrees p u v := by
  obtain ⟨miss,cover,neg⟩ := (safe_iff p).mp safeTable
  obtain ⟨model,sameValues⟩ := construction _ _ _ h
  have eq : agrees p (restore (theory p.full) p.pivots v) v :=
    fun a ha => sameValues a (fun hx => miss _ hx ha)
  refine ⟨model,compatible_mono d ?_,eq⟩
  intro a ha t
  by_cases y : a ∈ p.visible
  · exact ⟨y,(eq _ y).mp t⟩
  · exact False.elim (no_invention _ _ _ (neg a ha y) ((cover a ha).resolve_left y) t)

/-- 取任意可见赋值。精确扩充当且仅当余表和可见方本、日次等结构条件同时满足。 -/
theorem extension_iff {p : Input} {out : Result} (ok : computed p = some out)
    (v : Nat → Prop) :
    realizes p v ↔ models (theory out.rows) v ∧ compatible p.groups (visibleOnly p v) := by
  obtain ⟨a,b,d⟩ := computed_spec ok
  have e := (run_sound b).1
  constructor
  · rintro ⟨u,h,g,eq⟩
    have hu : models (theory out.rows) u := by rw [e]; exact projects h _
    refine ⟨(models_iff _ _).mpr ?_,compatible_mono g (fun x _ y => (eq x y.1).mpr y.2)⟩
    intro r hr
    obtain ⟨x,t,hx,w⟩ := (models_iff _ _).mp hu r hr
    exact ⟨x,t,hx,(eq x (d r hr (x,t) hx)).symm.trans w⟩
  · rintro ⟨h,g⟩
    rw [e] at h
    exact ⟨_,reverse a h g⟩

/-- 逆向见证由有限表实际算出，不需要枚举未见赋值。 -/
theorem extension_computes {p : Input} {out : Result} {m : Model}
    (ok : computed p = some out) (h : realizes p (decode m)) :
    let u := decode (extend out.steps m)
    models (theory p.full) u ∧ compatible p.groups u ∧ agrees p u (decode m) := by
  obtain ⟨safeTable,t,_⟩ := computed_spec ok
  obtain ⟨eh,eg⟩ := (extension_iff ok _).mp h
  obtain ⟨e,compute⟩ := run_sound t
  rw [e] at eh
  dsimp only
  rw [compute]
  exact reverse safeTable eh eg


/-! 有些消元子句已经由分书推出，有些可由分书加保留项推出。
    对这两类都要正面给出归谬链，不能仅凭一次求解失败删去。 -/

def unblocked (bad r : Row) : Row := r.filter (fun t => !bad.contains t)

def opposite (t : Lit) : Lit := (t.1,!t.2)

/-- 假定目标每个文字都假。提示行只剩一个文字时，它必真，
    故把它的反面加入已假表。所有文字已假的提示行结束证明。 -/
def refuted (base : Std.HashSet Row) (bad : Row) : Rows → Bool
  | [] => false
  | r :: rs =>
    if base.contains r then
      match unblocked bad r with
      | [] => rs.isEmpty
      | [t] => refuted base (opposite t :: bad) rs
      | _ => false
    else false

theorem still_true {u : Nat → Prop} {bad r : Row} (hr : sat u (clause r))
    (neg : ¬sat u (clause bad)) : sat u (clause (unblocked bad r)) := by
  obtain ⟨a,b,h,w⟩ := hr
  refine ⟨a,b,List.mem_filter.mpr ⟨h,?_⟩,w⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact fun e => neg ⟨a,b,List.contains_iff_mem.mp e,w⟩

theorem block_opposite {u : Nat → Prop} {bad : Row} {t : Lit}
    (p : sat u (clause [t])) (neg : ¬sat u (clause bad)) :
    ¬sat u (clause (opposite t :: bad)) := by
  obtain ⟨a,b,h,k⟩ := p
  have e : (a,b) = t := List.mem_singleton.mp h
  subst t
  rintro ⟨x,y,hy,w⟩
  rcases List.mem_cons.mp hy with hxy | z
  · simp [opposite] at hxy
    obtain ⟨rfl,rfl⟩ := hxy
    cases b <;> simp_all
  · exact neg ⟨x,y,z,w⟩

theorem refuted_sound {base : Rows} {bad : Row} {hints : Rows}
    (ok : refuted (Std.HashSet.ofList base) bad hints = true)
    {u : Nat → Prop} (model : models (theory base) u) :
    sat u (clause bad) := by
  induction hints generalizing bad with
  | nil => contradiction
  | cons r rs ih =>
    rw [refuted] at ok
    split at ok
    · rename_i used
      have hr : r ∈ base := by
        simpa only [Std.HashSet.contains_iff_mem,Std.HashSet.mem_ofList,List.contains_iff_mem] using used
      apply Classical.byContradiction
      intro neg
      have w := still_true ((models_iff _ _).mp model r hr) neg
      split at ok
      · rename_i h
        rw [h] at w
        obtain ⟨_,_,v,_⟩ := w
        exact List.not_mem_nil v
      · rename_i t h
        rw [h] at w
        exact block_opposite w neg (ih ok)
      · contradiction
    · contradiction


structure Failure where
  row : Row
  model : Model
  neighbors : List Model

structure Certificate where
  home : Rows
  kept : List Failure
  omitted : List (Failure × Rows)
  redundant : List (Row × Rows)
  derived : List (Row × Rows)
  seed : Model

def extra (c : Certificate) : Rows := c.kept.map Failure.row
def basis (c : Certificate) : Rows := c.home ++ extra c
def erased (c : Certificate) : Rows := c.omitted.map (fun f => f.1.row)
def listed (c : Certificate) : Rows := basis c ++ erased c ++ c.redundant.map Prod.fst

/-- 用双向成员检验，无须信任行号或输出顺序。 -/
def sameRows (s t : Rows) : Bool :=
  let S := Std.HashSet.ofList s
  let T := Std.HashSet.ofList t
  s.all T.contains && t.all S.contains

theorem sameRows_iff (s t : Rows) :
    sameRows s t = true ↔ ∀ r, r ∈ s ↔ r ∈ t := by
  simp only [sameRows,Bool.and_eq_true,List.all_eq_true,Std.HashSet.contains_iff_mem,
    Std.HashSet.mem_ofList,List.contains_iff_mem]
  exact ⟨fun h r => ⟨h.1 r,h.2 r⟩,fun h => ⟨fun r => (h r).mp,fun r => (h r).mpr⟩⟩

def justified (c : Certificate) (out : Rows) : Bool :=
  let S := Std.HashSet.ofList c.home
  let T := Std.HashSet.ofList (basis c)
  let O := Std.HashSet.ofList out
  sameRows (out ++ c.derived.map Prod.fst) (listed c) &&
  c.derived.all (fun r => refuted O r.1 r.2) &&
  c.redundant.all (fun r => refuted S r.1 r.2) &&
  c.omitted.all (fun r => refuted T r.1.row r.2)

theorem home_basis {c : Certificate} {v : Nat → Prop} :
    models (theory (basis c)) v ↔ models (theory c.home) v ∧
      ∀ r ∈ extra c, sat v (clause r) := by
  simp only [basis,models_iff,List.mem_append]
  grind

theorem justified_iff {c : Certificate} {out : Rows} (ok : justified c out = true)
    (v : Nat → Prop) : models (theory out) v ↔ models (theory (basis c)) v := by
  simp only [justified,Bool.and_eq_true,List.all_eq_true,sameRows_iff] at ok
  obtain ⟨⟨⟨sameSet,derived⟩,red⟩,dropped⟩ := ok
  constructor
  · intro h
    apply (models_iff _ _).mpr
    intro r hr
    have a := (sameSet r).mpr (List.mem_append_left _ (List.mem_append_left _ hr))
    rcases List.mem_append.mp a with old | newRow
    · exact (models_iff _ _).mp h r old
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp newRow
      exact refuted_sound (derived _ hx) h
  · intro h
    apply (models_iff _ _).mpr
    intro r hr
    have a := (sameSet r).mp (List.mem_append_left _ hr)
    simp only [listed,erased,List.mem_append,List.mem_map] at a
    rcases a with (b|⟨r',hr',rfl⟩)|⟨r',hr',rfl⟩
    · exact (models_iff _ _).mp h r b
    · exact refuted_sound (dropped _ hr') h
    · exact refuted_sound (red _ hr') (home_basis.mp h).1

def witness (p : Input) (rs : Rows) (m : Model) : Bool :=
  m.toList.all p.visible.contains && p.groups.all (accepts m) && rs.all (satisfied m)

def resists (p : Input) (c : Certificate) (f : Failure) : Bool :=
  witness p c.home f.model && !satisfied f.model f.row

def useful (p : Input) (c : Certificate) : Bool :=
  let kept := extra c
  c.kept.all (fun f => resists p c f &&
    kept.all (fun r => r == f.row || satisfied f.model r)) &&
  c.omitted.all (fun f => resists p c f.1)

def accepted (p : Input) (c : Certificate) (out : Result) : Bool :=
  justified c out.rows && useful p c && witness p (basis c) c.seed &&
    (extra c).all (fun r => r.all fun t => p.visible.contains t.1)

def check (p : Input) (c : Certificate) : Bool :=
  match computed p with
  | none => false
  | some out => accepted p c out

theorem check_eq {p : Input} {out : Result} (c : Certificate) (ok : computed p = some out) :
    check p c = accepted p c out := by simp [check,ok]

theorem witness_sound {p : Input} {rs : Rows} {m : Model} (ok : witness p rs m = true) :
    compatible p.groups (visibleOnly p (decode m)) ∧ models (theory rs) (decode m) := by
  simp only [witness,Bool.and_eq_true,accepts_iff,all_iff] at ok
  exact ⟨compatible_mono ok.1.2 (fun _ _ y => y.2),ok.2⟩

theorem check_spec {p : Input} {c : Certificate} (ok : check p c = true) :
    ∃ out, computed p = some out ∧ justified c out.rows = true ∧
      useful p c = true ∧ witness p (basis c) c.seed = true := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i out h
    simp only [accepted,Bool.and_eq_true] at ok
    exact ⟨out,h,ok.1.1.1,ok.1.1.2,ok.1.2⟩

theorem same_signature {p : Input} {c : Certificate} (ok : check p c = true) :
    ∀ r ∈ extra c, ∀ t ∈ r, t.1 ∈ p.visible := by
  obtain ⟨out,h,_⟩ := check_spec ok
  rw [check_eq c h,accepted,Bool.and_eq_true] at ok
  simpa only [List.all_eq_true,Std.HashSet.contains_iff_mem] using ok.2

/-- 分书加保留行和可见的结构条件，恰刻画所有能回到整表的可见赋值。 -/
theorem certificate_iff {p : Input} {c : Certificate} (ok : check p c = true)
    (v : Nat → Prop) :
    realizes p v ↔ models (theory (basis c)) v ∧ compatible p.groups (visibleOnly p v) := by
  obtain ⟨out,t,j,_,_⟩ := check_spec ok
  rw [extension_iff t,justified_iff j]

theorem nonempty {p : Input} {c : Certificate} (ok : check p c = true) :
    realizes p (decode c.seed) := by
  obtain ⟨_,_,_,_,w⟩ := check_spec ok
  exact (certificate_iff ok _).mpr (witness_sound w).symm


def localModel (p : Input) (c : Certificate) (v : Nat → Prop) :=
  models (theory c.home) v ∧ compatible p.groups (visibleOnly p v)

theorem resists_sound {p : Input} {c : Certificate} {f : Failure}
    (ok : resists p c f = true) :
    localModel p c (decode f.model) ∧ ¬sat (decode f.model) (clause f.row) := by
  simp only [resists,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,satisfied_iff] at ok
  exact ⟨(witness_sound ok.1).symm,ok.2⟩

theorem drop_one {p : Input} {c : Certificate} {f : Failure}
    (ok : check p c = true) (member : f ∈ c.kept) :
    localModel p c (decode f.model) ∧
      (∀ r ∈ extra c, r ≠ f.row → sat (decode f.model) (clause r)) ∧
      ¬sat (decode f.model) (clause f.row) ∧ ¬realizes p (decode f.model) := by
  obtain ⟨_,_,_,w,_⟩ := check_spec ok
  simp only [useful,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    beq_iff_eq,satisfied_iff] at w
  obtain ⟨a,b⟩ := w.1 f member
  obtain ⟨g,d⟩ := resists_sound a
  refine ⟨g,fun r hr ne => (b r hr).resolve_left ne,d,fun h => ?_⟩
  exact d ((home_basis.mp ((certificate_iff ok _).mp h).1).2 _ (List.mem_map.mpr ⟨f,member,rfl⟩))

/-- 每个真子集都放过至少一个不能扩充的本书模型。 -/
theorem irredundant {p : Input} {c : Certificate} {part : Rows}
    (ok : check p c = true) (sub : ∀ r ∈ part, r ∈ extra c)
    (missing : ∃ r ∈ extra c, r ∉ part) :
    ∃ m : Model, localModel p c (decode m) ∧ models (theory part) (decode m) ∧
      ¬realizes p (decode m) := by
  obtain ⟨r,hr,miss⟩ := missing
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
  obtain ⟨a,b,_,d⟩ := drop_one ok hf
  exact ⟨f.model,a,(models_iff _ _).mpr fun s hs => b s (sub _ hs) (fun e => miss (e ▸ hs)),d⟩

/-- 对所有消元剩余行，完整区分哪一行单独就能排除本书模型。
    另被其余保留项蕴涵的行也可能有这种单项效力。 -/
theorem loss_iff {p : Input} {c : Certificate} {out : Result} {r : Row}
    (ok : check p c = true) (runOk : computed p = some out) (hr : r ∈ out.rows) :
    (∃ v, localModel p c v ∧ ¬sat v (clause r)) ↔ r ∈ extra c ∨ r ∈ erased c := by
  obtain ⟨out',outOk,h,w,_⟩ := check_spec ok
  rw [runOk] at outOk
  cases outOk
  simp only [justified,Bool.and_eq_true,List.all_eq_true,sameRows_iff] at h
  simp only [useful,Bool.and_eq_true,List.all_eq_true] at w
  constructor
  · rintro ⟨v,⟨a,_⟩,d⟩
    have listedRow := (h.1.1.1 r).mp (List.mem_append_left _ hr)
    simp only [listed,basis,List.mem_append,List.mem_map] at listedRow
    rcases listedRow with ((y|y)|y)|⟨s,hs,rfl⟩
    · exact False.elim (d ((models_iff _ _).mp a r y))
    · exact .inl y
    · exact .inr y
    · exact False.elim (d (refuted_sound (h.1.2 _ hs) a))
  · rintro (kept|erasedRow)
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp kept
      exact ⟨_,resists_sound (w.1 _ hf).1⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp erasedRow
      exact ⟨_,resists_sound (w.2 _ hf)⟩





/-! 即使允许重写全部附加子句，能否再少一行？
    若两份排除证据在其共同取值上还有一份可扩充解释，
    则任何对全部可扩充解释成立的单句都不能同时排除这两份。 -/

def between (u v w : Model) :=
  u.toList.all (fun a => !v.contains a || w.contains a) &&
  w.toList.all (fun a => u.contains a || v.contains a)

theorem split_clause {u v w : Model} {d : Clause Nat} (b : between u v w = true)
    (ok : sat (decode w) d) : sat (decode u) d ∨ sat (decode v) d := by
  simp only [between,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Std.HashSet.contains_iff_mem] at b
  obtain ⟨a,t,h,wit⟩ := ok
  cases t
  · have no : a ∉ w := fun k => Bool.noConfusion (wit.mp k)
    by_cases y : a ∈ u
    · have n := (b.1 a y).resolve_right no
      exact .inr ⟨a,false,h,by simp [decode,n]⟩
    · exact .inl ⟨a,false,h,by simp [decode,y]⟩
  · rcases b.2 _ (wit.mpr rfl) with y | y
    · exact .inl ⟨a,true,h,by simp [decode,y]⟩
    · exact .inr ⟨a,true,h,by simp [decode,y]⟩

def separated (pool : List Model) : List Failure → Bool
  | [] => true
  | f :: fs =>
    fs.all (fun g => pool.any (between f.model g.model)) && separated pool fs

/-- 按排除证据逐行取走至少一个不同子句，不使用有限赋值总数。 -/
theorem separate_count {fs : List Failure} {pool : List Model} {ds : List (Clause Nat)}
    (sep : separated pool fs = true)
    (pos : ∀ d ∈ ds, ∀ w ∈ pool, sat (decode w) d)
    (neg : ∀ f ∈ fs, ∃ d ∈ ds, ¬sat (decode f.model) d) :
    fs.length ≤ ds.length := by
  induction fs generalizing ds with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    obtain ⟨d,hd,miss⟩ := neg f List.mem_cons_self
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hd
    rw [separated,Bool.and_eq_true,List.all_eq_true] at sep
    have sub : ∀ x ∈ l ++ r, x ∈ ds := by
      rw [e]
      simp only [List.mem_append,List.mem_cons]
      grind
    have fewer := ih (ds:=l ++ r) sep.2 (fun x hx => pos x (sub _ hx)) (by
      intro g hg
      obtain ⟨w,hw,b⟩ := List.any_eq_true.mp (sep.1 g hg)
      have good := (split_clause b (pos d hd w hw)).resolve_left miss
      obtain ⟨k,hk,bad⟩ := neg g (List.mem_cons_of_mem _ hg)
      refine ⟨k,?_,bad⟩
      rw [e,List.mem_append,List.mem_cons] at hk
      rcases hk with a | rfl | a
      · exact List.mem_append_left _ a
      · exact False.elim (bad good)
      · exact List.mem_append_right _ a)
    rw [e]
    simp only [List.length_cons,List.length_append] at fewer ⊢
    omega

/-- 旧语言直接加子句，不可增加按病例另行选择的隐变量。
    单句允许任意正反文字，甚至不要求文字有限。 -/
def describes (p : Input) (c : Certificate) (ds : List (Clause Nat)) :=
  ∀ v, realizes p v ↔ localModel p c v ∧ ∀ d ∈ ds, sat v d

def minimal (p : Input) (c : Certificate) (pool : List Model) :=
  pool.all (witness p (basis c)) && separated pool c.kept

theorem minimum_clauses {p : Input} {c : Certificate} {pool : List Model}
    (ok : check p c = true) (cert : minimal p c pool = true) :
    describes p c ((extra c).map clause) ∧
    ∀ ds, describes p c ds → (extra c).length ≤ ds.length := by
  constructor
  · intro v
    rw [certificate_iff ok,home_basis]
    simp only [localModel,List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,d⟩
      refine ⟨⟨a,d⟩,?_⟩
      rintro _ ⟨r,h,rfl⟩
      exact b r h
    · rintro ⟨⟨a,b⟩,d⟩
      exact ⟨⟨a,fun r h => d _ ⟨r,h,rfl⟩⟩,b⟩
  · intro ds desc
    rw [minimal,Bool.and_eq_true,List.all_eq_true] at cert
    rw [extra,List.length_map]
    refine separate_count cert.2 ?_ ?_
    · intro d hd w hw
      have y := (certificate_iff ok _).mpr (witness_sound (cert.1 w hw)).symm
      exact ((desc _).mp y).2 d hd
    · intro f hf
      obtain ⟨home,_,_,neg⟩ := drop_one ok hf
      exact Classical.byContradiction fun no =>
        neg ((desc _).mpr ⟨home,fun d hd =>
          Classical.byContradiction fun bad => no ⟨d,hd,bad⟩⟩)




/-! 不依赖某一特殊排序。任意无重复的消元表都能跑完。 -/

def timed (o : Order) (k : Nat) (xs : List Nat) :=
  ∀ i x, xs[i]? = some x → ∀ a, o.rank a = k+i ↔ a = x

theorem ranked {xs : List Nat} (nd : xs.Nodup) : timed (schedule xs) 0 xs := by
  have rankAt : ∀ i x, xs[i]? = some x → (schedule xs).rank x = i := by
    intro i x hx
    have uniq : xs.zipIdx.Pairwise (fun a b => (a.1 == b.1) = false) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      rw [List.getElem_zipIdx,List.getElem_zipIdx]
      simp only [beq_eq_false_iff_ne]
      exact List.pairwise_iff_getElem.mp nd i j (by simpa using hi) (by simpa using hj) lt
    exact Std.HashMap.getD_ofList_of_mem (beq_self_eq_true x) uniq
      (List.mem_zipIdx_iff_getElem?.mpr hx)
  intro i x hx a
  rw [Nat.zero_add]
  constructor
  · intro h
    by_cases present : a ∈ xs
    · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp present
      have e : i = j := h.symm.trans (rankAt j a hj)
      subst j
      exact Option.some.inj (hj.symm.trans hx)
    · have e : (schedule xs).rank a = xs.length := by
        apply Std.HashMap.getD_ofList_of_contains_eq_false
        rw [Bool.eq_false_iff,ne_eq,List.contains_iff_mem]
        intro mem
        obtain ⟨⟨z,j⟩,hz,rfl⟩ := List.mem_map.mp mem
        exact present (List.mem_iff_getElem?.mpr ⟨j,List.mem_zipIdx_iff_getElem?.mp hz⟩)
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hx
      omega
  · rintro rfl
    exact rankAt i _ hx

theorem earliest {o : Order} {r : Row} (h : slot o r < o.stop) :
    ∃ a b, clause r a b ∧ o.rank a = slot o r := by
  induction r with
  | nil => exact False.elim ((Nat.lt_irrefl _) h)
  | cons t r ih =>
    rw [slot] at h ⊢
    by_cases f : o.rank t.1 ≤ slot o r
    · exact ⟨t.1,t.2,List.mem_cons_self,(Nat.min_eq_left f).symm⟩
    · rw [Nat.min_eq_right (by omega : slot o r ≤ o.rank t.1)] at h ⊢
      obtain ⟨a,b,ha,e⟩ := ih h
      exact ⟨a,b,List.mem_cons_of_mem _ ha,e⟩

theorem ready_next {o : Order} {db : Table} {k x : Nat}
    (h : Valid o db) (lt : k < o.stop) (timing : ∀ a, o.rank a = k ↔ a = x) :
    ready o k x (db.getD k []) = true := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.or_eq_true,
    List.contains_iff_mem,decide_eq_true_eq]
  refine ⟨⟨(timing x).mpr rfl,?_⟩,?_⟩
  · intro r hr
    have e := (h _ _ hr).1
    obtain ⟨a,b,y,t⟩ := earliest (r:=r) (by rw [e]; exact lt)
    have eq := (timing a).mp (t.trans e)
    subst a
    cases b
    · exact .inr y
    · exact .inl y
  · intro r hr
    obtain ⟨_,s,hs,_,t,ht,_,eq⟩ := pair_iff.mp
      (show theory (pairs x (db.getD k [])) (clause r) from ⟨_,hr,rfl⟩)
    apply Nat.lt_of_not_ge
    intro small
    obtain ⟨a,b,y,rank⟩ := earliest (Nat.lt_of_le_of_lt small lt)
    rw [eq] at y
    have low : k ≤ o.rank a := by
      rcases y.2 with l | z
      · rw [← (h _ _ hs).1]
        exact slot_le_lit l
      · rw [← (h _ _ ht).1]
        exact slot_le_lit z
    exact y.1 ((timing a).mp (by omega))

theorem scan_total {o : Order} {db : Table} {k : Nat} (acc : List Step)
    {xs : List Nat} (h : Valid o db) (len : k + xs.length = o.stop) (rank : timed o k xs) :
    ∃ out, scan o db k acc xs = some out := by
  induction xs generalizing k db acc with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have e : ready o k x (db.getD k []) = true :=
      ready_next h (by omega) (rank 0 x rfl)
    rw [scan,if_pos e]
    refine ih _ (load_valid h (fun r hr => (List.mem_filter.mp hr).2)) (by omega) ?_
    intro i y hy a
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact rank (i+1) y hy a

theorem run_total (rs : Rows) (xs : List Nat) (source : rs.all clean = true)
    (nd : xs.Nodup) : ∃ out, run rs xs = some out := by
  have empty : Valid (schedule xs) ∅ := by simp [Valid]
  unfold run
  dsimp only
  rw [if_pos source]
  exact scan_total _ (load_valid empty (List.all_eq_true.mp source)) (Nat.zero_add _) (ranked nd)


theorem remaining {s : System Nat} {xs : List Nat} {d : Clause Nat} {a : Nat} {b : Bool}
    (active : project s xs d) (lit : d a b) :
    a ∉ xs ∧ ∃ c, s c ∧ c a b := by
  induction xs generalizing s with
  | nil => exact ⟨List.not_mem_nil,_,active,lit⟩
  | cons x xs ih =>
    obtain ⟨out,c,⟨_,⟨hc,u⟩|⟨r,t,hr,_,_,ht,_,_,rfl⟩⟩,y⟩ := ih active
    · have ne : a ≠ x := fun h => u b (h ▸ y)
      exact ⟨by simp [ne,out],c,hc,y⟩
    · refine ⟨by simp [y.1,out],?_⟩
      exact y.2.elim (fun h => ⟨r,hr,h⟩) (fun h => ⟨t,ht,h⟩)

/-- 若源行非恒真，键表覆盖且无重复，结构检查通过，则消元必得结果。
    本定理不要求缩减提示或最少行数证书一定存在。 -/
theorem computed_total (p : Input) (source : p.full.all clean = true)
    (nd : p.pivots.Nodup) (s : safe p = true)
    (cover : ∀ r ∈ p.full, ∀ t ∈ r, t.1 ∈ p.visible ∨ t.1 ∈ p.pivots) :
    ∃ out, computed p = some out := by
  obtain ⟨out,h⟩ := run_total p.full p.pivots source nd
  have vis : out.rows.all (fun r => r.all fun t => p.visible.contains t.1) = true := by
    simp only [List.all_eq_true,Std.HashSet.contains_iff_mem]
    rintro r hr ⟨a,b⟩ y
    have active : project (theory p.full) p.pivots (clause r) :=
      (run_sound h).1 ▸ (show theory out.rows (clause r) from ⟨r,hr,rfl⟩)
    obtain ⟨n,_,⟨q,hq,rfl⟩,hy⟩ := remaining active (a:=a) (b:=b) y
    exact (cover q hq (a,b) hy).resolve_right n
  exact ⟨out,by simp [computed,h,s,vis]⟩





/-! 按文字数计量。为排除的每份本书模型寻找若干可扩充的邻近模型。
    这些邻近模型相对原模型改动的键集互不相交，故针对该反例的任何
    有效单句都须给每份邻近模型一个不同的文字。 -/

def changes (u v : Model) : List Nat :=
  (u.toList ++ v.toList).filter (fun x => u.contains x != v.contains x)

def disjointChanges (u : Model) : List Model → Bool
  | [] => true
  | w :: ws =>
    (changes u w).all (fun x => ws.all (fun v => u.contains x == v.contains x)) &&
    disjointChanges u ws

theorem changes_iff (u v : Model) (a : Nat) :
    a ∈ changes u v ↔ ¬(decode u a ↔ decode v a) := by
  simp only [changes,List.mem_filter,List.mem_append,Std.HashSet.mem_toList,
    decode,bne_iff_ne,← Bool.eq_iff_iff,← Std.HashSet.contains_iff_mem]
  cases u.contains a <;> cases v.contains a <;> decide

/-- 每个左项都需分配一个独立的右项。两个层级用同一计数证明。 -/
theorem cost_bound {X Y : Type} {xs : List X} {ys : List Y}
    (R : X → Y → Prop) (a : X → Nat) (b : Y → Nat)
    (separate : xs.Pairwise fun x z => ∀ y ∈ ys, R x y → ¬R z y)
    (cover : ∀ x ∈ xs, ∃ y ∈ ys, R x y)
    (cost : ∀ x ∈ xs, ∀ y ∈ ys, R x y → a x ≤ b y) :
    (xs.map a).sum ≤ (ys.map b).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨y,hy,w⟩ := cover x List.mem_cons_self
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hy
    obtain ⟨split,tail⟩ := List.pairwise_cons.mp separate
    have sub : ∀ t ∈ l ++ r, t ∈ ys := by
      rw [e]
      simp only [List.mem_append,List.mem_cons]
      grind
    have k := ih (ys:=l ++ r)
      (tail.imp (fun h t ht => h t (sub _ ht))) (by
        intro z hz
        obtain ⟨t,ht,v⟩ := cover z (List.mem_cons_of_mem _ hz)
        refine ⟨t,?_,v⟩
        rw [e,List.mem_append,List.mem_cons] at ht
        rcases ht with p | rfl | q
        · exact List.mem_append_left _ p
        · exact False.elim (split z hz t hy w v)
        · exact List.mem_append_right _ q)
      (fun z hz t ht => cost z (List.mem_cons_of_mem _ hz) t (sub t ht))
    have low := cost x List.mem_cons_self y hy w
    rw [e]
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append_nat] at k ⊢
    omega

theorem count_ones {X : Type} (xs : List X) : (xs.map fun _ => 1).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,Nat.add_comm]

theorem individual_width {u : Model} {ws : List Model} {r : Row}
    (diff : disjointChanges u ws = true)
    (hit : ∀ w ∈ ws, sat (decode w) (clause r)) (miss : ¬sat (decode u) (clause r)) :
    ws.length ≤ r.length := by
  have sep : ws.Pairwise fun w v => ∀ t ∈ r, holds w t = true → ¬holds v t = true := by
    induction ws with
    | nil => exact .nil
    | cons w ws ih =>
      rw [disjointChanges,Bool.and_eq_true,List.all_eq_true] at diff
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih diff.2 (fun v h => hit v (List.mem_cons_of_mem _ h))⟩
      rintro v hv ⟨a,b⟩ ht x y
      have d : a ∈ changes u w := (changes_iff u w a).mpr
        (fun e => miss ⟨a,b,ht,e.trans ((holds_iff w a b).mp x)⟩)
      have eq := beq_iff_eq.mp (List.all_eq_true.mp (diff.1 _ d) v hv)
      apply miss
      refine ⟨a,b,ht,(holds_iff _ _ _).mp ?_⟩
      simpa only [holds,eq] using y
  have bound := cost_bound (xs:=ws) (ys:=r) (fun w t => holds w t = true)
    (fun _ => 1) (fun _ => 1) sep (by
      intro w hw
      obtain ⟨a,b,t,y⟩ := hit w hw
      exact ⟨(a,b),t,(holds_iff _ _ _).mpr y⟩) (fun _ _ _ _ _ => Nat.le_refl _)
  simpa only [count_ones] using bound

def widths (p : Input) (c : Certificate) :=
  let rows := basis c
  c.kept.all fun f => f.neighbors.length == f.row.length &&
    disjointChanges f.model f.neighbors && f.neighbors.all (witness p rows)

def costOf (price : Nat → Nat) (rows : Rows) :=
  (rows.map fun r => price r.length).sum


/-- 同一套附加行同时达到任意非减行长计价的下界。
    取常数一、行长度、达到指定宽度的指示函数，分别得三种计数。 -/
theorem minimum_cost {p : Input} {c : Certificate} {pool : List Model}
    (ok : check p c = true) (cert : minimal p c pool = true)
    (wide : widths p c = true) (price : Nat → Nat)
    (mono : ∀ i j, i ≤ j → price i ≤ price j)
    (ds : Rows) (desc : describes p c (ds.map clause)) :
    costOf price (extra c) ≤ costOf price ds := by
  simp only [minimal,Bool.and_eq_true,List.all_eq_true] at cert
  simp only [widths,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at wide
  have good : ∀ w, witness p (basis c) w = true → ∀ r ∈ ds, sat (decode w) (clause r) :=
    fun w h r hr => ((desc _).mp ((certificate_iff ok _).mpr
      (witness_sound h).symm)).2 _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  let R := fun f : Failure => fun r : Row => ¬sat (decode f.model) (clause r)
  have split : ∀ fs, separated pool fs = true →
      fs.Pairwise (fun f g => ∀ r ∈ ds, R f r → ¬R g r) := by
    intro fs
    induction fs with
    | nil => exact fun _ => .nil
    | cons f fs ih =>
      intro h
      rw [separated,Bool.and_eq_true,List.all_eq_true] at h
      refine List.pairwise_cons.mpr ⟨?_,ih h.2⟩
      intro g hg r hr bad bad'
      obtain ⟨w,hw,middle⟩ := List.any_eq_true.mp (h.1 g hg)
      exact (split_clause middle (good _ (cert.1 w hw) r hr)).elim bad bad'
  have cover : ∀ f ∈ c.kept, ∃ r ∈ ds, R f r := by
    intro f hf
    obtain ⟨home,_,_,neg⟩ := drop_one ok hf
    apply Classical.byContradiction
    intro fail
    apply neg
    apply (desc _).mpr
    refine ⟨home,?_⟩
    intro d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    exact Classical.byContradiction fun no => fail ⟨r,hr,no⟩
  have lower := cost_bound R (fun f => price f.row.length) (fun r => price r.length)
    (split _ cert.2) cover (by
      intro f hf r hr miss
      obtain ⟨⟨size,diff⟩,tested⟩ := wide f hf
      apply mono
      rw [← size]
      exact individual_width diff (fun w hw => good _ (tested _ hw) r hr) miss)
  simpa only [costOf,extra,List.map_map,Function.comp_def] using lower

theorem minimum_literals {p : Input} {c : Certificate} {pool : List Model}
    (ok : check p c = true) (cert : minimal p c pool = true)
    (wide : widths p c = true) (ds : Rows) (desc : describes p c (ds.map clause)) :
    costOf id (extra c) ≤ costOf id ds :=
  minimum_cost ok cert wide id (fun _ _ h => h) ds desc


/-- 已达到最小代价的一组附加子句中，若干条另有证据可以归入本书。
    整体许可集合和可见词表均不变时，余下子句在新背景下也恰好最小。
    归属本身必须另证，不能从减少了多少条反推。 -/
theorem reassigned {p : Input} {c : Certificate} {pool : List Model}
    (ok : check p c = true) (cert : minimal p c pool = true)
    (wide : widths p c = true) (price : Nat → Nat)
    (mono : ∀ i j, i ≤ j → price i ≤ price j)
    (inside outside : Rows) (part : (inside ++ outside).Perm (extra c)) :
    let fitsNew := fun ds : Rows =>
      ∀ v, realizes p v ↔ (localModel p c v ∧ ∀ d ∈ inside.map clause, sat v d)
        ∧ ∀ d ∈ ds.map clause, sat v d
    fitsNew outside ∧ ∀ ds, fitsNew ds → costOf price outside ≤ costOf price ds := by
  dsimp only
  have cost (l r : Rows) : costOf price (l ++ r) = costOf price l + costOf price r := by
    induction l with
    | nil => simp [costOf]
    | cons a l ih =>
      unfold costOf at *
      simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]
  have same (l r : Rows) (h : l.Perm r) : costOf price l = costOf price r := by
    induction h with
    | nil => rfl
    | cons _ _ h => simp only [costOf,List.map_cons,List.sum_cons] at *; omega
    | swap => simp only [costOf,List.map_cons,List.sum_cons]; omega
    | trans _ _ a b => exact a.trans b
  constructor
  · intro v
    have h := (minimum_clauses ok cert).1 v
    rw [h,and_assoc]
    apply and_congr_right
    intro _
    rw [←List.forall_mem_append,←List.map_append]
    exact forall_congr' fun _ => imp_congr_left (part.map clause).mem_iff.symm
  · intro ds desc
    have d : describes p c ((inside ++ ds).map clause) := by
      intro v
      rw [desc v,List.map_append,List.forall_mem_append,and_assoc]
    have lower := minimum_cost ok cert wide price mono _ d
    rw [←same _ _ part,cost,cost] at lower
    exact Nat.le_of_add_le_add_left lower


end MedicalHarness.Unified.Elimination
