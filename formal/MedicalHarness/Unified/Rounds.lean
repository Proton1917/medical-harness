import MedicalHarness.Global.Joint

/-! 七分书的有向推理。一次局部运算已经允许任意有限步。
先后次序只计各书之间转交判断的次数。以下沿用 Joint.Derived 的有限证明树。 -/
namespace MedicalHarness.Unified.Rounds

open Global.Joint

variable {A I : Type}

abbrev Facts (A : Type) := A → Prop
abbrev Rules (A : Type) := Law A → Prop

def Sub (s t : Facts A) := ∀ x, s x → t x

def union (s t : Facts A) : Facts A := fun x => s x ∨ t x

variable {r p v : Rules A} {s t u : Facts A} {a : A}

/-- 可用已经推出的事实代替输入。允许空后件，空后件从来不是事实。 -/
theorem compose (part : Sub p r) (seed : Sub t (Derived r s)) :
    Sub (Derived p t) (Derived r s) := by
  intro x h
  induction h with
  | input y hy => exact seed y hy
  | step q y hq e _ ih => exact .step q y (part q hq) e ih

/-- 后组结论不参与前组前件，故可以先算完前组，且无须倒传。
    后组内部可以有任意长的推导或环。 -/
theorem staged (separate : ∀ q, p q → ∀ x ∈ q.needs, ∀ w, v w → w.gives ≠ some x) :
    Derived (union p v) s a ↔ Derived v (Derived p s) a := by
  constructor
  · intro h
    have lift : ∀ y, Derived (union p v) s y →
        Derived v (Derived p s) y ∧ ((∀ w, v w → w.gives ≠ some y) → Derived p s y) := by
      intro y hy
      induction hy with
      | input x hx => exact ⟨.input _ (.input _ hx), fun _ => .input _ hx⟩
      | step q x hq e _ ih =>
        rcases hq with k | k
        · have d : Derived p s x :=
            .step q x k e fun y hy => (ih y hy).2 (separate q k y hy)
          exact ⟨.input _ d, fun _ => d⟩
        · exact ⟨.step q x k e (fun y hy => (ih y hy).1), fun f => False.elim (f q k e)⟩
    exact (lift a h).1
  · exact compose (fun _ h => Or.inr h) (compose (fun _ h => Or.inl h) Derived.input) a

/-- 对本书实用的列，先投影输入与最后投影等价。谓词中的原子保留其符号。 -/
theorem visible_iff (body : ∀ q, r q → ∀ x ∈ q.needs, u x) (readable : u a) :
    Derived r s a ↔ Derived r (fun x => s x ∧ u x) a := by
  constructor
  · intro h
    induction h with
    | input x hx => exact .input _ ⟨hx,readable⟩
    | step q x hq eq _ ih => exact .step q x hq eq fun y hy => ih y hy (body q hq y hy)
  · exact forward_mono fun _ h => h.1

/-- 想从一个环中得到事实，必须先有给证或有一次从环外进入的规则。 -/
theorem entry (ring : Facts A) (inside : ring a) (h : Derived r s a) :
    (∃ x, ring x ∧ s x) ∨
      ∃ q x, r q ∧ q.gives = some x ∧ ring x ∧ contains (Derived r s) q.needs ∧
        ∀ y ∈ q.needs, ¬ring y := by
  induction h with
  | input x hx => exact .inl ⟨x,inside,hx⟩
  | step q x hq eq haveAll ih =>
    by_cases k : ∃ y ∈ q.needs, ring y
    · obtain ⟨y,hy,m⟩ := k
      exact ih y hy m
    · exact .inr ⟨q,x,hq,eq,inside,haveAll,fun y hy m => k ⟨y,hy,m⟩⟩

/-- 两个原词的往返对应不能凭空作证。只检验正向对应时无此逆向授权。 -/
theorem no_bootstrap (empty : ∀ x, u x → ¬s x)
    (back : ∀ q x, r q → q.gives = some x → u x → ∃ y ∈ q.needs, u y)
    (inRing : u a) : ¬Derived r s a := by
  intro h
  rcases entry u inRing h with ⟨x,hx,k⟩ | ⟨q,x,hq,e,hx,_,n⟩
  · exact empty x hx k
  · obtain ⟨y,m,k⟩ := back q x hq e hx
    exact n y m k

/-- 每项保留自己的初值。只有当各项从外部进入的必要、充分条件同一时，
    才能用一个共同判断传递这组增量。 -/
theorem one_bit (group : Facts A) (gate : Prop) (ring : A → Facts A)
    (here : ∀ x, group x → ring x x)
    (base : ∀ x, group x → ∀ y, ring x y → s y → s x)
    (need : ∀ x, group x → ∀ q y, r q → q.gives = some y → ring x y →
      contains (Derived r s) q.needs → (∀ w ∈ q.needs, ¬ring x w) → gate)
    (give : gate → ∀ x, group x → Derived r s x) :
    ∀ x, group x → (Derived r s x ↔ s x ∨ gate) := by
  intro x hx
  constructor
  · intro h
    rcases entry (ring x) (here x hx) h with ⟨y,k,m⟩ | ⟨q,y,hq,e,k,m,n⟩
    · exact .inl (base x hx y k m)
    · exact .inr (need x hx q y hq e k m n)
  · exact fun h => h.elim (.input x) (fun k => give k x hx)

variable {books : I → Rules A}

/-- 一次独立运算的输出。没人使用的输入仍保留在总表中。 -/
def pool (books : I → Rules A) (s : Facts A) : Facts A :=
  fun x => s x ∨ ∃ i, Derived (books i) s x

def pass (books : I → Rules A) (s mail : Facts A) : Facts A :=
  fun x => s x ∨ (mail x ∧ pool books s x)

/-- 指定一批目标。逐条选择能在本地复现末律的书，逆查所有前件。
    遇到已交付的事实可以停，其余前驱必须在同一本书内闭合。
    这是可局部核对的充分证书，不要求依赖图无环。 -/
def Cover (r : Rules A) (books : I → Rules A) (given : I → Facts A)
    (goals : Facts A) : Prop :=
  ∀ q x, r q → q.gives = some x → goals x →
    ∃ i, ∃ k : Facts A, books i q ∧ (∀ y ∈ q.needs, k y) ∧
      ∀ y, k y → given i y ∨ ∀ w, r w → w.gives = some y →
        books i w ∧ ∀ a ∈ w.needs, k a

theorem cover_sound {given : I → Facts A}
    (c : Cover r books given u) (sub : Sub s t)
    (handed : ∀ i y, given i y → Derived r s y → Derived (books i) t y) :
    ∀ x, u x → Derived r s x → pool books t x := by
  intro x target h
  cases h with
  | input _ hx => exact .inl (sub _ hx)
  | step q x hq eq ready =>
    obtain ⟨i,k,on,inside,closed⟩ := c q x hq eq target
    have lift : ∀ y, Derived r s y → k y → Derived (books i) t y := by
      intro y hy
      induction hy with
      | input a ha => exact fun _ => .input _ (sub a ha)
      | step w a hw he ha ih =>
        intro ka
        rcases closed a ka with sent | localStep
        · exact handed i a sent (.step w a hw he ha)
        · obtain ⟨use,smaller⟩ := localStep w hw he
          exact .step w a use he (fun b hb => ih b hb (smaller b hb))
    exact .inr ⟨i,.step q x on eq fun y hy => lift y (ready y hy) (inside y hy)⟩

theorem pool_sound (part : ∀ i, Sub (books i) r) (seed : Sub t (Derived r s)) :
    Sub (pool books t) (Derived r s) := by
  rintro x (h | ⟨i,h⟩)
  · exact seed x h
  · exact compose (part i) seed x h

theorem pool_mono (h : Sub s t) : Sub (pool books s) (pool books t) := by
  rintro x (k | ⟨i,k⟩)
  · exact .inl (h x k)
  · exact .inr ⟨i,forward_mono h k⟩

/-- 全部回传不慢于只转交选定事实。每次增加的仍有来自给证的有限证明。 -/
theorem unrestricted {first second : Facts A}
    (part : ∀ i, Sub (books i) r)
    (exactPass : pool books (pass books (pass books s first) second) = Derived r s) :
    pool books (pool books (pool books s)) = Derived r s := by
  have sub : Sub (pass books s first) (pool books s) := by
    rintro x (h | ⟨_,h⟩)
    · exact .inl h
    · exact h
  apply funext
  intro x
  apply propext
  refine ⟨pool_sound part (pool_sound part (pool_sound part Derived.input)) x, ?_⟩
  intro h
  rw [← exactPass] at h
  refine pool_mono ?_ x h
  rintro y (k | ⟨_,k⟩)
  · exact .inl (sub y k)
  · exact pool_mono sub y k

/-- 总表已闭合后再投递一次，全体可见结论到齐，任何分书不能再推得新项。 -/
theorem delivery (part : Sub p r) (body : ∀ q, p q → ∀ x ∈ q.needs, u x)
    (visible : u a) :
    Derived p (fun x => Derived r s x ∧ u x) a ↔ Derived r s a :=
  (visible_iff body visible).symm.trans
    ⟨compose part (fun _ h => h) a, .input a⟩

/-- 两次交换的判据。redundant 只允许在接收书内已有独立证明的判断。
    这部分不用寄送，且不会将一份证据算成两份独立来源。 -/
theorem two_exchanges {first second : Facts A} {redundant : I → Facts A}
    (part : ∀ i, Sub (books i) r)
    (localProof : ∀ i x, redundant i x → Derived r s x → Derived (books i) s x)
    (one : Cover r books (fun _ _ => False) first)
    (two : Cover r books (fun _ => first) second)
    (all : Cover r books (fun i x => first x ∨ second x ∨ redundant i x) (fun _ => True)) :
    pool books (pass books (pass books s first) second) = Derived r s := by
  let t := pass books s first
  let w := pass books t second
  have st : Sub s t := fun _ h => .inl h
  have tw : Sub t w := fun _ h => .inl h
  have send : ∀ x, first x → Derived r s x → t x :=
    fun x hx d => .inr ⟨hx,cover_sound one (fun _ h => h)
      (fun _ _ n => False.elim n) x hx d⟩
  have reply : ∀ x, second x → Derived r s x → w x :=
    fun x hx d => .inr ⟨hx,cover_sound two st
      (fun _ y k h => .input _ (send y k h)) x hx d⟩
  have sound : Sub t (Derived r s) := by
    rintro x (h | ⟨_,h⟩)
    · exact .input _ h
    · exact pool_sound part Derived.input _ h
  apply funext
  intro x
  apply propext
  constructor
  · apply pool_sound part
    rintro y (h | ⟨_,h⟩)
    · exact sound y h
    · exact pool_sound part sound y h
  · intro hx
    refine cover_sound all (fun y k => tw y (st y k)) ?_ x trivial hx
    rintro i y (p | q | k) h
    · exact .input _ (tw y (send y p h))
    · exact .input _ (reply y q h)
    · exact forward_mono (fun a ha => tw a (st a ha)) (localProof i y k h)

/-- 让同一核对者在首次汇合时计算合取。只要合取中的每一项此时已齐，
    就可以同时投递第二批的增量，接收者不需要看到合取的私有前件。 -/
theorem fuse {first second : Facts A} {gate : List A}
    (early : ∀ x ∈ gate, Derived r s x ↔ pool books s x)
    (joint : ∀ x, second x → (Derived r s x ↔ s x ∨ contains (Derived r s) gate))
    (secondExact : ∀ x, second x → (pool books (pass books s first) x ↔ Derived r s x)) :
    pass books (pass books s first) second =
      union (pass books s first) (fun x => second x ∧ contains (pool books s) gate) := by
  have eq : contains (Derived r s) gate ↔ contains (pool books s) gate :=
    ⟨fun h x k => (early x k).mp (h x k), fun h x k => (early x k).mpr (h x k)⟩
  apply funext
  intro x
  apply propext
  constructor
  · rintro (h | ⟨k,y⟩)
    · exact .inl h
    · rcases (joint x k).mp ((secondExact x k).mp y) with h | h
      · exact .inl (.inl h)
      · exact .inr ⟨k,eq.mp h⟩
  · rintro (h | ⟨k,y⟩)
    · exact .inl h
    · exact .inr ⟨k,(secondExact x k).mpr ((joint x k).mpr (.inr (eq.mpr y)))⟩

/-- 不限制交接次数。要证明某个原有判断不能停寄，给出一组局部上界。
    每书能独自推出的内容及允许交接的内容均留在上界里，仍没有目标。 -/
def broadcast (books : I → Rules A) (mail s : Facts A) : Nat → Facts A
  | 0 => s
  | n+1 => pass books (broadcast books mail s n) mail

theorem ceiling {mail : Facts A} (base : Sub s u) (closed : Sub (pass books u mail) u)
    (n : Nat) : Sub (broadcast books mail s n) u := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rintro x (h | ⟨k,h⟩)
    · exact ih x h
    · refine closed x (.inr ⟨k,?_⟩)
      rcases h with hx | ⟨i,hx⟩
      · exact .inl (ih x hx)
      · exact .inr ⟨i,forward_mono ih hx⟩

theorem omission {mail : Facts A} (base : Sub s u) (closed : Sub (pass books u mail) u)
    (miss : ¬pool books u a) (n : Nat) : ¬pool books (broadcast books mail s n) a := by
  rintro (h | ⟨i,h⟩)
  · exact miss (.inl (ceiling base closed n _ h))
  · exact miss (.inr ⟨i,forward_mono (ceiling base closed n) h⟩)

/-- 即使读者可任意计算，若收信后的全部可读记录仍相同，就不能答出不同结果。 -/
theorem indistinguishable {X Y Z : Type} (view : X → Y) (answer : X → Z)
    (x y : X) (same : view x = view y) (diff : answer x ≠ answer y) :
    ¬∃ decode : Y → Z, ∀ s, decode (view s) = answer s := by
  rintro ⟨f,h⟩
  exact diff ((h x).symm.trans ((congrArg f same).trans (h y)))

namespace Return

/- 《素问·评热病论》《伤寒论》208 与《素问·平人气象论》的五条原律。
   此处只证明这段。整表有无旁路由全表重算另查。 -/

def initial (x : Int) := x ∈ [2503,5910,5914,38031,31900,-33774,3514,3516]
def first (x : Int) := initial x ∨ x = 5916 ∨ x = 721
def nextView (x : Int) := first x ∨ x = 38156 ∨ x = 3515
def sw (q : Law Int) :=
  q = ⟨[5910,5914], some 5916⟩ ∨ q = ⟨[5916], some 721⟩ ∨
  q = ⟨[3514,3515,3516], some 3513⟩
def sh (q : Law Int) :=
  q = ⟨[721,31900,-33774,38031], some 38156⟩ ∨ q = ⟨[38156], some 3515⟩
def read : Bool → Rules Int
  | false => sw
  | true => sh

theorem coherent : fits (union sw sh) initial (fun x => nextView x ∨ x = 3513) := by
  refine ⟨fun _ h => .inl (.inl (.inl h)), ?_⟩
  rintro q ((rfl | rfl | rfl) | rfl | rfl) _
  · exact ⟨_,rfl,.inl (.inl (.inr (.inl rfl)))⟩
  · exact ⟨_,rfl,.inl (.inl (.inr (.inr rfl)))⟩
  · exact ⟨_,rfl,.inr rfl⟩
  · exact ⟨_,rfl,.inl (.inr (.inl rfl))⟩
  · exact ⟨_,rfl,.inl (.inr (.inr rfl))⟩

private theorem swClosed : fits sw first first := by
  refine ⟨fun _ h => h, ?_⟩
  rintro q (rfl | rfl | rfl) h
  · exact ⟨_,rfl,.inr (.inl rfl)⟩
  · exact ⟨_,rfl,.inr (.inr rfl)⟩
  · have no := h 3515 (by decide)
    simp [first,initial] at no

private theorem ready : Sub (pool read initial) first := by
  have shClosed : fits sh initial initial := by
    refine ⟨fun _ h => h, ?_⟩
    rintro q (rfl | rfl) h
    · have no := h 721 (by decide)
      simp [initial] at no
    · have no := h 38156 (by decide)
      simp [initial] at no
  rintro x (h | ⟨i,h⟩)
  · exact .inl h
  cases i
  · exact least swClosed (forward_mono (fun _ k => Or.inl k) h)
  · exact .inl (least shClosed h)

theorem return_needed : ¬pool read (pool read initial) 3513 ∧
    pool read (pool read (pool read initial)) 3513 := by
  constructor
  · have shBound : fits sh first nextView := by
      refine ⟨fun _ h => .inl h, ?_⟩
      rintro q (rfl | rfl) _
      · exact ⟨_,rfl,.inr (.inl rfl)⟩
      · exact ⟨_,rfl,.inr (.inr rfl)⟩
    have no : ¬ nextView 3513 := by simp [nextView,first,initial]
    intro h
    apply no
    rcases pool_mono ready 3513 h with k | ⟨i,k⟩
    · exact .inl k
    cases i
    · exact .inl (least swClosed k)
    · exact least shBound k
  · have recd : Derived sw initial 5916 := by
      apply Derived.step ⟨[5910,5914],some 5916⟩ _ (.inl rfl) rfl
      intro x hx
      apply Derived.input
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> simp [initial]
    have sweat : pool read initial 721 := by
      refine .inr ⟨false,Derived.step ⟨[5916],some 721⟩ _ (.inr (.inl rfl)) rfl ?_⟩
      simpa [read] using recd
    have finding : Derived sh (pool read initial) 38156 := by
      apply Derived.step ⟨[721,31900,-33774,38031],some 38156⟩ _ (.inl rfl) rfl
      intro x hx
      apply Derived.input
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact sweat
      all_goals exact .inl (by simp [initial])
    have breath : pool read (pool read initial) 3515 := by
      refine .inr ⟨true,Derived.step ⟨[38156],some 3515⟩ _ (.inr rfl) rfl ?_⟩
      simpa [read] using finding
    refine .inr ⟨false,Derived.step ⟨[3514,3515,3516],some 3513⟩ _ (.inr (.inr rfl)) rfl ?_⟩
    intro x hx
    apply Derived.input
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .inl (.inl (by simp [initial]))
    · exact breath
    · exact .inl (.inl (by simp [initial]))

end Return

/-- 也可把联合所用的对应放在单独一处。0 为原给证，1 为独立算完，
    第 n 次交换后各书算完并集在 n+1 层。 -/
def level (books : I → Rules A) (s : Facts A) : Nat → Facts A
  | 0 => s
  | n+1 => pool books (level books s n)

theorem level_mono {m n : Nat} (le : m ≤ n) :
    Sub (level books s m) (level books s n) := by
  induction le with
  | refl => exact fun _ h => h
  | step _ ih => exact fun x h => Or.inl (ih x h)

/-- 逐条指定一个合法执行处。沿生产者至使用者的每一条依赖，换执行处
    至少升一级，其余不降。任意有限证明树的每一条支路都受同一界约束。 -/
theorem rank_bound (owner : Law A → I) (rank : Law A → Nat) (n : Nat)
    (part : ∀ i, Sub (books i) r) (use : ∀ q, r q → books (owner q) q)
    (cap : ∀ q, r q → rank q ≤ n)
    (edge : ∀ q, r q → ∀ x ∈ q.needs, ∀ w, r w → w.gives = some x →
      rank w < rank q ∨ (rank w ≤ rank q ∧ owner w = owner q)) :
    level books s (n + 1) = Derived r s := by
  have sound : ∀ m, Sub (level books s m) (Derived r s) := by
    intro m
    induction m with
    | zero => exact Derived.input
    | succ _ ih => exact pool_sound part ih
  have witness : ∀ x, Derived r s x → s x ∨ ∃ q, r q ∧ q.gives = some x ∧
      Derived (books (owner q)) (level books s (rank q)) x := by
    intro x d
    induction d with
    | input _ h => exact .inl h
    | step q y hq e _ ih =>
      refine .inr ⟨q,hq,e,.step q y (use q hq) e ?_⟩
      intro z hz
      rcases ih z hz with h | ⟨w,hw,eq,h⟩
      · exact .input _ (level_mono (Nat.zero_le _) z h)
      rcases edge q hq z hz w hw eq with lt | ⟨le, same⟩
      · exact .input _ (level_mono (Nat.succ_le_of_lt lt) z (.inr ⟨owner w,h⟩))
      · rw [same] at h
        exact forward_mono (level_mono le) h
  apply funext
  intro x
  apply propext
  refine ⟨sound _ x, fun h => ?_⟩
  rcases witness x h with h | ⟨q,hq,_,d⟩
  · exact level_mono (Nat.zero_le _) x h
  · exact .inr ⟨owner q,forward_mono (level_mono (cap _ hq)) d⟩

end MedicalHarness.Unified.Rounds
