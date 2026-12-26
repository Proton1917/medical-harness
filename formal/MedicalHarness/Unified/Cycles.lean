import MedicalHarness.Studies.SW35
import MedicalHarness.Unified.Mechanism

/-! 五位方向、时相和最小观测。ATG 附录 A 的独立共享指标用于固定传向的
仿射模型。两种传向的并集另证，不对一般医学判断假设群运算。 -/
namespace MedicalHarness.Unified.Cycles
open MedicalHarness.Unified.Mechanism

abbrev Cell := Site × Site

/-- 第一维为有序更新的相位，第二维为生序中的位置。 -/
def source (d : Site) (c : Cell) : Site := c.2 - d*c.1
def odd (t : Site) := t.val % 2 == 1
def word (d : Site) (x : Signal) (c : Cell) := x (source d c) ^^ odd c.1

theorem five (x : Site) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  have h : ∀ i : Site, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  exact h x

theorem link (d : Site) (x : Signal) (t i : Site) :
    word d x (t,i) = flow d x t.val i := by
  have a : ∀ k j, source k (0,j) = j := by decide
  have b : ∀ k j, source k (1,j) = threat k j := by decide
  have c : ∀ k j, source k (2,j) = threat k (threat k j) := by decide
  have f : ∀ k j, source k (3,j) = threat k (threat k (threat k j)) := by decide
  have g : ∀ k j, source k (4,j) = threat k (threat k (threat k (threat k j))) := by decide
  rcases five t with rfl|rfl|rfl|rfl|rfl
  · rw [word,a]; exact Bool.xor_false _
  · rw [word,b]
    rw [show ((1:Site).val) = 1 by decide]
    simp [odd,flow]
  · rw [word,c]
    rw [show ((2:Site).val) = 2 by decide]
    simp [odd,flow]
  · rw [word,f]
    rw [show ((3:Site).val) = 3 by decide]
    simp [odd,flow,show ((3:Site).val) = 3 by decide]
  · rw [word,g]
    rw [show ((4:Site).val) = 4 by decide]
    simp [odd,flow,show ((4:Site).val) = 4 by decide]

def Agree (w : List Cell) (d e : Site) (x y : Signal) :=
  ∀ c ∈ w, word d x c = word e y c

theorem agree_iff (w : List Cell) (d e : Site) (x y : Signal) :
    Agree w d e x y ↔ ∀ c ∈ w, x (source d c) = y (source e c) := by
  have b : ∀ i j t : Bool, (i ^^ t) = (j ^^ t) ↔ i = j := by decide
  simp only [Agree,word,b]

/-- 去掉固定的奇偶位后，逐点异或保持封闭。 -/
def linear (d : Site) (x : Signal) (c : Cell) := x (source d c)

theorem affine (d : Site) (x y : Signal) (c : Cell) :
    linear d (fun i => x i ^^ y i) c = (linear d x c ^^ linear d y c) ∧
    word d x c = (linear d x c ^^ odd c.1) := ⟨rfl,rfl⟩

theorem finite_horizon (d : Site) (x : Signal) (i : Site) (n : Nat) :
    ∃ t : Site, flow d x n i = word d x (t,i) ∨ flow d x n i = !word d x (t,i) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 5
    · exact ⟨⟨n,h⟩,.inl (link d x ⟨n,h⟩ i).symm⟩
    · obtain ⟨t,ht⟩ := ih (n-5) (by omega)
      rw [show n = (n-5)+5 by omega,after_five]
      refine ⟨t,?_⟩
      rcases ht with h | h
      · exact .inr (congrArg Bool.not h)
      · exact .inl (by rw [h,Bool.not_not])

def Covers (d : Site) (w : List Cell) := ∀ i, i ∈ w.map (source d)

theorem reconstruction (d : Site) (w : List Cell) :
    (∀ x y, Agree w d d x y → x = y) ↔ Covers d w := by
  constructor
  · intro h i
    apply Classical.byContradiction
    intro miss
    have eq := h (fun j => decide (j = i)) (fun _ => false)
      ((agree_iff _ _ _ _ _).mpr fun c hc => decide_eq_false fun k =>
        miss (List.mem_map.mpr ⟨c,hc,k⟩))
    exact (by simp : decide (i = i) ≠ false) (congrFun eq i)
  · intro h x y eq
    funext i
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (h i)
    exact (agree_iff _ _ _ _ _).mp eq c hc

theorem subset_bound {V : Type} [DecidableEq V] (a b : List V)
    (ha : a.Nodup) (sub : ∀ i ∈ a, i ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp ha
    have k := sub i (by simp)
    have le := ih (b.erase i) h (fun j hj =>
      (List.mem_erase_of_ne (show j ≠ i from fun e => hi (e ▸ hj))).mpr (sub j (.tail _ hj)))
    rw [List.length_erase_of_mem k] at le
    have nonempty : 0 < b.length := List.length_pos_of_mem k
    simp only [List.length_cons]
    omega

def start : List Cell := ring.map (0,·)

theorem five_optimal (d : Site) :
    (start.length = 5 ∧ Covers d start) ∧
    ∀ w, Covers d w → 5 ≤ w.length := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro i
    exact List.mem_map.mpr ⟨(0,i),List.mem_map.mpr ⟨i,basis.1 i,rfl⟩,
      (by decide : ∀ a j, source a (0,j) = j) d i⟩
  · intro w h
    have b := subset_bound ring (w.map (source d)) (by decide) (fun i _ => h i)
    rw [List.length_map] at b
    exact b

section Edges
variable {V : Type} [DecidableEq V]

def forces (edges : List (V × V)) (nodes : List V) :=
  ∀ f : V → Bool, (∀ a ∈ edges, f a.1 = f a.2) →
    ∀ i ∈ nodes, ∀ j ∈ nodes, f i = f j

/-- 沿一条边收缩。任意二色赋值在给定顶点全相同时，边数至少是顶点数减一。 -/
theorem edges_required (edges : List (V × V)) (nodes : List V) (nd : nodes.Nodup)
    (h : forces edges nodes) : nodes.length ≤ edges.length + 1 := by
  generalize hn : edges.length = n
  induction n generalizing edges nodes with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero hn
    subst edges
    match nodes with
    | [] | [_] => simp
    | i :: j :: l =>
      have ne : i ≠ j := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
      have bad := h (fun x => decide (i = x)) (by simp) i (by simp) j (by simp)
      simp [ne] at bad
  | succ n ih =>
    obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil (show edges ≠ [] by intro h; simp [h] at hn)
    simp only [List.length_cons,Nat.succ.injEq] at hn
    let g := fun x => if x = a.1 then a.2 else x
    let edge := fun b : V × V => (g b.1,g b.2)
    have fixed (i : V) (hi : i ∈ nodes.erase a.1) : g i = i := by
      have ne : i ≠ a.1 := fun k => nd.not_mem_erase (k ▸ hi)
      simp [g,ne]
    have reduce : forces (l.map edge) (nodes.erase a.1) := by
      intro f hf i hi j hj
      have eq := h (f ∘ g) (by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · simp [g]
        · exact hf _ (List.mem_map.mpr ⟨b,hb,rfl⟩)) i (List.mem_of_mem_erase hi)
          j (List.mem_of_mem_erase hj)
      simpa only [Function.comp_apply,fixed i hi,fixed j hj] using eq
    -- 对剩余边的列表作归纳，只依赖其长度。
    have k := ih _ (nodes.erase a.1) (nd.erase _) reduce (by simp [hn])
    by_cases hi : a.1 ∈ nodes
    · rw [List.length_erase_of_mem hi] at k
      omega
    · rw [List.erase_of_not_mem hi] at k
      omega
end Edges

/-- 两条不同路线只有在初态同为同一个常量时才允许混淆。 -/
def Separates (d e : Site) (w : List Cell) :=
  ∀ x y, Agree w d e x y → ∀ i j, x i = y j

def twins := ring.map (false,·) ++ ring.map (true,·)

theorem nine_required (d e : Site) (w : List Cell) (h : Separates d e w) :
    9 ≤ w.length := by
  let edges := w.map fun c => ((false,source d c),(true,source e c))
  have connect : forces edges twins := by
    intro f hf i _ j _
    have k := h (fun a => f (false,a)) (fun b => f (true,b))
      ((agree_iff _ _ _ _ _).mpr fun c hc => hf _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    have toRight (p : Bool × Site) : f p = f (true,0) := by
      rcases p with ⟨(_|_),a⟩
      · exact k _ _
      · exact (k 0 a).symm.trans (k _ _)
    exact (toRight i).trans (toRight j).symm
  have le := edges_required edges twins (by decide) connect
  rw [show twins.length = 10 by rfl,show edges.length = w.length by simp [edges]] at le
  omega

/-- 非零平移沿五位走一圈，省略最后一条边仍连通。 -/
def hop (a j : Site) := j+a
theorem path_cover :
    ∀ a p i : Site, a ≠ 0 →
    i = p ∨ i = hop a p ∨ i = hop a (hop a p) ∨
    i = hop a (hop a (hop a p)) ∨ i = hop a (hop a (hop a (hop a p))) := by decide

theorem cycle_broken (x : Signal) (a p : Site) (ha : a ≠ 0)
    (edges : ∀ i, i ≠ p → x i = x (hop a i)) : ∀ i, x i = x p := by
  have distinct : ∀ k j : Site, k ≠ 0 → hop k j ≠ j ∧ hop k (hop k j) ≠ j ∧
      hop k (hop k (hop k j)) ≠ j ∧ hop k (hop k (hop k (hop k j))) ≠ j ∧
      hop k (hop k (hop k (hop k (hop k j)))) = j := by decide
  obtain ⟨a1,a2,a3,a4,a5⟩ := distinct a p ha
  have s4 := edges _ a4
  rw [a5] at s4
  have s3 := (edges _ a3).trans s4
  have s2 := (edges _ a2).trans s3
  have s1 := (edges _ a1).trans s2
  intro i
  rcases path_cover a p i ha with rfl|rfl|rfl|rfl|rfl <;> first | rfl | assumption

def nine (p : Site) := start ++ (ring.erase p).map (1,·)

theorem two_times (d e p : Site) (h : d ≠ e) : Separates d e (nine p) := by
  intro x y he i j
  have eq := (agree_iff _ _ _ _ _).mp he
  have initial : ∀ a, x a = y a := by
    intro a
    have k := eq (0,a) (List.mem_append_left _ (List.mem_map.mpr ⟨a,basis.1 a,rfl⟩))
    simpa only [(by decide : ∀ t v, source t (0,v) = v)] using k
  have ne := (by decide : ∀ d e : Site, d ≠ e → d-e ≠ 0) d e h
  have path : ∀ a, x a = x (p-d) := by
    apply cycle_broken x (d-e) _ ne
    intro a ha
    have bad : a+d ≠ p := fun k => ha ((direction d a p).mp k).symm
    have t := eq (1,a+d) (List.mem_append_right _ (List.mem_map.mpr
      ⟨a+d,(List.mem_erase_of_ne bad).mpr (basis.1 _),rfl⟩))
    have law : ∀ u v b, source u (1,b+u) = b ∧ source v (1,b+u) = hop (u-v) b := by decide
    rw [(law d e a).1,(law d e a).2,← initial] at t
    exact t
  exact (path i).trans ((path j).symm.trans (initial j))

def resolves (w : List Cell) :=
  (∀ d, Covers d w) ∧ (∀ d e, d ≠ e → Separates d e w)

theorem nine_optimal :
    (∀ p, (nine p).length = 9 ∧ resolves (nine p)) ∧
    (∀ w, resolves w → 9 ≤ w.length) := by
  constructor
  · intro p
    refine ⟨(by decide : ∀ t, (nine t).length = 9) p, ?_, fun d e h => two_times d e p h⟩
    intro d i
    simp only [nine,List.map_append]
    exact List.mem_append_left _ ((five_optimal d).1.2 i)
  · exact fun w h => nine_required 1 2 w (h.2 1 2 (by decide))

def transpose (w : List Cell) := w.map Prod.swap

theorem two_sites (d e p : Site) (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e) :
    Separates d e (transpose (nine p)) := by
  intro x y eq i j
  have inv : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → inverse a ≠ inverse b := by decide
  have swap : ∀ a c, a ≠ 0 → (0:Site) - a * source (inverse a) c = source a c.swap := by
    exact fun a c => (by decide : ∀ b t i, b ≠ 0 → (0:Site) - b * source (inverse b) (t,i) = source b (i,t)) a c.1 c.2
  have h := two_times _ _ p (inv d e hd he hne)
    (fun k => x (0-d*k)) (fun k => y (0-e*k)) ((agree_iff _ _ _ _ _).mpr (by
      intro c hc
      rw [swap d c hd,swap e c he]
      exact (agree_iff _ _ _ _ _).mp eq _ (List.mem_map.mpr ⟨c,hc,rfl⟩)))
  have all : ∀ a i : Site, a ≠ 0 → ∃ k : Site, 0 - a*k = i := by decide
  obtain ⟨u,rfl⟩ := all d i hd
  obtain ⟨v,rfl⟩ := all e j he
  exact h u v

/-- 任意实测步数重映到五个相位，等值与否严格保持。 -/
theorem phase_test (n : Nat) (d e : Site) (x y : Signal) (i : Site) :
    flow d x n i = flow e y n i ↔
    word d x (Fin.ofNat 5 n,i) = word e y (Fin.ofNat 5 n,i) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 5
    · rw [link,link,show (Fin.ofNat 5 n).val = n from Nat.mod_eq_of_lt h]
    · have a := ih (n-5) (by omega)
      have k : ∀ m : Nat, Fin.ofNat 5 (m+5) = Fin.ofNat 5 m :=
        fun m => Fin.ext (Nat.add_mod_right m 5)
      rw [show n = (n-5)+5 by omega,after_five,after_five,k,← a]
      exact (by decide : ∀ b c : Bool, (!b) = (!c) ↔ b = c) _ _

def Layout (r : Cell → Nat) := (∀ c, r c < 25) ∧ ∀ a b, r a = r b → a = b
def Split (r : Cell → Nat) (d : Site) (k : Nat) (i : Site) :=
  (∃ c, source d c = i ∧ r c < k) ∧ (∃ c, source d c = i ∧ k ≤ r c)

open Classical in
noncomputable def bits (r : Cell → Nat) (d : Site) (k : Nat) : Nat :=
  ring.countP fun i => decide (Split r d k i)

/-- 左右的初态可拼成同一合法码字，当且仅当所有跨切割初位都给相同的值。 -/
theorem splice (r : Cell → Nat) (d : Site) (k : Nat) (x y : Signal) :
    (∃ z, (∀ c, r c < k → word d z c = word d x c) ∧
      (∀ c, k ≤ r c → word d z c = word d y c)) ↔
      ∀ i, Split r d k i → x i = y i := by
  classical
  have b : ∀ s t u : Bool, (s ^^ u) = (t ^^ u) ↔ s = t := by decide
  simp only [word,b]
  constructor
  · rintro ⟨z,l,j⟩ i ⟨⟨a,ha,la⟩,⟨c,hc,rc⟩⟩
    have left := l a la
    have right := j c rc
    rw [ha] at left
    rw [hc] at right
    exact left.symm.trans right
  · intro h
    refine ⟨fun i => if ∃ a, source d a = i ∧ r a < k then x i else y i,?_,?_⟩
    · intro c l
      exact if_pos ⟨c,rfl,l⟩
    · intro c j
      dsimp only
      split
      · rename_i a
        exact h _ ⟨a,c,rfl,j⟩
      · rfl

def grouped (d : Site) (c : Cell) := 5*(source d c).val + c.1.val

theorem grouped_layout (d : Site) : Layout (grouped d) := by
  constructor
  · intro c
    unfold grouped
    have h := (source d c).isLt
    have k := c.1.isLt
    omega
  · rintro ⟨t,i⟩ ⟨u,j⟩ eq
    change 5*(source d (t,i)).val+t.val = 5*(source d (u,j)).val+u.val at eq
    have tu : t = u := Fin.ext (by omega)
    subst u
    have a : source d (t,i) = source d (t,j) := Fin.ext (by omega)
    have law : ∀ d t i j, source d (t,i) = source d (t,j) → i = j := by decide
    exact congrArg (t,·) (law _ _ _ _ a)

theorem grouped_upper (d : Site) (k : Nat) : bits (grouped d) d k ≤ 1 := by
  classical
  by_cases h : ∃ j, Split (grouped d) d k j
  · obtain ⟨j,⟨a,ha,la⟩,⟨b,hb,rb⟩⟩ := h
    have one : ∀ i : Site, ring.countP (fun l => decide (l = i)) = 1 := by decide
    rw [← one j]
    apply List.countP_mono_left
    intro i _ hi
    obtain ⟨⟨c,hc,lc⟩,⟨f,hf,rf⟩⟩ := of_decide_eq_true hi
    unfold grouped at la rb lc rf
    rw [ha] at la
    rw [hb] at rb
    rw [hc] at lc
    rw [hf] at rf
    exact decide_eq_true (Fin.ext (by have := b.1.isLt; have := f.1.isLt; omega))
  · have z : bits (grouped d) d k = 0 :=
      List.countP_eq_zero.mpr fun i _ hi => h ⟨i,of_decide_eq_true hi⟩
    omega

theorem layout_lower (r : Cell → Nat) (hr : Layout r) (d : Site) :
    ∃ k, 1 ≤ bits r d k := by
  classical
  have eq : ∀ d, source d (0,0) = 0 ∧ source d (1,d) = 0 := by decide
  have ne : r (0,0) ≠ r (1,d) := by
    intro h
    exact (by decide : (0:Site) ≠ 1) (congrArg Prod.fst (hr.2 _ _ h))
  refine ⟨max (r (0,0)) (r (1,d)),List.countP_pos_iff.mpr ⟨0,basis.1 0,decide_eq_true ?_⟩⟩
  by_cases h : r (0,0) < r (1,d)
  · exact ⟨⟨_,(eq d).1, by omega⟩,⟨_,(eq d).2,by omega⟩⟩
  · exact ⟨⟨_,(eq d).2, by omega⟩,⟨_,(eq d).1,by omega⟩⟩

def complete (r : Cell → Nat) (d : Site) (k : Nat) :=
  ∃ i, ∀ c, source d c = i → r c < k

theorem first_complete (r : Cell → Nat) (hr : Layout r) (d : Site) :
    ∃ k, complete r d (k+1) ∧ ¬ complete r d k := by
  classical
  have aux : ∀ n, complete r d n → ∃ k, complete r d (k+1) ∧ ¬ complete r d k := by
    intro n
    induction n with
    | zero =>
      rintro ⟨i,h⟩
      exact False.elim (Nat.not_lt_zero _ (h (0,i) ((by decide : ∀ d j, source d (0,j) = j) d i)))
    | succ n ih =>
      intro h
      by_cases g : complete r d n
      · exact ih g
      · exact ⟨n,h,g⟩
  exact aux 25 ⟨0,fun c _ => hr.1 c⟩

set_option maxHeartbeats 1200000 in
theorem intersections :
    ∀ d e i j : Site, d ≠ e → ∃ t p, source d (t,p) = i ∧ source e (t,p) = j := by decide

theorem split_full (r : Cell → Nat) (d : Site) (k : Nat)
    (h : ∀ i, Split r d k i) : bits r d k = 5 := by
  classical
  exact List.countP_eq_length.mpr (fun _ _ => decide_eq_true (h _))

theorem not_finished (r : Cell → Nat) (d : Site) (k : Nat)
    (h : ¬ complete r d k) (i : Site) : ∃ c, source d c = i ∧ k ≤ r c := by
  exact Classical.byContradiction fun n => h ⟨i,fun c hc => Nat.lt_of_not_ge fun le =>
    n ⟨c,hc,le⟩⟩

/-- 第一条路线首次收齐一个初位。另一条若未收齐任何初位，五个初位此时全部横跨切割。
若另一条已有收齐者，就回看刚才一步，第一条的五个初位当时全部横跨切割。 -/
theorem common_lower (r : Cell → Nat) (hr : Layout r) (d e : Site) (h : d ≠ e) :
    ∃ k, bits r d k = 5 ∨ bits r e k = 5 := by
  classical
  obtain ⟨k,⟨i,done⟩,before⟩ := first_complete r hr d
  by_cases second : complete r e (k+1)
  · obtain ⟨j,other⟩ := second
    obtain ⟨last,il,kl⟩ := not_finished r d k before i
    have n := done last il
    refine ⟨k, .inl (split_full _ _ _ fun a => ⟨?_,not_finished _ _ _ before a⟩)⟩
    by_cases same : a = i
    · subst a
      have two : ∀ d i, source d (0,i) = i ∧ source d (1,i+d) = i := by decide
      obtain ⟨u,v⟩ := two d i
      have au := done _ u
      have av := done _ v
      have diff : r (0,i) ≠ r (1,i+d) := fun eq =>
        (by decide : (0:Site) ≠ 1) (congrArg Prod.fst (hr.2 _ _ eq))
      by_cases small : r (0,i) < k
      · exact ⟨_,u,small⟩
      · exact ⟨_,v,by omega⟩
    · obtain ⟨t,p,ha,hj⟩ := intersections d e a j h
      have different : r (t,p) ≠ r last := fun eq =>
        same (ha.symm.trans ((congrArg (source d) (hr.2 _ _ eq)).trans il))
      have upper := other _ hj
      exact ⟨_,ha,by omega⟩
  · refine ⟨k+1,.inr (split_full _ _ _ fun j => ⟨?_,not_finished _ _ _ second j⟩)⟩
    obtain ⟨t,p,ha,hj⟩ := intersections d e i j h
    exact ⟨_,hj,done _ ha⟩

theorem absolute_upper (r : Cell → Nat) (d : Site) (k : Nat) :
    bits r d k ≤ 5 := List.countP_le_length

/-- 固定传向的三列原始关系。列依次为本位、所胜与所不胜。 -/
def triple (d p : Site) : Site × Site × Site := (p,advance d p,threat d p)

theorem coset :
    ∀ d p q : Site,
    let x := triple d p
    let y := triple d q
    x.1 - y.1 = p-q ∧ x.2.1 - y.2.1 = p-q ∧ x.2.2 - y.2.2 = p-q := by decide

set_option maxHeartbeats 1000000 in
theorem two_columns : ∀ d e p q : Site,
    ((p=q ∧ advance d p = advance e q) ∨ (p=q ∧ threat d p = threat e q) ∨
     (advance d p = advance e q ∧ threat d p = threat e q)) ↔ p=q ∧ d=e := by decide

/-- 仅保留传子与所胜两条路线的并，在原五元群上不对 x−y+z 封闭。 -/
theorem two_routes_not_affine :
    (advance 2 0 - advance 1 0 + advance 2 0 : Site) ≠ advance 1 0 ∧
    (advance 2 0 - advance 1 0 + advance 2 0 : Site) ≠ advance 2 0 := by decide

/-- 只问某一个位名是否命中。要恢复精确值，每两个未被询问的值都必须相同。 -/
def Names (w : List Site) := ∀ p q : Site, (∀ i ∈ w, (i=p ↔ i=q)) → p=q

theorem missing_criterion (w : List Site) :
    Names w ↔ ∀ p q : Site, p ∉ w → q ∉ w → p=q := by
  constructor
  · intro h p q hp hq
    apply h
    exact fun i hi => ⟨fun e => False.elim (hp (e ▸ hi)),fun e => False.elim (hq (e ▸ hi))⟩
  · intro h p q eq
    by_cases hp : p ∈ w
    · exact (eq p hp).mp rfl
    by_cases hq : q ∈ w
    · exact ((eq q hq).mpr rfl).symm
    exact h p q hp hq

theorem four_names :
    Names [0,1,2,3] ∧ ∀ w, Names w → 4 ≤ w.length := by
  classical
  refine ⟨(missing_criterion _).mpr (by decide),?_⟩
  intro w h
  by_cases k : ∃ i : Site, i ∉ w
  · obtain ⟨i,hi⟩ := k
    have le := subset_bound ring (i::w) (by decide) (by
      intro j _
      by_cases hj : j ∈ w
      · exact List.mem_cons.mpr (.inr hj)
      · exact List.mem_cons.mpr (.inl ((missing_criterion w).mp h j i hj hi)))
    rw [show ring.length = 5 by rfl,List.length_cons] at le
    omega
  · exact Nat.le_trans (show 4 ≤ ring.length by decide)
      (subset_bound _ w (by decide) fun i _ => Classical.byContradiction fun hi => k ⟨i,hi⟩)

def pulse (d p t : Site) := p + d*t

theorem pulse_path : ∀ d p t : Site, position d p t.val = pulse d p t := by decide

theorem detection (x : Signal) (d p t q : Site) :
    flow d (flipAt x p) t.val q ≠ flow d x t.val q ↔ q = pulse d p t := by
  rw [disturbance,pulse_path]

def arrives (d p q : Site) := (q-p) * inverse d

set_option maxHeartbeats 1000000 in
theorem arrival : ∀ d p t q : Site, d ≠ 0 → (q = pulse d p t ↔ t = arrives d p q) := by decide

set_option maxHeartbeats 1000000 in
theorem one_clock : ∀ d e p q : Site, d ≠ 0 → e ≠ 0 →
    (arrives d p q = arrives e p q ↔ p = q ∨ d = e) := by decide

theorem clock_examples :
    [1,2,3,4].map (fun d => arrives d 0 2) = [2,1,4,3] ∧
    (∀ d, d ≠ 0 → arrives d 0 0 = 0) := by decide

/-- 起点与首拍的自由度。没有指定时间零点时，同一轨迹只决定合成截距。 -/
def shifted (d p delay t : Site) := pulse d p (t + delay)

set_option maxHeartbeats 1000000 in
theorem offset_ambiguity :
    ∀ d p k t : Site, shifted d p k t = pulse d (pulse d p k) t := by decide

/-- 不同传向的并集即使放到二值轨迹空间，也未必保留仿射闭包。
三个合法轨迹的逐格异或，初始时全低，一步后在脾位仍低，任何方向都不允许。 -/
def witness (c : Cell) :=
  word 1 (fun i => decide (i = 0)) c ^^ word 2 (fun i => decide (i = 0)) c ^^
    word 2 (fun _ => false) c

theorem flow_not_affine : ¬ ∃ d x, ∀ c, witness c = word d x c := by
  rintro ⟨d,x,h⟩
  have base : ∀ i, x i = false := by
    intro i
    have k := h (0,i)
    rw [show witness (0,i) = false from (by decide : ∀ j, witness (0,j) = false) i,
      link] at k
    exact k.symm
  have bad := h (1,2)
  rw [word,base] at bad
  exact (by decide : witness (1,2) ≠ (false ^^ odd 1)) bad

/-- 《气厥论》五脏移寒、移热的有序目标。四条共边，肾起的一条不同。 -/
def transfer (hot : Bool) (i : Site) : Site :=
  if i = 4 then (if hot then 2 else 0) else [1,3,0,4][i.val]?.getD 0

theorem targets :
    (ring.map (organ ∘ transfer false) = ["心","肺","肝","肾","肝"]) ∧
    (ring.map (organ ∘ transfer true) = ["心","肺","肝","肾","脾"]) ∧
    (∀ i, transfer true i = transfer false i ↔ i ≠ 4) ∧
    (∀ i j, transfer true i = transfer true j ↔ i = j) ∧
    (∀ i j, transfer false i = transfer false j ↔
       i = j ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2)) := by decide

theorem heat_alone :
    ∃ perm : Site → Site, (∀ i j, perm i = perm j → i = j) ∧
      ∀ i, perm (transfer true i) = advance 1 (perm i) :=
  ⟨fun i => ([0,1,4,2,3] : List Site)[i.val]?.getD 0, by decide⟩

/-- 允许同一次任意重标，甚至允许不同的两个位移。平移须交换，原关系不交换。 -/
theorem no_joint_relabelling (hot : Bool) (f : Site → Site)
    (injective : ∀ i j, f i = f j → i = j) (a b : Site)
    (first : ∀ i, f (advance 2 i) = advance a (f i))
    (second : ∀ i, f (transfer hot i) = advance b (f i)) : False := by
  have commute : ∀ u v r, advance u (advance v r) = advance v (advance u r) := by decide
  have bad : transfer hot (advance 2 0) = advance 2 (transfer hot 0) := by
    apply injective
    rw [second,first,first,second,commute]
  exact (by decide : ∀ h, transfer h (advance 2 0) ≠ advance 2 (transfer h 0)) hot bad

/-- 受者之外若只取一项是非，肝的三种来路必有两条重合。两项足够。 -/
theorem receiver_only :
    (¬ ∃ f : Bool → Site → Bool, ∀ h i g j, transfer h i = transfer g j →
      f h i = f g j → h = g ∧ i = j) ∧
    (∀ h i g j, transfer h i = transfer g j → h = g → (i = 4 ↔ j = 4) → i = j) := by
  refine ⟨?_,by decide⟩
  rintro ⟨f,inj⟩
  have a : f false 2 ≠ f true 2 := fun h => Bool.false_ne_true (inj _ _ _ _ (by decide) h).1
  have b : f false 2 ≠ f false 4 := fun h =>
    (by decide : (2:Site) ≠ 4) (inj _ _ _ _ (by decide) h).2
  have c : f true 2 ≠ f false 4 := fun h => (by decide : true ≠ false) (inj _ _ _ _ (by decide) h).1
  exact (by decide : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False) _ _ _ a b c

open MedicalHarness.Studies MedicalHarness.Studies.SWCore

theorem shared_pair :
    transfer false 2 = transfer true 2 ∧
    run SW35.rules [⟨.subject,"脾"⟩,⟨.event,"移寒"⟩,⟨.site,"肝"⟩] = [⟨.sign,"痈肿筋挛"⟩] ∧
    run SW35.rules [⟨.subject,"脾"⟩,⟨.event,"移热"⟩,⟨.site,"肝"⟩] = [⟨.sign,"惊衄"⟩] := by decide

/-- 日作与严格间日两种周期。未确立首次时，间日允许两个相位。 -/
def recurrence (p : Option Bool) (t : Nat) :=
  match p with
  | none => true
  | some b => (t % 2 == 1) == b

theorem recurrence_link (o k : Nat) :
    recurrence none (SW35.attack o 1 k) = true ∧
    recurrence (some (o % 2 == 1)) (SW35.attack o 2 k) = true ∧
    recurrence (some (o % 2 == 1)) (SW35.attack o 2 k + 1) = false := by
  simp [recurrence,SW35.attack]
  by_cases h : o % 2 = 1
  · have e : (o + 2 * k + 1) % 2 = 0 := by omega
    simp [h,e]
  · have e : (o + 2 * k + 1) % 2 = 1 := by omega
    simp [h,e]

theorem parity (w : Nat → Prop) :
    (∀ a b, (∀ i, w i → recurrence a i = recurrence b i) → a = b) ↔
    ∀ p : Bool, ∃ i, w i ∧ (i % 2 == 1) = p := by
  constructor
  · intro h p
    apply Classical.byContradiction
    intro absent
    have bad := h none (some (!p)) (by
      intro i hi
      have ne : (i % 2 == 1) ≠ p := fun eq => absent ⟨i,hi,eq⟩
      cases p <;> cases k : (i % 2 == 1) <;> simp [recurrence,k] at ne ⊢)
    contradiction
  · intro h a b eq
    obtain ⟨i,hi,ei⟩ := h false
    obtain ⟨j,hj,ej⟩ := h true
    have l := eq i hi
    have r := eq j hj
    cases a <;> cases b <;> simp [recurrence,ei,ej] at l r ⊢ <;> simp_all

theorem dated (a b : Int) :
    (a+25 = b+21 ∧ a+26 = b+22) ↔ b = a+4 := by omega

theorem common_origin :
    (26:Nat)-25 = 22-21 ∧ (∀ a : Int, ¬ (a+25 = a+21 ∧ a+26 = a+22)) := by constructor; decide; intro a; omega

end MedicalHarness.Unified.Cycles
