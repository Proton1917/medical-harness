import MedicalHarness.Unified.TreeExtension

/-! 每书一个节点。同一列的不同出现只能沿实际核对的边传值。
    允许中转旧列，禁止增加任何局部判断。 -/

namespace MedicalHarness.Unified.OverlapTree
open TreeExtension

universe u v w
variable {I : Type u} {K : Type v} (t : Tree I)

/-- 以 e 为根的子树，含 e 自身。e 非根时，这就是去掉其父边后的一侧。 -/
inductive Below (e : I) : I → Prop
  | here : Below e e
  | step {i} : i ≠ t.root → Below e (t.parent i) → Below e i

variable {t} {e i j : I}

private theorem rise (h : Below t e i) (ne : i ≠ e) :
    i ≠ t.root ∧ Below t e (t.parent i) := by
  cases h with
  | here => exact (ne rfl).elim
  | step nr p => exact ⟨nr,p⟩

private theorem reaches_root (t : Tree I) (i : I) : Below t t.root i := by
  by_cases ne : i = t.root
  · subst i; exact .here
  · exact .step ne (reaches_root t (t.parent i))
termination_by t.depth i
decreasing_by exact t.smaller i ne

private theorem nest (h : Below t e i) (g : Below t i j) : Below t e j := by
  induction g with
  | here => exact h
  | step ne _ ih => exact .step ne ih

private theorem depth_le (h : Below t e i) : t.depth e ≤ t.depth i := by
  induction h with
  | here => exact Nat.le_refl _
  | step ne _ ih => exact Nat.le_trans ih (Nat.le_of_lt (t.smaller _ ne))

private theorem outside (ne : e ≠ t.root) : ¬ Below t e (t.parent e) :=
  fun h => Nat.not_le_of_lt (t.smaller e ne) (depth_le h)

private theorem comparable (a : Below t e j) (b : Below t i j) :
    Below t e i ∨ Below t i e := by
  induction a with
  | here => exact .inr b
  | @step j ne h ih =>
    by_cases eq : j = i
    · subst j; exact .inl (.step ne h)
    · exact ih (rise b eq).2

variable (t) (S : I → K → Prop)

/-- 从一棵树切开，左右两侧都提到该列。 -/
def Cross (e : I) (k : K) :=
  e ≠ t.root ∧ (∃ x, S x k ∧ Below t e x) ∧ (∃ y, S y k ∧ ¬ Below t e y)

/-- 把每条被切开的列放到该边两端。 -/
def Pad (i : I) (k : K) :=
  S i k ∨ ∃ e, Cross t S e k ∧ (i = e ∨ i = t.parent e)

/-- 切开的列是强制项。若边上漏一端，按切割两侧赋真假，边检验无法发现差异。 -/
theorem necessary {R : I → K → Prop} (ext : ∀ a k, S a k → R a k)
    (run : Running t R) (i k) (h : Pad t S i k) : R i k := by
  classical
  rcases h with hs | ⟨e,⟨ne,⟨x,hx,dx⟩,⟨y,hy,dy⟩⟩,hi⟩
  · exact ext i k hs
  apply Classical.byContradiction
  intro missing
  let f (a) := decide (Below t e a)
  have good : ∀ a, a ≠ t.root → R (t.parent a) k → R a k → f (t.parent a) = f a := by
    intro a nr hp ha
    by_cases ea : a = e
    · subst a
      rcases hi with rfl | rfl
      · exact (missing ha).elim
      · exact (missing hp).elim
    have same : Below t e (t.parent a) ↔ Below t e a :=
      ⟨.step nr,fun h => (rise h ea).2⟩
    simp only [f, same]
  have bad := (running_iff_binary t R).mp run k f good x y (ext _ _ hx) (ext _ _ hy)
  simp [f, dx, dy] at bad

/-- 每个补点在任意切割下，均有同侧的原始出现。 -/
private theorem same_side (i k) (hi : Pad t S i k) (e : I) :
    ∃ x, S x k ∧ (Below t e i ↔ Below t e x) := by
  rcases hi with hs | ⟨b,⟨nb,⟨x,hx,bx⟩,⟨y,hy,by'⟩⟩,hi⟩
  · exact ⟨i,hs,Iff.rfl⟩
  by_cases eb : b = e
  · subst b
    rcases hi with rfl | rfl
    · exact ⟨x,hx,⟨fun _ => bx,fun _ => .here⟩⟩
    · exact ⟨y,hy,iff_of_false (outside nb) by'⟩
  have side : Below t e i ↔ Below t e b := by
    rcases hi with rfl | rfl
    · exact Iff.rfl
    · exact ⟨.step nb,fun h => (rise h eb).2⟩
  by_cases be : Below t b e
  · have no : ¬ Below t e b := fun eb' =>
      outside nb (nest be (rise eb' eb).2)
    exact ⟨y,hy,side.trans (iff_of_false no (fun d => by' (nest be d)))⟩
  · exact ⟨x,hx,side.trans ⟨fun d => nest d bx,fun d => (comparable d bx).resolve_right be⟩⟩

/-- 补齐后每条边的共同列恰好是跨越此切割的原列。 -/
theorem edge_load (ne : e ≠ t.root) (k) :
    Pad t S e k ∧ Pad t S (t.parent e) k ↔ Cross t S e k := by
  constructor
  · rintro ⟨he,hp⟩
    obtain ⟨x,hx,dx⟩ := same_side t S _ _ he e
    obtain ⟨y,hy,dy⟩ := same_side t S _ _ hp e
    exact ⟨ne,⟨x,hx,dx.mp .here⟩,⟨y,hy,fun h => outside ne (dy.mpr h)⟩⟩
  · exact fun h => ⟨.inr ⟨e,h,.inl rfl⟩,.inr ⟨e,h,.inr rfl⟩⟩

private def Above (k : K) (a : I) := ∀ x, S x k → Below t a x

/-- 即使分支无限，有一处原始出现就能用其深度作上界。 -/
private theorem deepest {k : K} {x : I} (hx : S x k) (a : I) (ha : Above t S k a) :
    ∃ q, Above t S k q ∧ ∀ b, Above t S k b → t.depth b ≤ t.depth q := by
  by_cases more : ∃ b, Above t S k b ∧ t.depth a < t.depth b
  · obtain ⟨b,hb,lt⟩ := more
    exact deepest hx b hb
  · exact ⟨a,ha,fun b hb => Nat.le_of_not_lt (fun lt => more ⟨b,hb,lt⟩)⟩
termination_by t.depth x - t.depth a
decreasing_by
  have := depth_le (hb x hx)
  omega

private theorem climb {k : K} {q x : I} (hx : S x k)
    (maximal : ∀ b, Above t S k b → t.depth b ≤ t.depth q)
    (f : I → Bool) (good : ∀ b, Cross t S b k → f (t.parent b) = f b)
    (i : I) (qi : Below t q i) (ix : Below t i x) : f i = f q := by
  by_cases eq : i = q
  · rw [eq]
  obtain ⟨nr,qp⟩ := rise qi eq
  have deeper : t.depth q < t.depth i := Nat.lt_of_le_of_lt (depth_le qp) (t.smaller i nr)
  have other : ∃ y, S y k ∧ ¬ Below t i y := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_lt deeper (maximal _ fun y hy => Classical.byContradiction
      (fun dy => no ⟨y,hy,dy⟩))
  have eq' := good i ⟨nr,⟨x,hx,ix⟩,other⟩
  exact eq'.symm.trans (climb hx maximal f good (t.parent i) qp (nest (.step nr .here) ix))
termination_by t.depth i
decreasing_by exact t.smaller i nr

/-- 所有原始出现能沿补列走到最深公共祖先。每个新增点在某条这类路径上。 -/
theorem padded_running : Running t (Pad t S) := by
  apply (running_iff_binary t _).mpr
  intro k f edge i j hi hj
  obtain ⟨x,hx,_⟩ := same_side t S i k hi i
  obtain ⟨q,hq,mx⟩ := deepest t S hx t.root (fun y _ => reaches_root t y)
  have good (b) (hb : Cross t S b k) : f (t.parent b) = f b :=
    let p := (edge_load t S hb.1 k).mpr hb
    edge b hb.1 p.2 p.1
  have all (b) (hb : Pad t S b k) : f b = f q := by
    obtain ⟨z,hz,dz⟩ := same_side t S b k hb b
    obtain ⟨y,hy,dy⟩ := same_side t S b k hb q
    exact climb t S hz mx f good b (dy.mpr (hq y hy)) (dz.mp .here)
  exact (all i hi).trans (all j hj).symm

/-- 同一棵树上的逐点最小补列，不仅是某一个最小代价的选择。 -/
theorem least_padding :
    Running t (Pad t S) ∧ (∀ i k, S i k → Pad t S i k) ∧
    ∀ R, (∀ i k, S i k → R i k) → Running t R → ∀ i k, Pad t S i k → R i k :=
  ⟨padded_running t S,fun _ _ => Or.inl,fun _ => necessary t S⟩


section Exact
variable {S} {V : K → Type w}

/-- 中转点对新增的值没有自己的判断，原表只读取原有部分。 -/
def trim {i} (x : Row (Pad t S) V i) : Row S V i :=
  fun k h => x k (.inl h)

def padded (A : Rules S V) : Rules (Pad t S) V :=
  fun i x => A i (trim t x)

/-- 任给一整组旧行，正好在能给它们一个共同解释时，才有保留原行的补列逐边解。 -/
theorem old_rows_iff (A : Rules S V) (r : ∀ i, Row S V i) :
    (∃ g : World S V, Joint A g ∧ ∀ i, cut g i = r i) ↔
    ∃ z : ∀ i, Allowed (padded t A) i,
      Fits t (overlap t (padded t A)) z ∧ ∀ i, trim t (z i).val = r i := by
  constructor
  · rintro ⟨g,hg,hr⟩
    let w : World (Pad t S) V := fun k h => g k (by
      obtain ⟨i,hi⟩ := h
      obtain ⟨x,hx,_⟩ := same_side t S i k hi i
      exact ⟨x,hx⟩)
    exact ⟨fun i => ⟨cut w i,hg i⟩,fun _ _ _ _ _ => rfl,hr⟩
  · rintro ⟨z,hz,hr⟩
    obtain ⟨w,hw,eq,_⟩ := (join_exact t (padded_running t S) _ z).mp hz
    let g : World S V := fun k h => w k (by obtain ⟨i,hi⟩ := h; exact ⟨i,.inl hi⟩)
    exact ⟨g,hw,fun i => (congrArg (trim t) (eq i)).trans (hr i)⟩

end Exact

section Components

/-- 这个节点有该列，父节点没有该列或此处已是根。 -/
def First (k : K) (a : I) := S a k ∧ (a = t.root ∨ ¬ S (t.parent a) k)

open Classical in
noncomputable def top (k : K) (a : I) : I :=
  if _h : a ≠ t.root ∧ S (t.parent a) k then top k (t.parent a) else a
termination_by t.depth a
decreasing_by exact t.smaller a _h.1

private theorem top_fixed {k a} (h : First t S k a) : top t S k a = a := by
  rw [top, dif_neg]
  exact fun g => (h.2.resolve_left g.1) g.2

private theorem top_first {k a} (h : S a k) : First t S k (top t S k a) := by
  rw [top]
  split
  · rename_i hp
    exact top_first hp.2
  · rename_i hp
    by_cases e : a = t.root
    · exact ⟨h,.inl e⟩
    · exact ⟨h,.inr fun hn => hp ⟨e,hn⟩⟩
termination_by t.depth a
decreasing_by exact t.smaller a (show a ≠ t.root ∧ S (t.parent a) k from by assumption).1

def EqualEdges (k : K) (f : I → Bool) :=
  ∀ a, a ≠ t.root → S (t.parent a) k → S a k → f (t.parent a) = f a

private theorem at_top {k f} (h : EqualEdges t S k f) (a) (ha : S a k) :
    f (top t S k a) = f a := by
  rw [top]
  split
  · rename_i hp
    exact (at_top h _ hp.2).trans (h _ hp.1 hp.2 ha)
  · rfl
termination_by t.depth a
decreasing_by exact t.smaller a (show a ≠ t.root ∧ S (t.parent a) k from by assumption).1

/-- 逐边检查后，每个分量仍能独立赋一个布尔值。 -/
theorem independent {k} (f : I → Bool) :
    EqualEdges t S k (fun a => f (top t S k a)) ∧
    ∀ a, First t S k a → f (top t S k a) = f a := by
  refine ⟨?_,fun _ ha => congrArg f (top_fixed t S ha)⟩
  intro a nr hp _
  change f (top t S k (t.parent a)) = f (top t S k a)
  conv => rhs; rw [top, dif_pos ⟨nr,hp⟩]

theorem running_iff_unique :
    Running t S ↔ ∀ k a b, First t S k a → First t S k b → a = b := by
  classical
  rw [running_iff_binary]
  constructor
  · intro h k a b ha hb
    let f (i : I) := decide (a = i)
    have g := independent t S (k := k) f
    have eq := h k (fun i => f (top t S k i)) g.1 a b ha.1 hb.1
    change f (top t S k a) = f (top t S k b) at eq
    rw [g.2 a ha, g.2 b hb] at eq
    simpa [f] using eq
  · intro h k f he a b ha hb
    rw [← at_top t S he a ha, ← at_top t S he b hb,
        h k _ _ (top_first t S ha) (top_first t S hb)]

open Classical in
/-- 各书至多列一次时，出现次数恰分为分量首节点与本列内部边。 -/
theorem count_split (k : K) (books : List I) :
    (books.filter (fun i => decide (S i k))).length =
      (books.filter (fun i => decide (First t S k i))).length +
      (books.filter (fun i => decide (S i k ∧ i ≠ t.root ∧ S (t.parent i) k))).length := by
  induction books with
  | nil => rfl
  | cons i tail ih =>
    simp only [← List.countP_eq_length_filter, List.countP_cons, decide_eq_true_eq] at *
    unfold First at *
    split <;> split <;> split <;> grind


def Checks (tests : List (I × I)) (f : I → Bool) :=
  ∀ z ∈ tests, f z.1 = f z.2

/-- 每额外比较两点至多消除一个独立自由度。合并第一对的两端，归纳于余下的检查。 -/
private theorem need_edges (tests : List (I × I)) (xs : List I) (nd : xs.Nodup)
    (force : ∀ f, Checks tests f → ∀ a ∈ xs, ∀ b ∈ xs, f a = f b) :
    xs.length ≤ tests.length + 1 := by
  classical
  cases tests with
  | nil =>
    cases xs with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs =>
        have ne : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have bad := force (fun x => decide (a = x)) (by simp [Checks]) a
          (by simp) b (by simp)
        simp [ne] at bad
  | cons edge tests =>
    let m (i) := if i = edge.1 then edge.2 else i
    let rest := tests.map (fun z => (m z.1,m z.2))
    have contracted : (xs.erase edge.1).length ≤ rest.length + 1 := by
      refine need_edges rest _ (nd.erase _) ?_
      intro f hf a ha b hb
      have pull : Checks (edge :: tests) (fun i => f (m i)) := by
        intro z hz
        rcases List.mem_cons.mp hz with eq | mem
        · subst z; simp [m]
        · exact hf _ (List.mem_map.mpr ⟨z,mem,rfl⟩)
      have eq := force _ pull a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)
      have na : a ≠ edge.1 := fun h => nd.not_mem_erase (h ▸ ha)
      have nb : b ≠ edge.1 := fun h => nd.not_mem_erase (h ▸ hb)
      simpa [m,na,nb] using eq
    simp only [rest,List.length_map] at contracted
    by_cases he : edge.1 ∈ xs
    · rw [List.length_erase_of_mem he] at contracted
      rw [List.length_cons]; omega
    · rw [List.erase_of_not_mem he] at contracted
      rw [List.length_cons]; omega

termination_by tests.length
decreasing_by simp; subst_vars; simp

/-- 任意方案至少补分量数减一项同列核对。比较其他分量内部的端点也计入下界。 -/
theorem minimum_checks (k : K) (xs : List I) (nd : xs.Nodup)
    (first : ∀ a ∈ xs, First t S k a) (tests : List (I × I))
    (force : ∀ f, EqualEdges t S k f → Checks tests f → ∀ a b, S a k → S b k → f a = f b) :
    xs.length ≤ tests.length + 1 := by
  let rest := tests.map (fun z => (top t S k z.1, top t S k z.2))
  suffices xs.length ≤ rest.length + 1 by simpa [rest] using this
  refine need_edges rest xs nd ?_
  intro f hf a ha b hb
  obtain ⟨good,e⟩ := independent t S (k := k) f
  have h : Checks tests (fun i => f (top t S k i)) := fun z hz =>
    hf _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  exact (e a (first _ ha)).symm.trans
    ((force _ good h a b (first _ ha).1 (first _ hb).1).trans (e b (first _ hb)))

/-- 分量首节点表非空时，把第一个与其余逐一核对即达到下界。 -/
theorem enough_checks (k : K) (a : I) (xs : List I)
    (complete : ∀ i, First t S k i → i ∈ a :: xs) (f : I → Bool)
    (edge : EqualEdges t S k f) (extra : Checks (xs.map fun x => (a,x)) f) :
    ∀ i j, S i k → S j k → f i = f j := by
  have eq (i) (hi : S i k) : f a = f i := by
    rw [← at_top t S edge i hi]
    rcases List.mem_cons.mp (complete _ (top_first t S hi)) with h | h
    · rw [h]
    · exact extra _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  exact fun i j hi hj => (eq i hi).symm.trans (eq j hj)

/-- 只有两书出现的列迫使两书直接相邻。 -/
private theorem pair_edge (run : Running t S) (a b : I) (ne : a ≠ b)
    (k : K) (pair : ∀ i, S i k ↔ i = a ∨ i = b) :
    (t.parent a = b ∧ t.depth b < t.depth a) ∨
      (t.parent b = a ∧ t.depth a < t.depth b) := by
  have if_child (u v : I) (hu : S u k) (first : ¬ First t S k u)
      (h : S (t.parent u) k → t.parent u = u ∨ t.parent u = v) :
      t.parent u = v ∧ t.depth v < t.depth u := by
    have nr : u ≠ t.root := fun he => first ⟨hu,.inl he⟩
    have hp : S (t.parent u) k := Classical.byContradiction fun n => first ⟨hu,.inr n⟩
    have down := t.smaller u nr
    rcases h hp with e | e
    · rw [e] at down; exact (Nat.lt_irrefl _ down).elim
    · exact ⟨e,e ▸ down⟩
  by_cases topA : First t S k a
  · have topB : ¬ First t S k b := fun h => ne ((running_iff_unique t S).mp run k _ _ topA h)
    exact .inr (if_child b a ((pair b).mpr (.inr rfl)) topB (fun p => ((pair _).mp p).symm))
  · exact .inl (if_child a b ((pair a).mpr (.inl rfl)) topA (pair _).mp)

/-- 任意三家各两两独占一列，已足以排除任意大小的原书连接树。 -/
theorem three_pairs {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    {x y z : K} (p : ∀ i, S i x ↔ i = a ∨ i = b)
    (q : ∀ i, S i y ↔ i = b ∨ i = c) (r : ∀ i, S i z ↔ i = c ∨ i = a) :
    ¬ Running t S := by
  intro run
  have u := pair_edge t S run _ _ ab x p
  have v := pair_edge t S run _ _ bc y q
  have w := pair_edge t S run _ _ ca z r
  grind


end Components

section Realized
variable {V : K → Type w}

/-- 每个节点可分别取自一个合格整表模型。各行只在给定书对上核对给定列。 -/
def Matches (test : I → I → K → Prop) (z : I → World S V) :=
  ∀ i j k (hi : S i k) (hj : S j k), test i j k →
    z i k ⟨i,hi⟩ = z j k ⟨j,hj⟩

/-- 在真实可用的两份整表模型上，此列不同，其他跨书列都相同。私有列可以连带改变。 -/
def Witness (W : World S V → Prop) (k : K) :=
  ∃ x y : World S V, W x ∧ W y ∧
    (∀ h, x k h ≠ y k h) ∧
    ∀ i j l, i ≠ j → l ≠ k → ∀ (hi : S i l) (hj : S j l), x l ⟨i,hi⟩ = y l ⟨j,hj⟩

def Sound (W : World S V → Prop) (test : I → I → K → Prop) :=
  ∀ z, (∀ i, W (z i)) → Matches S test z → Matches S (fun _ _ _ => True) z

/-- 用两模型逐节点选择，说明真实可行行也会暴露断列。无需假定各列联合独立。 -/
theorem witness_forces {W : World S V → Prop} {k : K} (wit : Witness S W k)
    {test : I → I → K → Prop} (sound : Sound S W test) (f : I → Bool)
    (checks : ∀ i j, S i k → S j k → test i j k → f i = f j) :
    ∀ i j, S i k → S j k → f i = f j := by
  obtain ⟨x,y,hx,hy,ne,other⟩ := wit
  let z (i) := if f i then x else y
  have ok : Matches S test z := by
    intro i j l hi hj e
    by_cases eq : f i = f j
    · simp [z,eq]
    have ij : i ≠ j := fun h => eq (congrArg f h)
    have lk : l ≠ k := by
      intro h
      subst l
      exact eq (checks i j hi hj e)
    have same := other i j l ij lk hi hj
    unfold z
    split <;> split
    · rfl
    · exact same
    · exact same.symm
    · rfl
  have valid : ∀ i, W (z i) := by
    intro i
    unfold z
    split
    · exact hx
    · exact hy
  intro i j hi hj
  have same := sound _ valid ok i j k hi hj trivial
  cases a : f i <;> cases b : f j
  · rfl
  · exact (ne ⟨i,hi⟩ (by simpa [z,a,b] using same.symm)).elim
  · exact (ne ⟨i,hi⟩ (by simpa [z,a,b] using same)).elim
  · rfl

/-- 如果只准添加同列书对核对，见证列上的分量下界对受限模型依然有效。 -/
theorem realized_minimum {W : World S V → Prop} {k : K} (wit : Witness S W k)
    (tests : K → List (I × I))
    (sound : Sound S W fun i j l => (j ≠ t.root ∧ i = t.parent j) ∨ (i,j) ∈ tests l)
    (xs : List I) (nd : xs.Nodup) (first : ∀ a ∈ xs, First t S k a) :
    xs.length ≤ (tests k).length + 1 := by
  refine minimum_checks t S k xs nd first _ ?_
  intro f edges extra
  apply witness_forces S wit sound f
  rintro i j hi hj (⟨nr,rfl⟩ | mem)
  · exact edges j nr hi hj
  · exact extra _ mem


def Varies (W : World S V → Prop) (k : K) :=
  ∃ x y : World S V, W x ∧ W y ∧ ∃ h, x k h ≠ y k h

/-- 只要求真实可取行的共同列相符时，若每个会变的跨书列都有单列见证，
    连续交集对这些列也成为必要条件。单书列、常值列不用检查。 -/
theorem realized_running_iff (W : World S V → Prop)
    (rich : ∀ k i j, i ≠ j → S i k → S j k → Varies S W k → Witness S W k) :
    Sound S W (fun i j _ => j ≠ t.root ∧ i = t.parent j) ↔
    Running t (fun i k => S i k ∧ Varies S W k) := by
  classical
  rw [running_iff_binary]
  constructor
  · intro sound k f h i j hi hj
    by_cases ne : i = j
    · rw [ne]
    have wit := rich k i j ne hi.1 hj.1 hi.2
    refine witness_forces S wit sound f ?_ i j hi.1 hj.1
    rintro a b ha hb ⟨n,rfl⟩
    exact h b n ⟨ha,hi.2⟩ ⟨hb,hi.2⟩
  · intro run z valid ok i j k hi hj _
    apply Classical.byContradiction
    intro ne
    have hv : Varies S W k := ⟨z i,z j,valid i,valid j,⟨i,hi⟩,ne⟩
    let f (a) := decide (z i k ⟨i,hi⟩ = z a k ⟨i,hi⟩)
    have edges : ∀ a, a ≠ t.root → S (t.parent a) k ∧ Varies S W k →
        S a k ∧ Varies S W k → f (t.parent a) = f a := by
      intro a nr hp ha
      have same := ok _ _ k hp.1 ha.1 ⟨nr,rfl⟩
      unfold f
      rw [same]
    have eq := run k f edges i j ⟨hi,hv⟩ ⟨hj,hv⟩
    simp [f,ne] at eq

end Realized

section Remainder

variable {S} {V : K → Type w} {H : Type u}

/-- 每列从原先见到它的任意一本书取值，只有核对一致后才可据此作判断。 -/
noncomputable def collect (r : ∀ i, Row S V i) : World S V :=
  fun k h => r (Classical.choose h) k (Classical.choose_spec h)

theorem collected {r : ∀ i, Row S V i} {g : World S V}
    (same : ∀ i, cut g i = r i) : collect r = g := by
  funext k h
  unfold collect
  rw [← same]
  rfl

/-- 尚未显示在任何分书的列。固定值可以指定未记，要求肯定和禁止肯定另列。 -/
structure Tail (H : Type u) where
  fixed : H → Option (Option Bool)
  yes : H → Prop
  ban : H → Prop

def Fills (b : Tail H) (y : H → Option Bool) :=
  (∀ a v, b.fixed a = some v → y a = v) ∧
  (∀ a, b.yes a → y a = some true) ∧
  (∀ a, b.ban a → y a ≠ some true)

def Consistent (b : Tail H) :=
  (∀ a, b.yes a → ¬ b.ban a) ∧
  ∀ a v, b.fixed a = some v → (b.yes a → v = some true) ∧ (b.ban a → v ≠ some true)

/-- 每个未显示列只承担自身的要求时，逐列核对就够。需要肯定则选肯定，其余未固定列留空。 -/
theorem tail_iff (b : Tail H) : (∃ y, Fills b y) ↔ Consistent b := by
  classical
  constructor
  · rintro ⟨y,hf,hy,hb⟩
    exact ⟨fun a h n => hb a n (hy a h),fun a v e => by
      rw [← hf a v e]
      exact ⟨hy a,hb a⟩⟩
  · rintro ⟨sep,valid⟩
    let y a := (b.fixed a).getD (if b.yes a then some true else none)
    refine ⟨y,?_,?_,?_⟩
    · intro a v h; simp [y,h]
    · intro a h
      cases e : b.fixed a with
      | some v => simpa [y,e] using (valid a v e).1 h
      | none => simp [y,e,h]
    · intro a h
      cases e : b.fixed a with
      | some v => simpa [y,e] using (valid a v e).2 h
      | none =>
        have n : ¬ b.yes a := fun a' => sep _ a' h
        simp [y,e,n]

/-- 局部律、剩余可见条件和未显示列的约束必须全部核对。
    同一组局部行有整表扩充的充要条件，允许任意数目的节点和带类型的列。 -/
theorem assembly_iff (A : Rules S V) (C : World S V → Prop) (b : World S V → Tail H)
    (r : ∀ i, Row S V i) :
    (∃ g : World S V, ∃ y, Joint A g ∧ C g ∧ Fills (b g) y ∧ ∀ i, cut g i = r i) ↔
    (∃ z : ∀ i, Allowed (padded t A) i,
        Fits t (overlap t (padded t A)) z ∧ ∀ i, trim t (z i).val = r i) ∧
      C (collect r) ∧ Consistent (b (collect r)) := by
  rw [← old_rows_iff t A r]
  constructor
  · rintro ⟨g,y,hg,hc,hy,e⟩
    rw [collected e]
    exact ⟨⟨g,hg,e⟩,hc,(tail_iff _).mp ⟨y,hy⟩⟩
  · rintro ⟨⟨g,hg,e⟩,hc,hb⟩
    rw [collected e] at hc hb
    obtain ⟨y,hy⟩ := (tail_iff _).mpr hb
    exact ⟨g,y,hg,hc,hy,e⟩

end Remainder

section Days

private theorem least_upper (hi : I → Nat) (A : I → Prop) (i : I) (h : A i) :
    ∃ j, A j ∧ ∀ a, A a → hi j ≤ hi a := by
  by_cases s : ∃ k, A k ∧ hi k < hi i
  · obtain ⟨k,hk,lt⟩ := s
    exact least_upper hi A k hk
  · exact ⟨i,h,fun k hk => Nat.le_of_not_lt fun lt => s ⟨k,hk,lt⟩⟩
termination_by hi i

/-- 同一起算点的非空整数区间。两两能共用一天，恰能全部共用一天。 -/
theorem days_iff (lo hi : I → Nat) (A : I → Prop) :
    (∃ n, ∀ i, A i → lo i ≤ n ∧ n ≤ hi i) ↔
    ∀ i j, A i → A j → lo i ≤ hi j := by
  constructor
  · rintro ⟨n,h⟩ i j a b
    exact Nat.le_trans (h i a).1 (h j b).2
  · intro pairs
    by_cases e : ∃ i, A i
    · obtain ⟨i,hi'⟩ := e
      obtain ⟨j,hj,m⟩ := least_upper hi A i hi'
      exact ⟨hi j,fun a ha => ⟨pairs a j ha hj,m a ha⟩⟩
    · exact ⟨0,fun i hi' => (e ⟨i,hi'⟩).elim⟩

end Days

end MedicalHarness.Unified.OverlapTree
