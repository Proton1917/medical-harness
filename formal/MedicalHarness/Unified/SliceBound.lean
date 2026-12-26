import Std

/-! 三方各自施行线性映射。混合三种方向的切片数给出可提取的对角长度上界。
证明直接在坐标上消元，不假定三种映射可逆，允许不同项相消。 -/
namespace MedicalHarness.Unified.SliceBound

open Lean.Grind

abbrev Tensor (K I : Type) := I → I → I → K

/-- 有限坐标空间上的普通线性映射。没有规定坐标须逐一选取。 -/
structure Linear (K I J : Type) [Field K] where
  run : (I → K) → J → K
  add : ∀ (u v : I → K) j, run (fun i => u i + v i) j = run u j + run v j
  scale : ∀ (a : K) (u : I → K) j, run (fun i => a * u i) j = a * run u j

variable {K I J : Type} [Field K]

theorem Linear.zero (f : Linear K I J) (j : J) : f.run (fun _ => 0) j = 0 := by
  simpa only [Semiring.zero_mul] using f.scale 0 (fun _ => 0) j

theorem Linear.right (f : Linear K I J) (a : K) (u : I → K) (j : J) :
    f.run (fun i => u i * a) j = f.run u j * a := by
  simp only [CommRing.mul_comm _ a, f.scale]

def Linear.identity : Linear K I I := ⟨id, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- 映射可联合处理本方全部坐标。 -/
def restrict (f g h : Linear K I J) (T : Tensor K I) : Tensor K J :=
  fun i j k => f.run (fun x => g.run (fun y => h.run (fun z => T x y z) k) j) i

def diagonal (K : Type) [Field K] (d : Nat) : Tensor K (Fin d) :=
  fun i j k => if i = j ∧ j = k then 1 else 0

inductive Axis where
  | x | y | z
  deriving DecidableEq

def Axis.coord (a : Axis) (i j k : I) : I :=
  match a with
  | .x => i
  | .y => j
  | .z => k

structure Slice (K I : Type) where
  axis : Axis
  vec : I → K
  mat : I → I → K

def Slice.entry (s : Slice K I) : Tensor K I := fun i j k =>
  s.vec (s.axis.coord i j k) * match s.axis with
    | .x => s.mat j k
    | .y => s.mat i k
    | .z => s.mat i j

def total : List (Slice K I) → Tensor K I
  | [] => fun _ _ _ => 0
  | s :: ss => fun i j k => s.entry i j k + total ss i j k

def Slice.image (f g h : Linear K I J) (s : Slice K I) : Slice K J :=
  match s.axis with
  | .x => ⟨.x, f.run s.vec, fun j k => g.run (fun y => h.run (s.mat y) k) j⟩
  | .y => ⟨.y, g.run s.vec, fun i k => f.run (fun x => h.run (s.mat x) k) i⟩
  | .z => ⟨.z, h.run s.vec, fun i j => f.run (fun x => g.run (s.mat x) j) i⟩

theorem Slice.image_entry (f g h : Linear K I J) (s : Slice K I) :
    (s.image f g h).entry = restrict f g h s.entry := by
  funext i j k
  obtain ⟨a, u, m⟩ := s
  cases a <;> simp only [image, entry, Axis.coord, restrict, Linear.scale, Linear.right]

/-- 每一项仍是原方向的一项。 -/
theorem restrict_total (f g h : Linear K I J) (ss : List (Slice K I)) :
    restrict f g h (total ss) = total (ss.map (Slice.image f g h)) := by
  induction ss with
  | nil =>
    funext i j k
    simp only [total, restrict, Linear.zero, List.map_nil]
  | cons s ss ih =>
    funext i j k
    simp only [List.map_cons, total, Slice.image_entry, ← ih, restrict, Linear.add]

/-- 主元取第 p 格。消去向量 u，保留其余各格的单位对角。 -/
def shear (u : I → K) (p : I) : Linear K I I where
  run v i := v i - (u i * (u p)⁻¹) * v p
  add := by intros; grind
  scale := by intros; grind

theorem shear_zero {u : I → K} {p : I} (hp : u p ≠ 0) (i : I) :
    (shear u p).run u i = 0 := by
  change u i - u i * (u p)⁻¹ * u p = 0
  rw [Semiring.mul_assoc, Field.inv_mul_cancel hp, Semiring.mul_one, AddCommGroup.sub_self]

def eliminate (s : Slice K I) (p : I) : Slice K I → Slice K I :=
  let e := shear s.vec p
  match s.axis with
  | .x => Slice.image e .identity .identity
  | .y => Slice.image .identity e .identity
  | .z => Slice.image .identity .identity e

theorem eliminate_head {s : Slice K I} {p : I} (hp : s.vec p ≠ 0) (i j k : I) :
    (eliminate s p s).entry i j k = 0 := by
  obtain ⟨a, u, m⟩ := s
  change u p ≠ 0 at hp
  cases a <;> simp only [eliminate, Slice.image, Slice.entry, Axis.coord, shear_zero hp,
    Semiring.zero_mul]

theorem eliminate_total (s : Slice K I) (p : I) (ss : List (Slice K I)) (i j k : I) :
    total (ss.map (eliminate s p)) i j k =
      total ss i j k - s.vec (s.axis.coord i j k) * (s.vec p)⁻¹ *
        (match s.axis with
        | .x => total ss p j k
        | .y => total ss i p k
        | .z => total ss i j p) := by
  obtain ⟨a, u, m⟩ := s
  cases a <;> simp only [eliminate, ← restrict_total, restrict, Linear.identity, shear,
    Axis.coord, id]

variable [DecidableEq I]

def OnBlock (l : List I) (T : Tensor K I) : Prop :=
  ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, T i j k = if i = j ∧ j = k then 1 else 0

/-- 三排共同删去主元下标。被减去的纤维在剩余方块上全为零。 -/
theorem block_after_elimination {s : Slice K I} {ss : List (Slice K I)} {l : List I}
    (nd : l.Nodup) (diag : OnBlock l (total (s :: ss)))
    {p : I} (mp : p ∈ l) (hp : s.vec p ≠ 0) :
    OnBlock (l.erase p) (total (ss.map (eliminate s p))) := by
  intro i mi j mj k mk
  have hi := List.mem_of_mem_erase mi
  have hj := List.mem_of_mem_erase mj
  have hk := List.mem_of_mem_erase mk
  have ni : i ≠ p := fun e => nd.not_mem_erase (e ▸ mi)
  have nj : j ≠ p := fun e => nd.not_mem_erase (e ▸ mj)
  have v := eliminate_total s p (s :: ss) i j k
  rw [List.map_cons, total] at v
  dsimp only at v
  rw [eliminate_head hp, AddCommMonoid.zero_add] at v
  rw [v, diag i hi j hj k hk]
  cases s.axis <;> simp [diag p mp j hj k hk, diag i hi p mp k hk, diag i hi j hj p mp,
    ni, nj, Ne.symm nj, Semiring.mul_zero, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero,
    AddCommMonoid.add_zero]

/-- 每消去一项至多删去一个对角位置。全零向量直接略去。 -/
theorem diagonal_block_bound {l : List I} (nd : l.Nodup) (ss : List (Slice K I))
    (diag : OnBlock l (total ss)) : l.length ≤ ss.length := by
  suffices ∀ n, ∀ (m : List I), m.Nodup → ∀ (ts : List (Slice K I)), ts.length = n →
      OnBlock m (total ts) → m.length ≤ n from this _ l nd ss rfl diag
  intro n
  induction n with
  | zero =>
    intro m _ ts len h
    have ez := List.eq_nil_of_length_eq_zero len
    subst ts
    cases m with
    | nil => exact Nat.le_refl _
    | cons p ps =>
      have hp : p ∈ p :: ps := .head _
      exact (Field.zero_ne_one (α := K) (by simpa [total] using h p hp p hp p hp)).elim
  | succ n ih =>
    intro m nodup ts len h
    cases ts with
    | nil => contradiction
    | cons s rest =>
      have nr : rest.length = n := Nat.succ.inj len
      by_cases pivot : ∃ p ∈ m, s.vec p ≠ 0
      · obtain ⟨p, mp, hp⟩ := pivot
        have cut := ih _ (nodup.erase p) (rest.map (eliminate s p))
          (by rw [List.length_map, nr]) (block_after_elimination nodup h mp hp)
        rw [List.length_erase_of_mem mp] at cut
        omega
      · have vanish (p : I) (mp : p ∈ m) : s.vec p = 0 :=
          Classical.byContradiction fun ne => pivot ⟨p, mp, ne⟩
        apply Nat.le_succ_of_le
        apply ih m nodup rest nr
        intro i mi j mj k mk
        have mem : s.axis.coord i j k ∈ m := by
          cases s.axis
          · exact mi
          · exact mj
          · exact mk
        simpa only [total, Slice.entry, vanish _ mem, Semiring.zero_mul, AddCommMonoid.zero_add]
          using h i mi j mj k mk

theorem diagonal_bound {d : Nat} (ss : List (Slice K (Fin d)))
    (diag : total ss = diagonal K d) : d ≤ ss.length := by
  have nd : (List.finRange d).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    have := congrArg Fin.val eq
    simp at this
    omega
  rw (occs := .pos [1]) [← List.length_finRange (n := d)]
  apply diagonal_block_bound nd ss
  rw [diag]
  exact fun _ _ _ _ _ _ => rfl

abbrev Factors (K I : Type) := (I → K) × (I → I → K)

/-- 将单独写出的三列因子合入同一表，不要求各列内向量线性无关。 -/
def threeRows (xs ys zs : List (Factors K I)) : List (Slice K I) :=
  xs.map (fun z => ⟨.x, z.1, z.2⟩) ++ ys.map (fun z => ⟨.y, z.1, z.2⟩) ++
    zs.map (fun z => ⟨.z, z.1, z.2⟩)

theorem three_rows_bound {d : Nat} (xs ys zs : List (Factors K (Fin d)))
    (diag : total (threeRows xs ys zs) = diagonal K d) :
    d ≤ xs.length + ys.length + zs.length := by
  simpa only [threeRows, List.length_append, List.length_map] using diagonal_bound _ diag

omit [DecidableEq I] in
theorem linear_bound {d : Nat} (ss : List (Slice K I))
    (f g h : Linear K I (Fin d)) (diag : restrict f g h (total ss) = diagonal K d) :
    d ≤ ss.length := by
  rw [restrict_total] at diag
  simpa only [List.length_map] using diagonal_bound _ diag

/-- 取出一排中的一个坐标切片。 -/
def layer (a : Axis) (p : I) (T : Tensor K I) : Slice K I :=
  ⟨a, fun i => if i = p then 1 else 0,
    match a with
    | .x => T p
    | .y => fun i k => T i p k
    | .z => fun i j => T i j p⟩

theorem layer_entry (a : Axis) (p : I) (T : Tensor K I) (i j k : I) :
    (layer a p T).entry i j k = if a.coord i j k = p then T i j k else 0 := by
  cases a <;> simp only [layer, Slice.entry, Axis.coord] <;>
    split <;> simp_all only [Semiring.one_mul, Semiring.zero_mul]

/-- 依表顺序取切片，已取过的点归零，以免多排重叠时重复相加。 -/
theorem covered_slices (ps : List (Axis × I)) (T : Tensor K I)
    (cover : ∀ i j k, T i j k ≠ 0 → ∃ a : Axis, (a, a.coord i j k) ∈ ps) :
    ∃ ss : List (Slice K I), ss.length = ps.length ∧ total ss = T := by
  induction ps generalizing T with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    funext i j k
    by_cases h : T i j k = 0
    · exact h.symm
    · obtain ⟨a, mem⟩ := cover _ _ _ h
      contradiction
  | cons e ps ih =>
    obtain ⟨a, p⟩ := e
    let R : Tensor K I := fun i j k => if a.coord i j k = p then 0 else T i j k
    have rem (i j k : I) (ne : R i j k ≠ 0) :
        ∃ b : Axis, (b, b.coord i j k) ∈ ps := by
      have miss : a.coord i j k ≠ p := by
        intro eq
        exact ne (if_pos eq)
      obtain ⟨b, mb⟩ := cover i j k (by simpa only [R, if_neg miss] using ne)
      rcases List.mem_cons.mp mb with eq|tail
      · obtain ⟨rfl, hcoord⟩ := Prod.mk.inj eq
        exact (miss hcoord).elim
      · exact ⟨b, tail⟩
    obtain ⟨ss, len, ok⟩ := ih R rem
    refine ⟨layer a p T :: ss, by simp [len], ?_⟩
    funext i j k
    simp only [total, ok, layer_entry, R]
    split <;> simp only [AddCommMonoid.zero_add, AddCommMonoid.add_zero]

/-- 支持集可由三排坐标表覆盖时，任意三方局部线性提取都受表长之和限制。 -/
theorem support_bound {d : Nat} {T : Tensor K I} (xs ys zs : List I)
    (cover : ∀ i j k, T i j k ≠ 0 → i ∈ xs ∨ j ∈ ys ∨ k ∈ zs)
    (f g h : Linear K I (Fin d)) (diag : restrict f g h T = diagonal K d) :
    d ≤ xs.length + ys.length + zs.length := by
  let ps := xs.map (fun i => (Axis.x, i)) ++ ys.map (fun i => (Axis.y, i)) ++
    zs.map (fun i => (Axis.z, i))
  have full (i j k : I) (ne : T i j k ≠ 0) :
      ∃ a : Axis, (a, a.coord i j k) ∈ ps := by
    rcases cover _ _ _ ne with mi|mj|mk
    · exact ⟨.x, by simp [ps, Axis.coord, mi]⟩
    · exact ⟨.y, by simp [ps, Axis.coord, mj]⟩
    · exact ⟨.z, by simp [ps, Axis.coord, mk]⟩
  obtain ⟨ss, len, ok⟩ := covered_slices ps T full
  rw [← ok] at diag
  simpa only [len, ps, List.length_append, List.length_map] using linear_bound ss f g h diag

/-- 只检验单列。none 表这一整份未见，some a 表一份非空记录。 -/
def single (K I : Type) [Field K] [DecidableEq I] : Tensor K (Option I)
  | none, some a, some b
  | some a, none, some b
  | some a, some b, none => if a = b then 1 else 0
  | _, _, _ => 0

def Extracts (T : Tensor K I) (d : Nat) :=
  ∃ f g h : Linear K I (Fin d), restrict f g h T = diagonal K d

theorem single_bound {d : Nat} (existsMap : Extracts (single K I) d) : d ≤ 3 := by
  obtain ⟨f, g, h, he⟩ := existsMap
  refine support_bound [none] [none] [none] ?_ f g h he
  intro i j k nonzero
  cases i <;> cases j <;> cases k <;> simp_all [single]

def select (u v w : I) : Linear K I (Fin 3) where
  run a i := match i with
    | 0 => a u
    | 1 => a v
    | 2 => a w
  add := by intro a b i; match i with | 0 | 1 | 2 => rfl
  scale := by intro a b i; match i with | 0 | 1 | 2 => rfl

/-- 三种不同记录即可取等。三方选择分别为 (空,b,c)、(a,空,c)、(a,b,空)。 -/
theorem single_attained (K : Type) [Field K] {a b c : I}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Extracts (single K I) 3 := by
  refine ⟨select none (some b) (some c), select (some a) none (some c),
    select (some a) (some b) none, ?_⟩
  funext i j k
  have trich (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases trich i with rfl|rfl|rfl <;> rcases trich j with rfl|rfl|rfl <;>
    rcases trich k with rfl|rfl|rfl <;>
    simp [restrict, select, single, diagonal, ab, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc]

/-- 每种单方对其余两方的矩阵展开都包含覆盖全体行的单位子矩阵。 -/
def FullCuts (T : Tensor K I) : Prop :=
  ∀ r : I, ∃ j k : I, ∀ i : I, let v : K := if i = r then 1 else 0
    T i j k = v ∧ T j i k = v ∧ T j k i = v

theorem single_cuts (K : Type) [Field K] (a : I) : FullCuts (single K I) := by
  intro r
  cases r with
  | none =>
    refine ⟨some a, some a, ?_⟩
    intro i
    cases i <;> simp [single]
  | some b =>
    refine ⟨none, some b, ?_⟩
    intro i
    cases i <;> simp [single, eq_comm]

theorem diagonal_cuts (K : Type) [Field K] (d : Nat) : FullCuts (diagonal K d) := by
  intro r
  exact ⟨r, r, fun i => by simp [diagonal, eq_comm]⟩

/-- 空记录单列，余下记录以编号表示。用现成有理数域见证取等和严格缺口。 -/
theorem record_gap :
    FullCuts (single Rat (Fin 28410835859)) ∧ FullCuts (diagonal Rat 28410835860) ∧
    Extracts (single Rat (Fin 28410835859)) 3 ∧
    ¬ Extracts (single Rat (Fin 28410835859)) 28410835860 ∧
    Extracts (diagonal Rat 28410835860) 28410835860 := by
  refine ⟨single_cuts Rat 0, diagonal_cuts Rat _,
    single_attained Rat (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide),
    ?_, .identity, .identity, .identity, rfl⟩
  intro e
  have := single_bound e
  omega

end MedicalHarness.Unified.SliceBound
