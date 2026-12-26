import Std

/-! 只恢复给定口径下已记载的联合取值，不把缺记解释为否定。
方法取自共享指标的分拆问题；关系运算使用存在和合取。 -/
namespace MedicalHarness.Unified.RecipeFactors

section Windows
variable {X I V : Type}

def Same (view : I → X → V) (r t : X → Prop) :=
  ∀ i v, (∃ x, r x ∧ view i x = v) ↔ ∃ x, t x ∧ view i x = v

def Join (view : I → X → V) (r : X → Prop) (y : X) :=
  ∀ i, ∃ x, r x ∧ view i x = view i y

/-- 连接不多造一行且每行至少有一个独占读数，方能从投影本身唯一恢复原关系。 -/
theorem unique_iff (view : I → X → V) (r : X → Prop) :
    (∀ t, Same view r t → r = t) ↔
    (∀ x, Join view r x → r x) ∧
    (∀ x, r x → ∃ i, ∀ y, r y → view i y = view i x → y = x) := by
  constructor
  · intro unique
    constructor
    · have e : r = Join view r := by
        apply unique
        intro i v
        exact ⟨fun ⟨x,h,e⟩ => ⟨x,fun _ => ⟨x,h,rfl⟩,e⟩,fun ⟨x,h,e⟩ => e ▸ h i⟩
      exact fun x h => (congrFun e x).mpr h
    · intro x hx
      apply Classical.byContradiction
      intro absent
      have e : r = fun y => r y ∧ y ≠ x := by
        apply unique
        intro i v
        constructor
        · rintro ⟨y,hy,rfl⟩
          by_cases same : y = x
          · subst y
            exact Classical.byContradiction fun bad =>
              absent ⟨i,fun z hz eq => Classical.byContradiction fun diff =>
                bad ⟨z,⟨hz,diff⟩,eq⟩⟩
          · exact ⟨y,⟨hy,same⟩,rfl⟩
        · exact fun ⟨y,h,f⟩ => ⟨y,h.1,f⟩
      exact ((congrFun e x).mp hx).2 rfl
  · rintro ⟨closed,necessary⟩ t same
    have sub : ∀ x, t x → r x := fun x h => closed x fun i =>
      (same i _).mpr ⟨x,h,rfl⟩
    funext x
    apply propext
    refine ⟨fun hx => ?_,sub x⟩
    obtain ⟨i,hi⟩ := necessary x hx
    obtain ⟨y,hy,eq⟩ := (same i _).mp ⟨x,hx,rfl⟩
    exact hi y (sub y hy) eq ▸ hy
end Windows

/-- 每个坐标独立编码，未记的值也保留。 -/
abbrev Row := Nat × Nat × Nat
def coord (i : Nat) (x : Row) := if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2
def mix (i : Nat) (x y : Row) : Row :=
  if i = 0 then (x.1,y.2.1,y.2.2) else if i = 1 then (y.1,x.2.1,y.2.2)
  else (y.1,y.2.1,x.2.2)

def Closed (cuts : List Nat) (block : Row → Prop) :=
  ∀ i ∈ cuts, ∀ x y, block x → block y → block (mix i x y)

/-- 三个方向同时允许交换，当且仅当给定这一共同标记后三侧独立取值。 -/
theorem closed_iff (p : Row → Prop) :
    Closed [0,1,2] p ↔ ∃ a b c : Nat → Prop, ∀ x y z, p (x,y,z) ↔ a x ∧ b y ∧ c z := by
  constructor
  · intro h
    refine ⟨fun x => ∃ y z, p (x,y,z),fun y => ∃ x z, p (x,y,z),
      fun z => ∃ x y, p (x,y,z),fun x y z => ?_⟩
    constructor
    · exact fun u => ⟨⟨y,z,u⟩,⟨x,z,u⟩,⟨x,y,u⟩⟩
    · rintro ⟨⟨_,_,hx⟩,⟨_,_,hy⟩,⟨_,_,hz⟩⟩
      exact h 0 (by decide) _ _ hx (h 1 (by decide) _ _ hy hz)
  · rintro ⟨a,b,c,h⟩ i hi ⟨x,y,z⟩ ⟨u,v,w⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [mix,h] <;> grind

def Factors (rows : List Row) (cuts : List Nat) (k : Nat) :=
  ∃ blocks : List (Row → Prop), blocks.length ≤ k ∧
    (∀ p ∈ blocks, Closed cuts p) ∧ (∀ r, r ∈ rows ↔ ∃ p ∈ blocks, p r)

/-- 任意两个见证若共享标记，至少会产生一条表外记录。 -/
def Separate (rows : List Row) (cuts : List Nat) (x y : Row) :=
  ∃ i ∈ cuts, mix i x y ∉ rows ∨ mix i y x ∉ rows

instance (rows : List Row) (cuts : List Nat) (x y : Row) : Decidable (Separate rows cuts x y) := by
  unfold Separate
  infer_instance

theorem lower_bound (rows : List Row) (cuts : List Nat) (k : Nat) (test : List Row)
    (inside : ∀ r ∈ test, r ∈ rows) (apart : test.Pairwise (Separate rows cuts))
    (h : Factors rows cuts k) : test.length ≤ k := by
  obtain ⟨cells,small,closed,agree⟩ := h
  have covered : ∀ r ∈ test, ∃ p ∈ cells, p r := fun r hr => (agree r).mp (inside r hr)
  have valid : ∀ p ∈ cells, (Closed cuts p ∧ ∀ r, p r → r ∈ rows) :=
    fun p hp => ⟨closed p hp,fun r v => (agree r).mpr ⟨p,hp,v⟩⟩
  apply Nat.le_trans _ small
  clear inside small closed agree
  induction test generalizing cells with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨p,hp,v⟩ := covered a (by simp)
    obtain ⟨l,s,rfl⟩ := List.append_of_mem hp
    obtain ⟨cp,ok⟩ := valid p hp
    obtain ⟨diff,rest⟩ := List.pairwise_cons.mp apart
    have keep : ∀ q ∈ l ++ s, q ∈ l ++ p :: s := by simp; grind
    have sub : ∀ r ∈ tail, ∃ q ∈ l ++ s, q r := by
      intro r hr
      obtain ⟨q,hq,w⟩ := covered r (by simp [hr])
      have ne : q ≠ p := by
        rintro rfl
        obtain ⟨i,hi,bad⟩ := diff _ hr
        exact bad.elim (fun f => f (ok _ (cp i hi _ _ v w))) (fun f => f (ok _ (cp i hi _ _ w v)))
      exact ⟨q,by simp at hq ⊢; grind,w⟩
    have b := ih rest (l ++ s) sub (fun q hq => valid q (keep q hq))
    simp only [List.length_cons,List.length_append] at b ⊢
    omega

/-- 单次切分可直接用被分离坐标的取值作标记。 -/
theorem split_upper (rows : List Row) (i k : Nat) (ok : ∀ r ∈ rows, coord i r < k) :
    Factors rows [i] k := by
  let part := fun j r => r ∈ rows ∧ coord i r = j
  refine ⟨(List.range k).map part, by simp,?_,?_⟩
  · intro p hp t ht x y hx hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    obtain rfl := List.mem_singleton.mp ht
    have e := hx.2.trans hy.2.symm
    have same : mix t x y = y := by
      unfold mix coord at *
      split <;> simp_all <;> split <;> simp_all
    rw [same]
    exact hy
  · intro r
    constructor
    · exact fun hr => ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr (ok r hr),rfl⟩,hr,rfl⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      exact h.1

abbrev Box := List Nat × List Nat × List Nat
def withinBox (b : Box) (r : Row) := r.1 ∈ b.1 ∧ r.2.1 ∈ b.2.1 ∧ r.2.2 ∈ b.2.2

instance (b : Box) (r : Row) : Decidable (withinBox b r) := by
  unfold withinBox
  infer_instance

theorem boxes_upper (rows : List Row) (bs : List Box)
    (covers : ∀ r ∈ rows, ∃ b ∈ bs, withinBox b r)
    (sound : ∀ b ∈ bs, ∀ x ∈ b.1, ∀ y ∈ b.2.1, ∀ z ∈ b.2.2, (x,y,z) ∈ rows) :
    Factors rows [0,1,2] bs.length := by
  refine ⟨bs.map withinBox,by simp,?_,?_⟩
  · intro p hp
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    exact (closed_iff _).mpr ⟨(· ∈ b.1),(· ∈ b.2.1),(· ∈ b.2.2),fun _ _ _ => Iff.rfl⟩
  · intro r
    constructor
    · intro h
      obtain ⟨b,hb,v⟩ := covers r h
      exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,v⟩
    · rintro ⟨p,hp,v⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      exact sound b hb _ v.1 _ v.2.1 _ v.2.2

-- 本草证书起
def recorded : List Row := [(0,0,0),(0,6,0),(1,2,1),(1,2,2),(1,4,1),(1,4,2),(1,5,1),(1,5,2),(1,6,1),(1,6,2),(1,7,1),(1,7,2),(2,7,2),(3,2,1),(3,2,2),(3,4,1),(3,5,1),(3,6,1),(3,7,1),(3,7,2),(4,4,1),(5,2,1),(5,2,2),(5,4,1),(5,4,2),(5,5,1),(5,5,2),(5,6,1),(5,7,1),(5,7,2),(6,2,1),(7,1,2),(7,2,1),(7,2,2),(7,4,1),(7,4,2),(7,5,0),(7,5,1),(7,5,2),(7,6,0),(7,6,1),(7,6,2),(7,7,0),(7,7,1),(7,7,2),(8,2,1),(8,2,2),(8,3,1),(8,4,1),(8,5,1),(8,7,1),(8,7,2)]
def cover : List Box := [([0],[0,6],[0]),([1,7],[2,4,5,6,7],[1,2]),([1,2,3,5,7,8],[7],[2]),([1,3,5,7,8],[2,7],[1,2]),([1,3,5,7],[2,4,5,6,7],[1]),([1,3,4,5,7,8],[4],[1]),([1,5,7],[2,4,5,7],[1,2]),([1,3,5,6,7,8],[2],[1]),([7],[1,2,4,5,6,7],[2]),([7],[5,6,7],[0,1,2]),([8],[2,3,4,5,7],[1])]
def pack0 : List Row := [(0,0,0),(8,3,1),(4,4,1),(6,2,1),(2,7,2),(7,1,2),(7,5,0),(1,6,2),(3,2,2),(5,4,2),(3,5,1)]
def pack1 : List Row := [(0,0,0),(6,2,1),(8,3,1),(4,4,1),(2,7,2),(7,1,2),(1,6,2),(5,4,2),(3,2,2)]
def pack2 : List Row := [(0,0,0),(8,3,1),(7,1,2),(4,4,1),(6,2,1),(2,7,2),(5,5,2),(1,6,1)]
def pack3 : List Row := [(0,0,0),(2,7,2),(1,2,1)]
-- 本草证书止

def Minimum (rows : List Row) (cuts : List Nat) (n : Nat) :=
  Factors rows cuts n ∧ ∀ k, Factors rows cuts k → n ≤ k

set_option maxHeartbeats 5000000 in
theorem cuts :
    Minimum recorded [0] 9 ∧ Minimum recorded [1] 8 ∧ Minimum recorded [2] 3 := by
  exact ⟨⟨split_upper _ _ _ (by decide),fun k => lower_bound _ _ k pack1 (by decide) (by decide)⟩,
    ⟨split_upper _ _ _ (by decide),fun k => lower_bound _ _ k pack2 (by decide) (by decide)⟩,
    ⟨split_upper _ _ _ (by decide),fun k => lower_bound _ _ k pack3 (by decide) (by decide)⟩⟩

set_option maxHeartbeats 5000000 in
theorem simultaneous : Minimum recorded [0,1,2] 11 :=
  ⟨boxes_upper _ cover (by decide) (by decide),
    fun k => lower_bound _ _ k pack0 (by decide) (by decide)⟩

/-- 甘平无毒、辛平有毒、甘温有毒分别支撑两项，不能恢复甘平有毒。 -/
theorem crossed :
    (3,4,1) ∈ recorded ∧ (7,4,2) ∈ recorded ∧ (3,7,2) ∈ recorded ∧
    (3,4,2) ∉ recorded := by decide

/-- 在完整三项关系上，任何仅有九个共享标记的同时分拆都失败。
    对每一个单独切分却都可以用不超过九个标记。 -/
theorem gap :
    Factors recorded [0] 9 ∧ Factors recorded [1] 9 ∧ Factors recorded [2] 9 ∧
    ¬Factors recorded [0,1,2] 9 := by
  refine ⟨cuts.1.1,?_,?_,fun h => (by decide : ¬11 ≤ 9) (simultaneous.2 _ h)⟩
  · obtain ⟨blocks,le,h⟩ := cuts.2.1.1
    exact ⟨blocks,by omega,h⟩
  · obtain ⟨blocks,le,h⟩ := cuts.2.2.1
    exact ⟨blocks,by omega,h⟩

end MedicalHarness.Unified.RecipeFactors
