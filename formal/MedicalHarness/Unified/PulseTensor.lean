import MedicalHarness.Unified.Core

/-! 三处各自接受一个共同取值，局部判断只读本处的坐标和这个值。
    以下运算只问给定元组是否可实现，不允许用负系数消去多余的元组。 -/
namespace MedicalHarness.Unified.PulseTensor

variable {X Y Z H J K : Type}

/-- 共同取值 H 上的三个局部关系。 -/
structure Local (X Y Z H : Type) where
  left : H → X → Prop
  middle : H → Y → Prop
  right : H → Z → Prop

def Generates (r : X → Y → Z → Prop) (u : Local X Y Z H) :=
  ∀ x y z, r x y z ↔ ∃ h, u.left h x ∧ u.middle h y ∧ u.right h z

def Copies (r : X → Y → Z → Prop) (K : Type) (x : K → X) (y : K → Y) (z : K → Z) :=
  ∀ j, r (x j) (y j) (z j)

/-- 固定三个输入序列后，逐行选择同一个共同值就够。合用处置的情形还须
    在这些输入上核对处置相同，不能让三个位置各挑一列。 -/
theorem rows {r : X → Y → Z → Prop} {u : Local X Y Z H}
    (ok : Generates r u) (x : K → X) (y : K → Y) (z : K → Z) :
    Copies r K x y z ↔ ∃ h : K → H, (∀ j, u.left (h j) (x j)) ∧
      (∀ j, u.middle (h j) (y j)) ∧ ∀ j, u.right (h j) (z j) := by
  unfold Generates at ok
  unfold Copies
  simp only [ok]
  rw [← Core.fixed]
  simp only [forall_and]

theorem combine {r : X → Y → Z → Prop} {u : Local X Y Z H}
    (ok : Generates r u) (K : Type) :
    ∃ v : Local (K → X) (K → Y) (K → Z) (K → H), Generates (Copies r K) v := by
  exact ⟨⟨fun h x => ∀ j, u.left (h j) (x j),fun h y => ∀ j, u.middle (h j) (y j),
    fun h z => ∀ j, u.right (h j) (z j)⟩,rows ok⟩

/-- 同码时每一份的全部混拼均可行。若这迫使两行相同，共同值就能区分
    任意见证序列。还保留每条序列用这个码同时读出的三项证据。 -/
theorem shared_rows {r : X → Y → Z → Prop} (x : J → X) (y : J → Y) (z : J → Z)
    (live : ∀ i, r (x i) (y i) (z i))
    (blocked : ∀ i j, (∀ a b c, (a = i ∨ a = j) → (b = i ∨ b = j) →
      (c = i ∨ c = j) → r (x a) (y b) (z c)) → i = j)
    (v : Local (K → X) (K → Y) (K → Z) H) (ok : Generates (Copies r K) v) :
    ∃ code : (K → J) → H, Function.Injective code ∧ ∀ i,
      v.left (code i) (x ∘ i) ∧ v.middle (code i) (y ∘ i) ∧ v.right (code i) (z ∘ i) := by
  let R (i : K → J) h := v.left h (x ∘ i) ∧ v.middle h (y ∘ i) ∧ v.right h (z ∘ i)
  apply Core.matching R (fun i => (ok _ _ _).mp (fun k => live (i k)))
  intro i j h hi hj
  funext k
  apply blocked
  have pick (u : J) (hu : u = i k ∨ u = j k) : ∃ s, R s h ∧ u = s k :=
    hu.elim (fun p => ⟨i,hi,p⟩) (fun p => ⟨j,hj,p⟩)
  intro a b c ha hb hc
  obtain ⟨p,hp,rfl⟩ := pick a ha
  obtain ⟨q,hq,rfl⟩ := pick b hb
  obtain ⟨s,hs,rfl⟩ := pick c hc
  exact (ok _ _ _).mpr ⟨h,hp.1,hq.2.1,hs.2.2⟩ k

/-- 同一个值产生的元组可自由互换任一处。找出两两不能互换的一批指定点，
    可对联合处理任意份数的编码器直接给出单射下界。 -/
theorem lower {r : X → Y → Z → Prop} (a : J → X) (b : J → Y) (c : J → Z)
    (inR : ∀ j, r (a j) (b j) (c j))
    (separate : ∀ j l, r (a j) (b l) (c l) → r (a l) (b j) (c j) →
      r (a j) (b j) (c l) → r (a l) (b l) (c j) → j = l)
    (v : Local (K → X) (K → Y) (K → Z) H) (ok : Generates (Copies r K) v) :
    ∃ code : (K → J) → H, ∀ i j, code i = code j → i = j := by
  obtain ⟨code,inj,_⟩ := shared_rows a b c inR (fun i j h => separate i j
    (h _ _ _ (.inl rfl) (.inr rfl) (.inr rfl)) (h _ _ _ (.inr rfl) (.inl rfl) (.inl rfl))
    (h _ _ _ (.inl rfl) (.inl rfl) (.inr rfl)) (h _ _ _ (.inr rfl) (.inr rfl) (.inl rfl))) v ok
  exact ⟨code,fun _ _ e => inj e⟩

-- 左列按 A、B、C，中列按 F、N、T。第三列按 D、E、I、P、X。
abbrev Triple := Bool × Bool × Bool
abbrev Outcome := Bool × Bool × Bool × Bool × Bool

/-- 两个方向单独控制，逆推只在已选正向的情况下生效。 -/
structure Mode where
  splitB : Bool
  splitC : Bool
  inverseB : Bool
  inverseC : Bool
  original : Bool
  showScope : Bool

def qualifies (split inv name : Bool) (pair : Prop) :=
  split → (name → pair) ∧ (inv → pair → name)

/-- 不向第三处报告 D、E 时，把这两个输出位置固定为占位零。 -/
def decision (m : Mode) (a e : Bool) (z : Outcome) :=
  z.1 = (m.showScope && a) ∧ z.2.1 = (m.showScope && e) ∧
  (z.2.2.2.2 → ¬z.2.2.2.1) ∧
  ((a ∨ e) → z.2.2.1 ∧ (m.original → z.2.2.2.1))

def pulse (m : Mode) (x y : Triple) (z : Outcome) :=
  (x.1 → y.1) ∧
  qualifies m.splitB m.inverseB x.2.1 (y.1 ∧ y.2.1) ∧
  qualifies m.splitC m.inverseC x.2.2 (y.1 ∧ y.2.2) ∧
  decision m x.1 (y.1 && y.2.1) z

def valid (m : Mode) (h : Triple) :=
  (h.2.2 → m.splitC) ∧ (h.2.1 → m.showScope ∨ (m.splitB ∧ ¬h.1))

abbrev Tag (m : Mode) := Subtype (valid m)

def names (m : Mode) (h x : Triple) :=
  (m.splitC → x.2.2 = h.2.2) ∧
  (m.showScope → x.1 = h.1 ∧ qualifies m.splitB m.inverseB x.2.1 h.2.1) ∧
  (¬m.showScope → (x.1 → h.1 ∨ h.2.1) ∧ (m.splitB → x.2.1 = h.2.1))

def features (m : Mode) (h y : Triple) :=
  qualifies m.splitC m.inverseC h.2.2 (y.1 ∧ y.2.2) ∧
  ((h.1 ∨ h.2.1) → y.1) ∧
  (m.showScope → h.2.1 = (y.1 && y.2.1)) ∧
  (¬m.showScope → (h.2.1 → y.2.1) ∧ ((y.1 ∧ y.2.1) → h.1 ∨ h.2.1) ∧
    (m.splitB → m.inverseB → (y.1 ∧ y.2.1) → h.2.1))

def decoder (m : Mode) : Local Triple Triple Outcome (Tag m) :=
  ⟨fun h => names m h.val,fun h => features m h.val,
    fun h => decision m h.val.1 h.val.2.1⟩

def select (m : Mode) (x y : Triple) : Triple :=
  if m.showScope then (x.1,y.1 && y.2.1,m.splitC && x.2.2)
  else if m.splitB && x.2.1 then (false,true,m.splitC && x.2.2)
  else (x.1 || (y.1 && y.2.1),false,m.splitC && x.2.2)

theorem decode (m : Mode) : Generates (pulse m) (decoder m) := by
  intro x y z
  constructor
  · intro ok
    have v : valid m (select m x y) := by
      simp [valid, select]
      split <;> grind
    refine ⟨⟨select m x y,v⟩,?_⟩
    cases hs : m.showScope <;> by_cases hb : m.splitB = true ∧ x.2.1 = true <;>
      simp [decoder, names, features, select, decision, pulse, qualifies, hs,hb] at ok ⊢ <;>
      grind (splits := 20)
  · rintro ⟨⟨h,v⟩,a,b,c⟩
    cases hs : m.showScope <;>
      simp [decoder, names, features, valid, decision, pulse, qualifies, hs] at v a b c ⊢ <;>
      grind (splits := 22)


def sampleFeatures (h : Triple) : Triple :=
  (h.1 || h.2.1 || h.2.2, h.2.1, h.2.2)

def sampleResult (m : Mode) (h : Triple) : Outcome :=
  (m.showScope && h.1, m.showScope && h.2.1, h.1 || h.2.1, h.1 || h.2.1, false)

theorem sample_in (m : Mode) (h : Tag m) :
    pulse m h.val (sampleFeatures h.val) (sampleResult m h.val) := by
  simp [pulse, sampleFeatures, sampleResult, qualifies, decision]
  grind (splits := 20)

theorem sample_separation (m : Mode) (i j : Tag m)
    (a : pulse m i.val (sampleFeatures j.val) (sampleResult m j.val))
    (b : pulse m j.val (sampleFeatures i.val) (sampleResult m i.val))
    (c : pulse m i.val (sampleFeatures i.val) (sampleResult m j.val))
    (d : pulse m j.val (sampleFeatures j.val) (sampleResult m i.val)) : i = j := by
  have u := i.property
  have v := j.property
  apply Subtype.ext
  have eq (p q : Bool) (l : p → q) (r : q → p) : p = q := by
    cases p <;> cases q <;> simp_all only [Bool.false_eq_true, imp_false, not_true_eq_false] <;> grind
  have hc : i.val.2.2 = j.val.2.2 := eq _ _
    (fun h => ((a.2.2.1 (u.1 h)).1 h).2) (fun h => ((b.2.2.1 (v.1 h)).1 h).2)
  have ha := c.2.2.2
  have hb := d.2.2.2
  cases hs : m.showScope
  · have bij : i.val.2.1 = j.val.2.1 := by
      apply eq
      · intro hi
        have h : m.splitB := (u.2 hi).resolve_left (by simp [hs]) |>.1
        exact ((a.2.1 h).1 hi).2
      · intro hj
        have h : m.splitB := (v.2 hj).resolve_left (by simp [hs]) |>.1
        exact ((b.2.1 h).1 hj).2
    apply Prod.ext _ (Prod.ext bij hc)
    have ij := ha.2.2.2
    have ji := hb.2.2.2
    simp [sampleResult,sampleFeatures,valid,hs] at ij ji u v
    apply eq <;> grind
  · have aeq := ha.1
    have beq := ha.2.1
    simp [sampleResult,sampleFeatures,hs] at aeq beq
    apply Prod.ext aeq.symm
    exact Prod.ext (eq _ _ (by grind) (by grind)) hc

/-- 给定任意份数的索引 K。允许每一处联合处理自己的全部份数。
    候选隐藏值域只要够放下所有逐份标签就充分，少一个也不行。 -/
theorem optimal (m : Mode) (K H : Type) :
    (∃ v : Local (K → Triple) (K → Triple) (K → Outcome) H,
      Generates (Copies (pulse m) K) v) ↔
    ∃ code : (K → Tag m) → H, ∀ i j, code i = code j → i = j := by
  constructor
  · rintro ⟨v,ok⟩
    exact lower (fun i => i.val) (fun i => sampleFeatures i.val)
      (fun i => sampleResult m i.val) (sample_in m) (sample_separation m) v ok
  · rintro ⟨code,inj⟩
    obtain ⟨v,ok⟩ := combine (decode m) K
    refine ⟨⟨fun h x => ∃ i, code i = h ∧ v.left i x,
      fun h y => ∃ i, code i = h ∧ v.middle i y,
      fun h z => ∃ i, code i = h ∧ v.right i z⟩,?_⟩
    intro x y z
    rw [ok]
    constructor
    · exact fun ⟨i,a,b,c⟩ => ⟨code i,⟨i,rfl,a⟩,⟨i,rfl,b⟩,i,rfl,c⟩
    · rintro ⟨_,⟨i,rfl,a⟩,⟨j,b,k⟩,l,c,t⟩
      exact ⟨i,a,inj j i b ▸ k,inj l i c ▸ t⟩

end MedicalHarness.Unified.PulseTensor
