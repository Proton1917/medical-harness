import MedicalHarness.Unified.Projection

/-! 同一诊次。正、反证据各占一列，两者均未给也有意义。先比较模型容许的
    所有取值，再比较外给资料本身能推出的归类。模型补入的答案不可充当输入。 -/
namespace MedicalHarness.Unified.LabelOrder

open Projection Global.Joint

variable {A I V : Type}

/-- 两个单列模型的并能否实现联合取值。只要没有一行必须从两边各拿
不同的前件才能触发，就不会因并集新添义务。允许真析取、空后件和相斥行。 -/
theorem union_model {s : System A} {x y : A → Prop}
    (left : models s x) (right : models s y)
    (split : ∀ c, s c → ∀ a b, c a false → c b false → x a → y b →
      y a ∨ x b) : models s (fun a => x a ∨ y a) := by
  intro c hc
  obtain ⟨a,u,ca,hx⟩ := left c hc
  obtain ⟨b,v,cb,hy⟩ := right c hc
  cases u
  · cases v
    · have na : ¬x a := fun h => Bool.noConfusion (hx.mp h)
      have nb : ¬y b := fun h => Bool.noConfusion (hy.mp h)
      by_cases e : y a
      · have missing : ¬x b := fun z => (split c hc b a cb ca z e).elim nb na
        exact ⟨b,false,cb,by simp [nb,missing]⟩
      · exact ⟨a,false,ca,by simp [na,e]⟩
    · exact ⟨b,true,cb,iff_of_true (.inr (hy.mpr rfl)) rfl⟩
  · exact ⟨a,true,ca,iff_of_true (.inl (hx.mpr rfl)) rfl⟩

/-- 对于不可见的项，给出反向补全。只有在完整记录上比较原子的正反两位。 -/
theorem extend_answers (s : System A) (hidden : List A)
    (see : I → A) (kept : ∀ i, see i ∉ hidden) (values : I → Prop) :
    (∃ m, models s m ∧ ∀ i, m (see i) ↔ values i) ↔
    (∃ m, models (project s hidden) m ∧ ∀ i, m (see i) ↔ values i) := by
  constructor
  · rintro ⟨m,h,e⟩
    refine ⟨m,?_,e⟩
    clear kept
    induction hidden generalizing s with
    | nil => exact h
    | cons a xs ih => exact ih _ (forward a s m h)
  · rintro ⟨m,h,e⟩
    obtain ⟨ok,keep⟩ := construction s hidden m h
    exact ⟨_,ok,fun i => (keep _ (kept i)).trans (e i)⟩

/-- 其余各列，包括负证据和隐量，完全相同而本列取值不同。 -/
def Switch (good : (I → V) → Prop) (i : I) :=
  ∃ u v, good u ∧ good v ∧ u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j

/-- 有独立变化见证的原列，不可能由任何漏掉它的原列组恢复。
    反向只需读取本列。该判据不限制另行编码所占的位数。 -/
theorem recover_iff {good : (I → V) → Prop} (read : I → Prop)
    (i : I) (change : Switch good i) :
    (∀ u v, good u → good v → (∀ j, read j → u j = v j) → u i = v i) ↔ read i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro missing
    obtain ⟨u,v,hu,hv,ne,same⟩ := change
    exact ne (h u v hu hv fun j hj => same j fun e => missing (e ▸ hj))
  · exact fun h _ _ _ _ eq => eq i h

/-- 相同的正外延不能保证明否或未记也可互换。与全表中两项见肝病对应。 -/
theorem positive_only :
    (∀ a b : Prop, (a → b) → (b → a) → (a ↔ b)) ∧
    (∃ a b na nb : Prop, (a ↔ b) ∧ ¬(a ∧ na) ∧ ¬(b ∧ nb) ∧ na ∧ ¬nb) := by
  exact ⟨fun _ _ h k => ⟨h,k⟩,
    False,False,True,False,Iff.rfl,fun h => h.1,fun h => h.1,trivial,id⟩

/-- 允许的所有联合投影都能单独解释。 -/
def Local (good : (I → V) → Prop) (allowed : (I → Prop) → Prop) (v : I → V) :=
  ∀ part, allowed part → ∃ w, good w ∧ ∀ i, part i → w i = v i

/-- 每一条局部约束由一个允许投影决定时，全部投影足以恢复完整关系。 -/
theorem local_exact {C : Type} (good : (I → V) → Prop) (allowed : (I → Prop) → Prop)
    (test : C → (I → V) → Prop) (basis : ∀ v, good v ↔ ∀ c, test c v)
    (cover : ∀ c, ∃ part, allowed part ∧
      ∀ u v, (∀ i, part i → u i = v i) → test c u → test c v) (v : I → V) :
    Local good allowed v ↔ good v := by
  constructor
  · intro h
    apply (basis v).mpr
    intro c
    obtain ⟨p,hp,f⟩ := cover c
    obtain ⟨w,hw,e⟩ := h p hp
    exact f w v e ((basis w).mp hw c)
  · exact fun h _ _ => ⟨v,h,fun _ _ => rfl⟩

/-- 若一份坏表只要单改指定组中任一列便可修复，则所有漏掉组内至少一列的
    投影合起来仍然不足。每次修复可保留组外的全部取值。 -/
theorem missing_one {good : (I → V) → Prop} {v : I → V} (bad : ¬good v)
    (block : I → Prop) (allowed : (I → Prop) → Prop)
    (small : ∀ p, allowed p → ∃ i, block i ∧ ¬p i)
    (change : ∀ i, block i → ∃ w, good w ∧ ∀ j, j ≠ i → w j = v j) :
    Local good allowed v ∧ ¬good v := by
  refine ⟨?_,bad⟩
  intro p h
  obtain ⟨i,b,n⟩ := small p h
  obtain ⟨w,a,e⟩ := change i b
  exact ⟨w,a,fun j hj => e j fun k => n (k ▸ hj)⟩

/-! 从输入推得的结论。每个支持集是一组原表外给项，可以包含明否。 -/
abbrev Facts (A : Type) := A → Prop
def Sub (s t : Facts A) := ∀ a, s a → t a
def Join (s t : Facts A) : Facts A := fun a => s a ∨ t a

structure Support (valid : Facts A → Prop) (result : I → Facts A → Prop) where
  keys : I → Facts A → Prop
  viable : ∀ i s, keys i s → valid s
  explains : ∀ i t, valid t → (result i t ↔ ∃ s, keys i s ∧ Sub s t)

variable {valid : Facts A → Prop} {result : I → Facts A → Prop}

theorem inclusion_iff (d : Support valid result) (i j : I) :
    (∀ t, valid t → result i t → result j t) ↔
    ∀ s, d.keys i s → ∃ r, d.keys j r ∧ Sub r s := by
  constructor
  · intro le s hs
    have v := d.viable i s hs
    exact (d.explains j s v).mp (le s v ((d.explains i s v).mpr ⟨s,hs,fun _ => id⟩))
  · intro h t ht hi
    obtain ⟨s,hs,e⟩ := (d.explains i t ht).mp hi
    obtain ⟨r,hr,f⟩ := h s hs
    exact (d.explains j t ht).mpr ⟨r,hr,fun a ha => e a (f a ha)⟩

theorem coexist_iff (d : Support valid result) (down : ∀ u v, valid v → Sub u v → valid u)
    (i j : I) :
    (∃ t, valid t ∧ result i t ∧ result j t) ↔
    ∃ s r, d.keys i s ∧ d.keys j r ∧ valid (Join s r) := by
  constructor
  · rintro ⟨t,ht,hi,hj⟩
    obtain ⟨s,hs,e⟩ := (d.explains i t ht).mp hi
    obtain ⟨r,hr,f⟩ := (d.explains j t ht).mp hj
    exact ⟨s,r,hs,hr,down _ t ht fun a h => h.elim (e a) (f a)⟩
  · rintro ⟨s,r,hs,hr,h⟩
    exact ⟨_,h,(d.explains i _ h).mpr ⟨s,hs,fun _ k => .inl k⟩,
      (d.explains j _ h).mpr ⟨r,hr,fun _ k => .inr k⟩⟩

/-- 任意有向律支持表的双向核对。每列都有证明树，且每条律所需支持合取
    都能在结论端找到不大的支持。取任意固定输入后得到精确最小闭包。 -/
theorem support_exact (r : Law A → Prop) (e : Facts A)
    (covers : Facts A) (inputs : Sub e covers)
    (sound : ∀ a, covers a → Derived r e a)
    (step : ∀ l, r l → ∀ a, l.gives = some a → contains covers l.needs → covers a) :
    ∀ a, Derived r e a ↔ covers a := by
  refine fun a => ⟨?_,sound a⟩
  intro h
  induction h with
  | input a given => exact inputs a given
  | step l a hl ha _ ih => exact step l hl a ha ih

def combine (pick : I → Facts A) (q : I → Prop) : Facts A :=
  fun a => ∃ i, q i ∧ pick i a

/-- 给所有满足必要条件的答案，指定每项各自的一份支持。联立后另验全部原律，
    且每个新触发的支持都属于所求答案。由此得到反向生成，不预设两两足够。 -/
theorem exact_answers (d : Support valid result)
    (allow : (I → Prop) → Prop)
    (upper : ∀ t, valid t → allow (fun i => result i t))
    (pick : I → Facts A)
    (picked : ∀ q, allow q → ∀ i, q i → d.keys i (pick i))
    (joint : ∀ q, allow q → valid (combine pick q))
    (closed : ∀ q, allow q → ∀ i s, d.keys i s → Sub s (combine pick q) → q i)
    (q : I → Prop) :
    (∃ t, valid t ∧ ∀ i, result i t ↔ q i) ↔ allow q := by
  constructor
  · rintro ⟨t,ht,hq⟩
    have e : (fun i => result i t) = q := funext fun i => propext (hq i)
    exact e ▸ upper t ht
  · intro h
    have ok := joint q h
    refine ⟨_,ok,fun i => (d.explains i _ ok).trans ⟨?_,?_⟩⟩
    · rintro ⟨s,hs,k⟩
      exact closed q h i s hs k
    · intro hi
      exact ⟨pick i,picked q h i hi,fun _ ha => ⟨i,hi,ha⟩⟩

/-- 这里收窄的是允许提供的资料，而非全局规律。给定一份输入时，
    不能因另一个菜单允许提供更多项就改变该输入的推论。 -/
def Image (valid : Facts A → Prop) (result : I → Facts A → Prop)
    (menu : Facts A) (q : I → Prop) :=
  ∃ t, Sub t menu ∧ valid t ∧ ∀ i, result i t ↔ q i

theorem menu_interval {low middle high : Facts A} (small : Sub low middle)
    (large : Sub middle high) (ok : (I → Prop) → Prop)
    (upper : ∀ q, Image valid result high q → ok q)
    (lower : ∀ q, ok q → Image valid result low q) (q : I → Prop) :
    Image valid result middle q ↔ ok q := by
  constructor
  · rintro ⟨t,b,h⟩
    exact upper q ⟨t,fun a ha => large a (b a ha),h⟩
  · intro h
    obtain ⟨t,b,e⟩ := lower q h
    exact ⟨t,fun a ha => small a (b a ha),e⟩

/-- 已消元的病类和作用域只有肯定侧的包含与禁配。上下位取自反传递闭包，
    禁配沿下位继承。给定一组肯定、明否、留空，直接构造最小的肯定集。
    额外必须留空的项和明否项都不得被该闭包命中。 -/
def Up (le : I → I → Prop) (u : I → Prop) (i : I) :=
  ∃ j, u j ∧ le j i

def Accept (le apart : I → I → Prop) (pos neg : I → Prop) :=
  (∀ i j, pos i → le i j → pos j) ∧
  (∀ i j, pos i → pos j → ¬apart i j) ∧ ∀ i, pos i → ¬neg i

theorem class_extension {le apart : I → I → Prop}
    (refl : ∀ i, le i i) (trans : ∀ i j k, le i j → le j k → le i k)
    (need no empty : I → Prop) (clear : ∀ i, empty i → ¬no i) :
    (∃ pos neg, Accept le apart pos neg ∧ Sub need pos ∧ Sub no neg ∧
      ∀ i, empty i → ¬pos i ∧ ¬neg i) ↔
    (∀ i, Up le need i → ¬no i ∧ ¬empty i) ∧
      ∀ i j, Up le need i → Up le need j → ¬apart i j := by
  constructor
  · rintro ⟨p,n,⟨cl,ok,dis⟩,hp,hn,he⟩
    have h : ∀ i, Up le need i → p i := by
      rintro i ⟨j,g,v⟩
      exact cl j i (hp j g) v
    exact ⟨fun i t => ⟨fun k => dis i (h i t) (hn i k),fun e => (he i e).1 (h i t)⟩,
      fun i j a b => ok i j (h i a) (h j b)⟩
  · rintro ⟨ok,dis⟩
    refine ⟨Up le need,no,⟨?_,dis,fun i h => (ok i h).1⟩,
      fun i h => ⟨i,h,refl i⟩,fun _ => id,fun i h => ⟨fun k => (ok i k).2 h,clear i h⟩⟩
    rintro i j ⟨k,h,ki⟩ ij
    exact ⟨k,h,trans _ _ _ ki ij⟩

/-- 试把“少阳不可发汗”与吴氏所谓伤寒“最喜發汗”当作同次决定，
    保留两个分类各自的适用范围，只有在宜禁相斥时才能据此否定同归。 -/
theorem decision_obstruction {r : Law Int → Prop} {given m : Facts Int}
    (h : fits r given m)
    (wu : r ⟨[48724],some 33854⟩) (sh : r ⟨[38699],some 33957⟩)
    (ban : r ⟨[33854,33957],none⟩) :
    ¬(m 48724 ∧ m 38699) := by
  rintro ⟨a,b⟩
  have note : ∀ x y, r ⟨[x],some y⟩ → m x → m y := by
    intro x y link yes
    obtain ⟨v,eq,hv⟩ := h.2 _ link (by simp [contains,yes])
    exact (Option.some.inj eq) ▸ hv
  have w := note _ _ wu a
  have s := note _ _ sh b
  obtain ⟨_,e,_⟩ := h.2 _ ban (by simp [contains,w,s])
  cases e

/-- 无预填作用域时，暑温的两组可行极小支持都要求面赤，或可推出面赤。
    假令得心脉且原例各证明否时才用这里的非心判断。引入“暑”与偏热的
    第二条归类途径后，两项归类可以同得。 -/
theorem alternative_route :
    (∀ face both : Prop, (both → face) → ¬face → ¬(face ∨ both)) ∧
    (∃ face both summer bias : Prop, (both → face) ∧ ¬face ∧
      ((face ∨ both) ∨ (summer ∧ bias))) := by
  exact ⟨fun _ _ f n h => h.elim n (fun b => n (f b)),
    False,False,True,True,id,id,.inr ⟨trivial,trivial⟩⟩

/-- 二值只读“是否肯定”。三值把明否和未记分开。吴氏伤寒若肯定，
    另十五类都不能肯定。余下情形按两个总称是否肯定分别计数。 -/
def catalogue (off : Nat) : Nat :=
  let n := off + 1
  n ^ 28 * (n ^ 5 + off ^ 6) * (off ^ 15 + off * n ^ 5 * (n ^ 9 + off ^ 10))

theorem totals :
    catalogue 1 = 145427861078016 ∧ catalogue 2 = 70908576238817839611990 ∧
    2^26 * 5 * 33 * (16 + 2 * 32 * (3^4 * 2^5 + 16)) = 1848387494215680 ∧
    2^9 * (1 + 2^4) = 8704 ∧ 2^8 * (2 + 2*3) = 2048 := by decide

end MedicalHarness.Unified.LabelOrder
