import MedicalHarness.Unified.MaskSelection

/-! 每列恰有一方整串未记。另两方在这一列记的内容必须相同。
把每一对共同可见的列按原序排好，证明单方只看自己的记录就能双向改写。
不要求字母非空、有默认值或可以判等。 -/
namespace MedicalHarness.Unified.LocalWires

open MaskSelection

variable {A K : Type} {n m q : Nat}

abbrev Row (A : Type) (n : Nat) := Fin n → Option A
abbrev Word (A : Type) (m : Nat) := Fin m → A
abbrev Block (L : List (Edge n)) := {e // e ∈ L}

def missing (x : Row A n) : Mask n := fun p => (x p).isNone

def valid (x y z : Row A n) :=
  ∀ p, ∃ a, (x p = none ∧ y p = some a ∧ z p = some a) ∨
    (x p = some a ∧ y p = none ∧ z p = some a) ∨
    (x p = some a ∧ y p = some a ∧ z p = none)

def agree (s : Mask n) (x y : Row A n) :=
  ∀ p, s p = true → x p = y p

/-- 把原关系拆成缺录位置的分割及每条边上记录的相等。 -/
theorem valid_iff (x y z : Row A n) :
    valid x y z ↔ partition ⟨missing x,missing y,missing z⟩ ∧
      agree (missing y) x z ∧ agree (missing z) x y ∧ agree (missing x) y z := by
  constructor
  · intro h
    refine ⟨fun p => ?_,fun p => ?_,fun p => ?_,fun p => ?_⟩ <;>
      obtain ⟨a,⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩⟩ := h p <;> simp [missing,r,s,t]
  · rintro ⟨h,f,g,k⟩ p
    specialize h p
    specialize f p
    specialize g p
    specialize k p
    cases r : x p <;> cases s : y p <;> cases t : z p <;> simp_all [missing]

/-! 每个掩码的真位按原列号编序，读写双方使用同一个顺序。 -/

def positions (s : Mask n) := (List.finRange n).filter s

private theorem position_mem {s : Mask n} {p : Fin n} : p ∈ positions s ↔ s p = true := by
  simp [positions]

private theorem position_count (s : Mask n) : (positions s).length = size s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [size, ←ih (tail s)]
    cases h : s 0 <;>
      simp [positions,List.finRange_succ,List.filter_map,h,Nat.one_add] <;> rfl

private theorem position_unique (s : Mask n) : (positions s).Nodup := by
  apply List.filter_sublist.nodup
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  have e := congrArg Fin.val eq
  simp only [List.getElem_finRange,Fin.val_cast] at e
  omega

private theorem index_get {l : List (Fin n)} (h : l.Nodup) (i : Nat) (hi : i < l.length) :
    l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    cases i with
    | zero => simp
    | succ i =>
      have j : i < l.length := by simpa using hi
      have ne : a ≠ l[i] := fun e => out (e.symm ▸ List.getElem_mem j)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,ih nd i j]

def column {s : Mask n} (h : size s = m) (i : Fin m) : Fin n :=
  (positions s)[i.val]'(by rw [position_count,h]; exact i.isLt)

def slot {s : Mask n} (h : size s = m) (p : Fin n) (hp : s p = true) : Fin m :=
  ⟨(positions s).idxOf p, by
    rw [←h,←position_count]
    exact List.idxOf_lt_length_iff.mpr (position_mem.mpr hp)⟩

theorem column_hit {s : Mask n} (h : size s = m) (i : Fin m) : s (column h i) = true :=
  position_mem.mp (List.getElem_mem _)

theorem slot_column {s : Mask n} (h : size s = m) (i : Fin m) :
    slot h (column h i) (column_hit h i) = i :=
  Fin.ext (index_get (position_unique s) i.val _)

theorem column_slot {s : Mask n} (h : size s = m) (p : Fin n) (hp : s p = true) :
    column h (slot h p hp) = p := by
  obtain ⟨i,rfl⟩ := List.get_of_mem (position_mem.mpr hp)
  let j : Fin m := ⟨i.val,by rw [←h,←position_count]; exact i.isLt⟩
  change column h (slot h (column h j) _) = column h j
  rw [slot_column]

/-- 掩码 s 中每个真位的内容，依次来自标签 i。 -/
def carries (x : Row A n) {s : Mask n} (h : size s = m) (i : Word A m) :=
  ∀ p (hp : s p = true), x p = some (i (slot h p hp))

theorem agree_iff {x y : Row A n} {s : Mask n} {h : size s = m} {i j : Word A m}
    (hx : carries x h i) (hy : carries y h j) : agree s x y ↔ i = j := by
  constructor
  · intro g
    funext u
    have v := column_hit h u
    have e := g _ v
    rw [hx _ v,hy _ v,slot_column] at e
    exact Option.some.inj e
  · rintro rfl p hp
    exact (hx p hp).trans (hy p hp).symm

/-- 局部排列依次列出本方缺位、第一组取值位置、第二组取值位置。 -/
def writeRow {e : Edge n} (h : balanced m e) (i j : Word A m) : Row A n := fun p =>
  if t : e.t p = true then some (i (slot h.2.2.1 p t))
  else if v : e.v p = true then some (j (slot h.2.2.2 p v))
  else none

theorem written {e : Edge n} (h : balanced m e) (i j : Word A m) :
    missing (writeRow h i j) = e.s ∧
    carries (writeRow h i j) h.2.2.1 i ∧ carries (writeRow h i j) h.2.2.2 j := by
  refine ⟨?_,?_,?_⟩
  · funext p
    have g := h.1 p
    cases a : e.s p <;> cases b : e.t p <;> cases c : e.v p <;>
      simp [missing,writeRow,a,b,c] at *
  · intro p t
    simp [writeRow,t]
  · intro p v
    have g := h.1 p
    cases t : e.t p <;> simp [writeRow,t,v] at g ⊢

def readWord (x : Row A n) {s : Mask n} (h : size s = m)
    (seen : ∀ p, s p = true → (x p).isSome = true) : Word A m :=
  fun i => (x (column h i)).get (seen _ (column_hit h i))

theorem read_ok (x : Row A n) {s : Mask n} (h : size s = m)
    (seen : ∀ p, s p = true → (x p).isSome = true) : carries x h (readWord x h seen) := by
  intro p hp
  simp only [readWord,Option.some_get,column_slot]

private theorem known {e : Edge n} (h : balanced m e) {x : Row A n} (g : missing x = e.s)
    (p : Fin n) (vis : e.t p = true ∨ e.v p = true) : (x p).isSome = true := by
  have l := h.1 p
  rw [←g] at l
  rcases vis with t | v <;> cases q : x p <;> simp_all [missing] <;> omega

def readRow {e : Edge n} (h : balanced m e) (x : Row A n) (g : missing x = e.s) :
    Word A m × Word A m :=
  (readWord x h.2.2.1 (fun p t => known h g p (.inl t)),
   readWord x h.2.2.2 (fun p v => known h g p (.inr v)))

private theorem read_both {e : Edge n} (h : balanced m e) (x : Row A n) (g : missing x = e.s) :
    carries x h.2.2.1 (readRow h x g).1 ∧ carries x h.2.2.2 (readRow h x g).2 :=
  ⟨read_ok x h.2.2.1 (fun p t => known h g p (.inl t)),
   read_ok x h.2.2.2 (fun p v => known h g p (.inr v))⟩

theorem write_read {e : Edge n} (h : balanced m e) (x : Row A n) (g : missing x = e.s) :
    writeRow h (readRow h x g).1 (readRow h x g).2 = x := by
  obtain ⟨t,v⟩ := read_both h x g
  funext p
  unfold writeRow
  split
  · exact (t p ‹_›).symm
  split
  · exact (v p ‹_›).symm
  have z := h.1 p
  rw [←g] at z
  cases w : x p <;> simp_all [missing]

theorem read_write {e : Edge n} (h : balanced m e) (i j : Word A m) :
    readRow h (writeRow h i j) (written h i j).1 = (i,j) := by
  obtain ⟨_,t,v⟩ := written h i j
  obtain ⟨l,r⟩ := read_both h _ (written h i j).1
  apply Prod.ext
  · exact (agree_iff l t).mp (fun _ _ => rfl)
  · exact (agree_iff r v).mp (fun _ _ => rfl)


/-! 固定筛选表以后，每一方只用自己的缺录掩码查行。 -/

inductive Side where
  | x | y | z

def orient (d : Side) (e : Edge n) : Edge n :=
  match d with
  | .x => e
  | .y => ⟨e.t,e.v,e.s⟩
  | .z => ⟨e.v,e.t,e.s⟩

variable {L : List (Edge (3*m))}

theorem kept (ok : induced (table m) L) (a : Block L) : balanced m a.val :=
  (table_iff _ _).mp ((ok.2.1 _).mp a.property).1

theorem oriented (ok : induced (table m) L) (d : Side) (a : Block L) :
    balanced m (orient d a.val) := by
  have h := kept ok a
  cases d with
  | x => exact h
  | y =>
    refine ⟨?_,h.2.2.1,h.2.2.2,h.2.1⟩
    intro p
    have t := h.1 p
    simp only [orient]
    omega
  | z =>
    refine ⟨?_,h.2.2.2,h.2.2.1,h.2.1⟩
    intro p
    have t := h.1 p
    simp only [orient]
    omega

theorem same_block (ok : induced (table m) L) (d : Side) (a b : Block L)
    (eq : (orient d a.val).s = (orient d b.val).s) : a = b := by
  apply Subtype.ext
  apply ok.2.2 _ a.property _ b.property
  cases d with
  | x => exact .inl eq
  | y => exact .inr (.inl eq)
  | z => exact .inr (.inr eq)

def lookup (L : List (Edge n)) (d : Side) (s : Mask n) : Option (Block L) :=
  L.attach.find? fun b => decide (∀ p, s p = (orient d b.val).s p)

/-- 查表返回分割当且仅当本方的掩码属于该分割。 -/
theorem lookup_iff (ok : induced (table m) L) (d : Side) (s : Mask (3*m)) (a : Block L) :
    lookup L d s = some a ↔ s = (orient d a.val).s := by
  have sound (b : Block L) (h : lookup L d s = some b) : s = (orient d b.val).s := by
    unfold lookup at h
    have k := List.find?_some h
    exact funext (of_decide_eq_true k)
  refine ⟨sound a,fun e => ?_⟩
  have g : (lookup L d s).isSome = true :=
    List.find?_isSome.mpr ⟨a,List.mem_attach _ _,decide_eq_true (congrFun e)⟩
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp g
  rw [h,same_block ok d b a ((sound b h).symm.trans e)]

def allowed (L : List (Edge n)) (d : Side) (x : Row A n) :=
  (lookup L d (missing x)).isSome = true

def encode (ok : induced (table m) L) (d : Side) (a : Block L) (i j : Word A m) : Row A (3*m) :=
  writeRow (oriented ok d a) i j

def decode (ok : induced (table m) L) (d : Side) (x : Row A (3*m)) (hx : allowed L d x) :
    Block L × Word A m × Word A m :=
  let a := (lookup L d (missing x)).get hx
  have g := (lookup_iff ok d (missing x) a).mp (Option.some_get hx).symm
  (a,readRow (oriented ok d a) x g)

theorem encode_decode (ok : induced (table m) L) (d : Side) (x : Row A (3*m))
    (hx : allowed L d x) :
    let r := decode ok d x hx
    encode ok d r.1 r.2.1 r.2.2 = x := by
  exact write_read (oriented ok d ((lookup L d (missing x)).get hx)) x
    ((lookup_iff ok d _ _).mp (Option.some_get hx).symm)

def injective {B T : Type} (F : B → K → K → T) :=
  ∀ a b i j k l, F a i j = F b k l → a = b ∧ i = k ∧ j = l

def covers {B : Type} (L : List (Edge n)) (d : Side) (F : B → K → K → Row A n) :=
  ∀ x, allowed L d x ↔ ∃ a i j, F a i j = x

theorem encode_injective (ok : induced (table m) L) (d : Side) :
    injective (encode (A := A) ok d) := by
  intro a b i j k l h
  have g := written (oriented ok d a) i j
  have f := written (oriented ok d b) k l
  have e := same_block ok d a b (g.1.symm.trans ((congrArg missing h).trans f.1))
  subst b
  exact ⟨rfl,(agree_iff g.2.1 f.2.1).mp (fun p _ => congrFun h p),
    (agree_iff g.2.2 f.2.2).mp (fun p _ => congrFun h p)⟩

theorem encode_covers (ok : induced (table m) L) (d : Side) :
    covers L d (encode (A := A) ok d) := by
  intro x
  constructor
  · intro h
    exact ⟨_,_,_,encode_decode ok d x h⟩
  · rintro ⟨a,i,j,rfl⟩
    exact Option.isSome_iff_exists.mpr
      ⟨a,(lookup_iff ok d _ a).mpr (written (oriented ok d a) i j).1⟩

theorem decode_encode (ok : induced (table m) L) (d : Side) (a : Block L)
    (i j : Word A m) (h : allowed L d (encode ok d a i j)) :
    decode ok d (encode ok d a i j) h = (a,i,j) := by
  obtain ⟨b,k,l⟩ := encode_injective ok d _ _ _ _ _ _ (encode_decode ok d _ h)
  exact Prod.ext b (Prod.ext k l)


/-- 三方取值在原始逐列关系中合法，当且仅当来自同一块且三条边各自同值。
    由分割及逐方的等分大小推出混合掩码在 table 中，无须另加此前提。 -/
theorem direct_sum (ok : induced (table m) L) (a b c : Block L) (i j j' k i' k' : Word A m) :
    valid (encode ok .x a i j) (encode ok .y b j' k) (encode ok .z c i' k') ↔
      a = b ∧ b = c ∧ i = i' ∧ j = j' ∧ k = k' := by
  have x := written (oriented ok .x a) i j
  have y := written (oriented ok .y b) j' k
  have z := written (oriented ok .z c) i' k'
  unfold encode
  rw [valid_iff,x.1,y.1,z.1]
  constructor
  · rintro ⟨p,fx,fy,fz⟩
    have hyb := (table_iff m ⟨a.val.s,b.val.t,c.val.v⟩).mpr
      ⟨p,(kept ok a).2.1,(kept ok b).2.2.1,(kept ok c).2.2.2⟩
    obtain ⟨u,v⟩ := no_mixing ok a.property b.property c.property hyb
    have ab : a = b := Subtype.ext u
    have bc : b = c := Subtype.ext v
    subst b c
    exact ⟨rfl,rfl,(agree_iff x.2.1 z.2.1).mp fx,(agree_iff x.2.2 y.2.1).mp fy,
      (agree_iff y.2.2 z.2.2).mp fz⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨(kept ok a).1,(agree_iff x.2.1 z.2.1).mpr rfl,
      (agree_iff x.2.2 y.2.1).mpr rfl,(agree_iff y.2.2 z.2.2).mpr rfl⟩

/-- 局部查表筛选以后，所有且仅有各块内三个标签自由组合出来的记录。 -/
theorem filtered_iff (ok : induced (table m) L) (x y z : Row A (3*m)) :
    allowed L .x x ∧ allowed L .y y ∧ allowed L .z z ∧ valid x y z ↔
    ∃ (b : Block L) (i j k : Word A m),
      encode ok .x b i j = x ∧ encode ok .y b j k = y ∧ encode ok .z b i k = z := by
  constructor
  · rintro ⟨hx,hy,hz,g⟩
    obtain ⟨a,i,j,rfl⟩ := (encode_covers ok .x x).mp hx
    obtain ⟨b,j',k,rfl⟩ := (encode_covers ok .y y).mp hy
    obtain ⟨c,i',k',rfl⟩ := (encode_covers ok .z z).mp hz
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := (direct_sum ok a b c i j j' k i' k').mp g
    exact ⟨a,i,j,k,rfl,rfl,rfl⟩
  · rintro ⟨b,i,j,k,rfl,rfl,rfl⟩
    exact ⟨(encode_covers ok .x _).mpr ⟨b,i,j,rfl⟩,
      (encode_covers ok .y _).mpr ⟨b,j,k,rfl⟩,
      (encode_covers ok .z _).mpr ⟨b,i,k,rfl⟩,
      (direct_sum ok _ _ _ _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩⟩


/-! 字母表为 Fin q 时把 m 个有序字母与单个 Fin (q^m) 双向换写。
    长度为零时空串唯一。正长度的编号若存在，进制必为正。 -/

private theorem positive (t : Fin (q^(m+1))) : 0 < q := by
  have h := t.isLt
  cases q with
  | zero => simp [Nat.pow_succ'] at h
  | succ q => exact Nat.succ_pos _

private def digit (t : Fin (q^(m+1))) : Fin q :=
  ⟨t.val % q,Nat.mod_lt _ (positive t)⟩

private def rest (t : Fin (q^(m+1))) : Fin (q^m) :=
  ⟨t.val / q,Nat.div_lt_of_lt_mul (by rw [←Nat.pow_succ']; exact t.isLt)⟩

private def consCode (a : Fin q) (t : Fin (q^m)) : Fin (q^(m+1)) :=
  ⟨a.val + q*t.val, by
    have h := Nat.mul_le_mul_left q t.isLt
    rw [Nat.mul_succ] at h
    rw [Nat.pow_succ']
    omega⟩

private theorem digit_cons (a : Fin q) (t : Fin (q^m)) : digit (consCode a t) = a := by
  exact Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt a.isLt))

private theorem rest_cons (a : Fin q) (t : Fin (q^m)) : rest (consCode a t) = t := by
  apply Fin.ext
  simp only [rest,consCode,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt a.isLt),
    Nat.div_eq_of_lt a.isLt,Nat.zero_add]

def expand : {m : Nat} → Fin (q^m) → Word (Fin q) m
  | 0, _ => Fin.elim0
  | _+1, t => Fin.cases (digit t) (expand (rest t))

def number : {m : Nat} → Word (Fin q) m → Fin (q^m)
  | 0, _ => ⟨0,by simp⟩
  | _+1, w => consCode (w 0) (number (fun j => w j.succ))

theorem number_expand (t : Fin (q^m)) : number (expand t) = t := by
  induction m with
  | zero =>
    apply Fin.ext
    have h := t.isLt
    simp [number] at *
  | succ m ih =>
    simp only [expand,number,Fin.cases_zero,Fin.cases_succ,ih]
    exact Fin.ext (Nat.mod_add_div _ _)

theorem expand_number (w : Word (Fin q) m) : expand (number w) = w := by
  induction m with
  | zero => exact funext (fun p => Fin.elim0 p)
  | succ m ih =>
    rw [number,expand,digit_cons,rest_cons,ih]
    funext p
    exact Fin.cases rfl (fun _ => rfl) p

theorem expand_injective : Function.Injective (expand (q := q) (m := m)) := by
  intro i j e
  exact (number_expand i).symm.trans ((congrArg number e).trans (number_expand j))


def wire (ok : induced (table m) L) (d : Side) (a : Block L)
    (i j : Fin (q^m)) : Row (Fin q) (3*m) :=
  encode ok d a (expand i) (expand j)

theorem wire_injective (q : Nat) (ok : induced (table m) L) (d : Side) :
    injective (wire (q := q) ok d) := by
  intro a b i j k l h
  obtain ⟨u,v,w⟩ := encode_injective ok d _ _ _ _ _ _ h
  exact ⟨u,expand_injective v,expand_injective w⟩

theorem wire_covers (q : Nat) (ok : induced (table m) L) (d : Side) :
    covers L d (wire (q := q) ok d) := by
  intro x
  rw [encode_covers ok d x]
  constructor
  · rintro ⟨a,i,j,rfl⟩
    exact ⟨a,number i,number j,by rw [wire,expand_number,expand_number]⟩
  · rintro ⟨a,i,j,rfl⟩
    exact ⟨a,expand i,expand j,rfl⟩

theorem wire_iff (ok : induced (table m) L) (a b c : Block L) (i j j' k i' k' : Fin (q^m)) :
    valid (wire ok .x a i j) (wire ok .y b j' k) (wire ok .z c i' k') ↔
      a = b ∧ b = c ∧ i = i' ∧ j = j' ∧ k = k' := by
  unfold wire
  rw [direct_sum]
  constructor
  · rintro ⟨s,t,l,r,u⟩
    exact ⟨s,t,expand_injective l,expand_injective r,expand_injective u⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- 直和的有限形式。实际构造为 wire，三方的逆向查表用 decode 及 number。
    可再对每方的两个编号施加任意局部条件。 -/
theorem finite_wiring (q : Nat) (ok : induced (table m) L) :
    ∃ X Y Z : Block L → Fin (q^m) → Fin (q^m) → Row (Fin q) (3*m),
      injective X ∧ injective Y ∧ injective Z ∧
      (∀ a b c i j j' k i' k',
        valid (X a i j) (Y b j' k) (Z c i' k') ↔
          a = b ∧ b = c ∧ i = i' ∧ j = j' ∧ k = k') ∧
      covers L .x X ∧ covers L .y Y ∧ covers L .z Z :=
  ⟨wire ok .x,wire ok .y,wire ok .z,wire_injective q ok .x,wire_injective q ok .y,
    wire_injective q ok .z,wire_iff ok,wire_covers q ok .x,wire_covers q ok .y,wire_covers q ok .z⟩


/-- 精确对应无重复分割表的行号。 -/
def blockAt (L : List (Edge n)) (p : Fin L.length) : Block L :=
  ⟨L.get p,List.get_mem _ _⟩

theorem blockAt_injective (ok : induced (table m) L) : Function.Injective (blockAt L) := by
  intro a b h
  have eq : L[a.val] = L[b.val] := congrArg Subtype.val h
  have nd := List.pairwise_iff_getElem.mp ok.1
  apply Fin.ext
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => nd _ _ b.isLt a.isLt lt eq.symm)
    (Nat.le_of_not_gt fun lt => nd _ _ a.isLt b.isLt lt eq)

theorem blockAt_onto {R : List (Edge n)} (a : Block R) : ∃ i, blockAt R i = a := by
  obtain ⟨i,e⟩ := List.get_of_mem a.property
  exact ⟨i,Subtype.ext e⟩

/-- 三列时同一组缺录表确能保留两块。即使每方所见内容都取同一字母，
    在某一方换块也不可能仍是合法记录。 -/
theorem two_blocks (a : A) :
    ∃ (R : List (Edge (3*1))) (ok : induced (table 1) R) (b c : Block R),
      R.length = 2 ∧ b ≠ c ∧
      let w : Word A 1 := fun _ => a
      let good := fun i j k => valid (encode ok .x i w w)
        (encode ok .y j w w) (encode ok .z k w w)
      good b b b ∧ good c c c ∧ ¬good b c c := by
  obtain ⟨ok,count,mem⟩ := two_reached
  let R := selected (table 1) two demo (1,0)
  let b : Block R := ⟨first,(mem first).mpr (.inl rfl)⟩
  let c : Block R := ⟨second,(mem second).mpr (.inr rfl)⟩
  have ne : b ≠ c := fun h => Bool.noConfusion (congrArg (fun t => t.val.s 0) h)
  refine ⟨R,ok,b,c,count,ne,?_⟩
  dsimp only
  rw [direct_sum,direct_sum,direct_sum]
  simp [ne]

def cyclic : List (Edge 3) := [first,second,⟨point 2,point 0,point 1⟩]

def blankAt (a : A) (i : Fin 3) : Row A 3 := fun p =>
  if point i p then none else some a

private theorem blankAt_missing (a : A) (i : Fin 3) : missing (blankAt a i) = point i := by
  funext p
  cases h : point i p <;> simp [missing,blankAt,h]

/-- 每一方的掩码都能单独认出一个分割，仍不足以排除混配。
    选 012、120、201，三方按各自的表放行，021 也能通过。 -/
theorem unique_masks_insufficient (a : A) :
    (∀ e ∈ cyclic, balanced 1 e) ∧
    (∀ e ∈ cyclic, ∀ f ∈ cyclic, share e f → e = f) ∧
    let x := blankAt a 0
    let y := blankAt a 2
    let z := blankAt a 1
    allowed cyclic .x x ∧ allowed cyclic .y y ∧ allowed cyclic .z z ∧
    valid x y z ∧ (⟨missing x,missing y,missing z⟩ : Edge 3) ∉ cyclic := by
  refine ⟨?_,?_,?_⟩
  · unfold balanced partition
    decide
  · intro e he f hf
    simp only [cyclic,List.mem_cons,List.not_mem_nil,or_false] at he hf
    rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;>
      first
      | exact fun _ => rfl
      | intro h
        exfalso
        revert h
        simp only [share,funext_iff]
        decide
  · dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [allowed,blankAt_missing]; decide
    · rw [allowed,blankAt_missing]; decide
    · rw [allowed,blankAt_missing]; decide
    · intro p
      refine ⟨a,?_⟩
      have b : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      rcases b with rfl|rfl|rfl <;> simp [blankAt,point]
    · rw [blankAt_missing,blankAt_missing,blankAt_missing]
      intro h
      simp only [cyclic,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with e|e|e
      · exact Bool.noConfusion (congrArg (fun t => t.t 2) e)
      · exact Bool.noConfusion (congrArg (fun t => t.s 0) e)
      · exact Bool.noConfusion (congrArg (fun t => t.s 0) e)


/-- 六列交错的显式算例。字母 0 所在的列一样有记录。 -/
def six : Edge 6 :=
  ⟨fun p => p == 0 || p == 5,fun p => p == 1 || p == 3,fun p => p == 2 || p == 4⟩

theorem six_columns :
    ∃ (hx : balanced 2 six) (hy : balanced 2 (orient .y six)) (hz : balanced 2 (orient .z six)),
      let i : Word (Fin 3) 2 := expand 6
      let j : Word (Fin 3) 2 := expand 1
      let k : Word (Fin 3) 2 := expand 5
      let x := writeRow hx i j
      let y := writeRow hy j k
      let z := writeRow hz i k
      List.ofFn x = [none,some 0,some 1,some 2,some 0,none] ∧
      List.ofFn y = [some 2,none,some 1,none,some 0,some 1] ∧
      List.ofFn z = [some 2,some 0,none,some 2,none,some 1] ∧
      valid x y z := by
  refine ⟨by unfold balanced partition; decide,by unfold balanced partition; decide,
    by unfold balanced partition; decide,?_⟩
  dsimp only
  unfold valid
  decide

end MedicalHarness.Unified.LocalWires
