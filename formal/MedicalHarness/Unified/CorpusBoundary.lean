import MedicalHarness.Unified.Expansion
import MedicalHarness.Unified.Chronology

/-!
固定旧结构、释读和观察资料。考察有限正前件、至多一个正后件的新增律，
包括拒绝律。允许任意多辅助问项，以指定问项的真值作为投影。
-/
namespace MedicalHarness.Unified.CorpusBoundary

open MedicalHarness.Unified.Expansion
open MedicalHarness.Unified.Expansion.Tower (Family Union)

universe u v
variable {X : Type u} {Y : Type v}

def meet (A : Family X) (x : X) := ∀ s, A s → s x

def directed (A : Family X) :=
  (∃ s, A s) ∧ ∀ p q, A p → A q → ∃ r, A r ∧ Tower.Sub p r ∧ Tower.Sub q r

def Intersections (R : Family X) :=
  ∀ A, Tower.Sub A R → (∃ s, A s) → R (meet A)

def DirectedUnions (R : Family X) :=
  ∀ A, Tower.Sub A R → directed A → R (Union A)

/-- 每个可见问项读一个指定位置。未读位置可以有自己的相互依赖。 -/
def projected (j : X → Y) (T : Rules Unit Y) : Family X :=
  fun s => ∃ m, Fits T (fun _ => True) (fun _ => False) m ∧
    ∀ x, m (some (j x)) ↔ s x

def Representable (R : Family X) :=
  ∃ (Y : Type u) (j : X → Y) (T : Rules Unit Y), R = projected j T

variable {A R : Family X} {j : X → Y} {T : Rules Unit Y}

def generated (j : X → Y) (T : Rules Unit Y) (s : X → Prop) :=
  Derives T (fun _ => True) (push j s)

/-- 每个实际可取的投影有最小补全。换更大的投影时它也只会增长。 -/
theorem completion {s} (h : projected j T s) :
    Fits T (fun _ => True) (push j s) (generated j T s) ∧
    ∀ x, generated j T s (some (j x)) ↔ s x := by
  obtain ⟨m,mok,read⟩ := h
  have ext : Fits T (fun _ => True) (push j s) m := by
    refine ⟨mok.1,?_,mok.2.2⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (read x).mpr hx
  exact ⟨canonical (extension_iff.mp ⟨_,ext⟩),
    fun x => ⟨fun d => (read x).mp (least d ext), fun hx => .given _ ⟨x,hx,rfl⟩⟩⟩

theorem grows {s t} (ht : projected j T t) (sub : Tower.Sub s t) :
    Tower.Sub (generated j T s) (generated j T t) := by
  have ok := (completion ht).1
  refine fun _ d => least d ⟨ok.1,?_,ok.2.2⟩
  rintro _ ⟨x,hx,rfl⟩
  exact .given _ ⟨x,sub x hx,rfl⟩

theorem finite_bound (d : directed A) (L : List Y) (p : (X → Prop) → Y → Prop)
    (grow : ∀ s t, A t → Tower.Sub s t → Tower.Sub (p s) (p t))
    (h : ∀ y ∈ L, ∃ s, A s ∧ p s y) : ∃ s, A s ∧ ∀ y ∈ L, p s y := by
  induction L with
  | nil =>
    obtain ⟨s,hs⟩ := d.1
    exact ⟨s,hs,by simp⟩
  | cons y l ih =>
    obtain ⟨s,hs,hy⟩ := h y (by simp)
    obtain ⟨t,ht,hl⟩ := ih (fun z m => h z (List.mem_cons_of_mem y m))
    obtain ⟨r,hr,sr,tr⟩ := d.2 s t hs ht
    refine ⟨r,hr,fun z m => ?_⟩
    rcases List.mem_cons.mp m with rfl|k
    · exact grow s r hr sr _ hy
    · exact grow t r hr tr _ (hl z k)

/-- 辅助问项即使无限多也不能消除这两种障碍。 -/
theorem projected_closed (j : X → Y) (T : Rules Unit Y) :
    Intersections (projected j T) ∧ DirectedUnions (projected j T) := by
  constructor
  · rintro B h ⟨s,hs⟩
    refine ⟨fun a => ∀ t, B t → generated j T t a, ⟨?_,by simp,?_⟩,?_⟩
    · exact fun f => (completion (h s hs)).1.1 (f s hs)
    · exact fun i k b a law body t ht =>
        (completion (h t ht)).1.2.2 i k b a law (fun y hy => body y hy t ht)
    · exact fun x => ⟨fun f t ht => ((completion (h t ht)).2 x).mp (f t ht),
        fun f t ht => ((completion (h t ht)).2 x).mpr (f t ht)⟩
  · intro B h d
    refine ⟨fun a => ∃ t, B t ∧ generated j T t a, ⟨?_,by simp,?_⟩,?_⟩
    · rintro ⟨t,ht,bad⟩
      exact (completion (h t ht)).1.1 bad
    · intro i k b a law body
      obtain ⟨t,ht,bound⟩ := finite_bound d b (fun t y => generated j T t (some y))
        (fun _ t ht sub _ => grows (h t ht) sub _) body
      exact ⟨t,ht,(completion (h t ht)).1.2.2 i k b a law bound⟩
    · intro x
      constructor
      · rintro ⟨t,ht,hx⟩
        exact ⟨t,ht,((completion (h t ht)).2 x).mp hx⟩
      · rintro ⟨t,ht,hx⟩
        exact ⟨t,ht,((completion (h t ht)).2 x).mpr hx⟩

def read (s : X → Prop) : Option X → Prop
  | none => False
  | some x => s x

def contains (s : X → Prop) (b : List X) := ∀ x ∈ b, s x

/-- 保留整个目标模型族都遵守的每一条有限前件律。 -/
def valid (R : Family X) : Rules Unit X :=
  fun _ b a => ∀ t, R t → contains t b → read t a

def envelope (R : Family X) : Family X :=
  fun s => ∀ b a, valid R () b a → contains s b → read s a

theorem contains_original : Tower.Sub R (envelope R) :=
  fun t ht _ _ law => law t ht

theorem direct : envelope R = projected id (valid R) := by
  funext s
  apply propext
  constructor
  · exact fun h => ⟨read s,⟨id,by simp,fun _ _ => h⟩,fun _ => Iff.rfl⟩
  · rintro ⟨m,mok,reads⟩ b a law body
    have h := mok.2.2 () trivial b a law fun x hx => (reads x).mpr (body x hx)
    cases a with
    | none => exact (mok.1 h).elim
    | some x => exact (reads x).mp h

def above (R : Family X) (b : List X) : Family X := fun t => R t ∧ contains t b

/-- 从有限证据出发，取全部容许解释的交，再对这些交作有向并。 -/
theorem rebuild (i : Intersections R) (u : DirectedUnions R) :
    Tower.Sub (envelope R) R := by
  intro s hs
  let G : Family X := fun t => ∃ b, contains s b ∧ t = meet (above R b)
  have good : Tower.Sub G R := by
    rintro _ ⟨b,hb,rfl⟩
    refine i _ (fun _ ht => ht.1) ?_
    apply Classical.byContradiction
    intro no
    exact hs b none (fun t ht k => no ⟨t,ht,k⟩) hb
  have dir : directed G := by
    refine ⟨⟨_,[],by simp [contains],rfl⟩,?_⟩
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨_,⟨a ++ b,fun x m => (List.mem_append.mp m).elim (ha x) (hb x),rfl⟩,?_,?_⟩
    · exact fun _ hx t ht => hx t ⟨ht.1,fun y hy => ht.2 y (List.mem_append.mpr (.inl hy))⟩
    · exact fun _ hx t ht => hx t ⟨ht.1,fun y hy => ht.2 y (List.mem_append.mpr (.inr hy))⟩
  have e : Union G = s := by
    apply Tower.antisymm
    · rintro x ⟨_,⟨b,hb,rfl⟩,hx⟩
      exact hs b (some x) (fun t ht k => hx t ⟨ht,k⟩) hb
    · exact fun x hx => ⟨_,⟨[x],by simpa [contains] using hx,rfl⟩,
        fun _ ht => ht.2 x (by simp)⟩
  exact e ▸ u G good dir

theorem representable_iff :
    Representable R ↔ Intersections R ∧ DirectedUnions R := by
  constructor
  · rintro ⟨Y,j,T,rfl⟩
    exact projected_closed j T
  · rintro ⟨i,u⟩
    exact ⟨X,id,valid R,(Tower.antisymm contains_original (rebuild i u)).trans direct⟩

/-- 任意含原模型的上述表示都必须多收下包络中的模型，且有表示恰收至此。 -/
theorem tight : Representable (envelope R) ∧
    ∀ Q, Tower.Sub R Q → Representable Q → Tower.Sub (envelope R) Q := by
  refine ⟨⟨X,id,valid R,direct⟩,?_⟩
  intro Q sub h s hs
  obtain ⟨i,u⟩ := representable_iff.mp h
  exact rebuild i u s fun b a k => hs b a (fun t ht => k t (sub t ht))

theorem both_models {p q} (h : Representable R) (hp : R p) (hq : R q) :
    R (fun x => p x ∧ q x) := by
  let B : Family X := fun s => s = p ∨ s = q
  have sub : Tower.Sub B R := by
    rintro _ (rfl|rfl)
    · exact hp
    · exact hq
  have e : meet B = (fun x => p x ∧ q x) := by
    apply Tower.antisymm
    · exact fun _ h => ⟨h p (.inl rfl),h q (.inr rfl)⟩
    · rintro _ hx _ (rfl|rfl)
      · exact hx.1
      · exact hx.2
  exact e ▸ (representable_iff.mp h).1 B sub ⟨p,.inl rfl⟩

/-- 数学反例。每段有末界的记录都可接受，所有段的并没有末界。 -/
def bounded : Family Nat := fun s => ∃ n, ∀ x, s x → x < n

theorem infinite_obstruction :
    (∀ n, bounded (fun x => x < n)) ∧ Intersections bounded ∧ ¬Representable bounded := by
  have each : ∀ n, bounded (fun x => x < n) := fun n => ⟨n,fun _ => id⟩
  refine ⟨each,?_,?_⟩
  · rintro B sub ⟨p,hp⟩
    obtain ⟨n,h⟩ := sub p hp
    exact ⟨n,fun x hx => h x (hx p hp)⟩
  · intro h
    have d : directed bounded := by
      refine ⟨⟨_,each 0⟩,?_⟩
      rintro s t ⟨n,hn⟩ ⟨m,hm⟩
      exact ⟨_,each (max n m),fun x v => Nat.lt_of_lt_of_le (hn x v) (Nat.le_max_left _ _),
        fun x v => Nat.lt_of_lt_of_le (hm x v) (Nat.le_max_right _ _)⟩
    obtain ⟨n,hn⟩ := (representable_iff.mp h).2 bounded (fun _ => id) d
    exact Nat.lt_irrefl n (hn n ⟨_,each (n+1),Nat.lt_succ_self _⟩)

namespace Alternatives

/-- 每次都已给足青、滑润这一前件。布尔值只作两个原判断的位置。
    both 表示容许二者同立。 -/
def allowed (I : Type u) (both : Prop) : Family (I × Bool) :=
  fun s => ∀ i, (s (i,false) ∨ s (i,true)) ∧ (s (i,false) → s (i,true) → both)

def compatible (I : Type u) (both : Prop) : Family (I × Bool) :=
  fun s => ∀ i, s (i,false) → s (i,true) → both

variable {I : Type u} {both : Prop}

def single (f : I → Bool) (x : I × Bool) := x.2 = f x.1

theorem live (f : I → Bool) : allowed I both (single f) := by
  intro i
  simp only [single]
  cases f i <;> simp

/-- 对没有任何一项成立的位置补同一边。两种补全取交会回到原赋值。 -/
def fill (s : I × Bool → Prop) (b : Bool) (x : I × Bool) :=
  s x ∨ (¬s (x.1,false) ∧ ¬s (x.1,true) ∧ x.2 = b)

theorem filling {s} (h : compatible I both s) (b : Bool) : allowed I both (fill s b) := by
  intro i
  by_cases l : s (i,false)
  · refine ⟨.inl (.inl l),fun _ t => ?_⟩
    exact t.elim (h i l) (fun v => (v.1 l).elim)
  by_cases r : s (i,true)
  · refine ⟨.inr (.inl r),fun t _ => ?_⟩
    exact t.elim (fun v => (l v).elim) (fun v => (v.2.1 r).elim)
  cases b <;> simp [fill,l,r]

/-- 最强的单后件近似恰会丢失逐次的至少一项要求。 -/
theorem exact_loss (I : Type u) (both : Prop) :
    envelope (allowed I both) = compatible I both := by
  apply Tower.antisymm
  · intro s hs i a b
    apply Classical.byContradiction
    intro no
    apply hs [(i,false),(i,true)] none
    · exact fun t ht k => no ((ht i).2 (k _ (by simp)) (k _ (by simp)))
    · simpa [contains] using And.intro a b
  · intro s hs
    have h := both_models tight.1 (contains_original _ (filling hs false))
      (contains_original _ (filling hs true))
    have e : (fun x => fill s false x ∧ fill s true x) = s := by
      apply Tower.antisymm
      · rintro x ⟨a|a,b|b⟩
        · exact a
        · exact a
        · exact b
        · exact (Bool.false_ne_true (a.2.2.symm.trans b.2.2)).elim
      · exact fun _ a => ⟨.inl a,.inl a⟩
    exact e ▸ h

theorem no_hidden_fix (i : I) (both : Prop) : ¬Representable (allowed I both) := by
  intro h
  have all := both_models h (live (fun _ => false)) (live (fun _ => true))
  have bad := (all i).1
  simp [single] at bad

/-- 逐次指定至少保留哪一项。允许兼有时，另一项仍可取。 -/
def branch (both : Prop) (f : I → Bool) : Family (I × Bool) :=
  fun s => (∀ i, s (i,f i)) ∧ compatible I both s

theorem branches (both : Prop) :
    (∀ f : I → Bool, Representable (branch both f)) ∧
    ∀ s, allowed I both s ↔ ∃ f, branch both f s := by
  constructor
  · intro f
    apply representable_iff.mpr
    constructor
    · rintro A sub ⟨s,hs⟩
      exact ⟨fun i t ht => (sub _ ht).1 i,
        fun i l r => (sub _ hs).2 i (l _ hs) (r _ hs)⟩
    · intro A sub d
      obtain ⟨s,hs⟩ := d.1
      refine ⟨fun i => ⟨s,hs,(sub _ hs).1 i⟩,?_⟩
      rintro i ⟨u,hu,l⟩ ⟨v,hv,r⟩
      obtain ⟨w,hw,uw,vw⟩ := d.2 u v hu hv
      exact (sub _ hw).2 i (uw _ l) (vw _ r)
  · intro s
    constructor
    · intro h
      have atLeast : ∀ i, ∃ b, s (i,b) := fun i =>
        (h i).1.elim (fun v => ⟨false,v⟩) (fun v => ⟨true,v⟩)
      exact ⟨fun i => Classical.choose (atLeast i),
        fun i => Classical.choose_spec (atLeast i),fun i => (h i).2⟩
    · rintro ⟨f,h,k⟩ i
      refine ⟨?_,k i⟩
      have hi := h i
      cases e : f i
      · exact .inl (e ▸ hi)
      · exact .inr (e ▸ hi)

/-- 任意精确覆盖，哪怕各支用不同的辅助问项，也要为全部逐次单选留出不同的支。 -/
theorem necessary {C : Type v} (part : C → Family (I × Bool))
    (ok : ∀ c, Representable (part c))
    (cover : ∀ s, allowed I both s ↔ ∃ c, part c s) :
    ∃ code : (I → Bool) → C, ∀ f g, code f = code g → f = g := by
  have pick : ∀ f : I → Bool, ∃ c, part c (single f) :=
    fun f => (cover _).mp (live f)
  let code := fun f => Classical.choose (pick f)
  have hcode : ∀ f, part (code f) (single f) := fun f => Classical.choose_spec (pick f)
  refine ⟨code,fun f g e => ?_⟩
  have bothOne := both_models (ok (code g)) (e ▸ hcode f) (hcode g)
  have together := (cover _).mpr ⟨_,bothOne⟩
  funext i
  rcases (together i).1 with ⟨a,b⟩|⟨a,b⟩
  · exact a.symm.trans b
  · exact a.symm.trans b

open MedicalHarness.Global.Solver.Options in
/-- 旧表真析取的语义可以保留这项区别。触发和两项未被排除均为试验前提。 -/
theorem old_choice (o : Choice) (s : Int → Prop) (x y a b : Int)
    (menu : o.members = [(x,a),(y,b)]) (on : s o.trigger) (ha : ¬s a) (hb : ¬s b) :
    realizes s o ↔ s x ∨ s y := by
  simp [realizes,menu,on,ha,hb]

end Alternatives

namespace Sides
open MedicalHarness.Studies.SW66
open MedicalHarness.Unified.Chronology (seat)

/-- 《素问六气玄珠密语》卷之三〈天元定化纪篇〉六句，先独立依原序抄录左右。 -/
def text : Qi → Qi × Qi
  | .jueyin => (.shaoyin,.taiyang)
  | .shaoyin => (.taiyin,.jueyin)
  | .taiyin => (.shaoyang,.shaoyin)
  | .shaoyang => (.yangming,.taiyin)
  | .yangming => (.taiyang,.shaoyang)
  | .taiyang => (.jueyin,.yangming)

theorem relative (q : Qi) : text q = (left q,right q) ∧ (text q).1 ≠ (text q).2 := by
  cases q <;> decide

/-- 岁序零为甲子。按五运表把甲己岁取作土运，按本段末语以土运为南正。 -/
def west (q : Qi) (n : Nat) := if n%5 = 0 then (text q).2 else (text q).1

theorem west_iff (q : Qi) (n : Nat) :
    west q n = left q ↔ n%5 ≠ 0 := by
  have ne := (relative q).2
  rw [(relative q).1] at ne
  simp [west,(relative q).1,Ne.symm ne]

def year (i : Fin 6) (n : Nat) : Qi → Prop := (· = west (seat i) n)

theorem supplied (i : Fin 6) (n : Nat) : Representable (fun s => s = year i n) := by
  apply representable_iff.mpr
  constructor
  · rintro A sub ⟨s,hs⟩
    apply Tower.antisymm
    · exact fun x h => (show s = year i n from sub s hs) ▸ h s hs
    · exact fun x hx t ht => (show t = year i n from sub t ht).symm ▸ hx
  · rintro A sub d
    obtain ⟨s,hs⟩ := d.1
    apply Tower.antisymm
    · rintro x ⟨t,ht,hx⟩
      exact (show t = year i n from sub t ht) ▸ hx
    · exact fun x hx => ⟨s,hs,(show s = year i n from sub s hs).symm ▸ hx⟩

def possible (i : Fin 6) : Family Qi :=
  fun s => ∃ n : Nat, n < 60 ∧ n%6 = i.val ∧ s = year i n

theorem pairs (i : Fin 6) :
    ∃ n : Nat, n+6 < 60 ∧ n%6 = i.val ∧ (n+6)%6 = i.val ∧
      west (seat i) n ≠ west (seat i) (n+6) := by
  let n := 30 - 5*i.val
  have h : n%5 = 0 := by unfold n; omega
  have k : (n+6)%5 ≠ 0 := by omega
  refine ⟨n,by unfold n; omega,by unfold n; omega,by unfold n; omega,?_⟩
  simpa [west,h,k] using Ne.symm (relative (seat i)).2

theorem hidden (i : Fin 6) : ¬Representable (possible i) := by
  intro h
  obtain ⟨n,lt,a,b,ne⟩ := pairs i
  have both := both_models h (p := year i n) (q := year i (n+6))
    ⟨n,by omega,a,rfl⟩ ⟨n+6,lt,b,rfl⟩
  obtain ⟨t,_,_,e⟩ := both
  have hit : year i n (west (seat i) t) ∧ year i (n+6) (west (seat i) t) :=
    (congrFun e _).mpr rfl
  exact ne (hit.1.symm.trans hit.2)

end Sides

namespace ChoiceWitness
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Global.Solver.Options

/-- 仅在此题内以 1 表示前件，2 和 3 为备选，4 和 5 为相应排除项。 -/
def menu : Choice := ⟨1,[(2,4),(3,5)],⟨[1,4,5],none⟩⟩
def separate : Law Int := ⟨[2,3],none⟩
def values (p : Bool → Prop) (x : Int) := x = 1 ∨ x = 2 ∧ p false ∨ x = 3 ∧ p true
def table : Blocks := ((∅ : Blocks).insert 2 4).insert 3 5

theorem guarded_menu : compatible table [menu.denial] [menu] := by
  simp [compatible,shape,guarded,table,menu,Std.HashMap.getElem?_insert]

theorem explicit_model (p : Bool → Prop) :
    Guards.Base (· = menu.denial) (· = menu) (· = 1) (values p) ↔ p false ∨ p true := by
  constructor
  · intro h
    have a := h.2.2 menu rfl
    simpa [realizes,menu,values] using a
  · intro h
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · exact fun _ e => .inl e
    · rintro _ rfl ready
      have impossible := ready 4 (by simp [menu])
      simp [values] at impossible
    · intro x a b
      unfold values at a b
      omega
    · rintro _ rfl
      simpa [realizes,menu,values] using h

/-- 直接补上一条“两者不得同立”能约束模型，却已超出旧的带条件快速补全判据。 -/
theorem exclusive (p : Bool → Prop) :
    obey (values p) separate ↔ ¬(p false ∧ p true) := by
  simp [obey,Joint.contains,separate,values]

theorem outside_guard (t : Blocks) (h : shape t menu) : ¬guarded t separate := by
  intro g
  rw [shape,Bool.and_eq_true] at h
  have pair := List.all_eq_true.mp h.2 (2,4) (by simp [menu])
  simp at pair
  rw [guarded,Bool.and_eq_true] at g
  have bad := List.all_eq_true.mp g.2 2 (by simp [separate])
  simp [pair.1.1,separate,Option.all] at bad

end ChoiceWitness
end MedicalHarness.Unified.CorpusBoundary
