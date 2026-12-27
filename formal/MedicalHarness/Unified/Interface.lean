import MedicalHarness.Global.Solver.Options
import MedicalHarness.Unified.Core

/-! 只向共同记录写入明给的肯定和否定。外包集合可以暂时容纳同一观察的
两种取值，实际交付的模型不取这个并集，而取每一份输入自己的有据闭包。 -/
namespace MedicalHarness.Unified.Interface

open Global Global.Joint Global.Solver.Options

abbrev Facts := Int → Prop

def Extends (laws : Law Int → Prop) (options : Choice → Prop) (fixed seen : Facts)
    (row m : Facts) :=
  fits laws (fun a => fixed a ∨ row a) m ∧ Replay.consistent m ∧
  (∀ o, options o → realizes m o) ∧ ∀ a, seen a → (m a ↔ row a)

structure Envelope (laws : Law Int → Prop) (options : Choice → Prop)
    (fixed seen : Facts) where
  bound : Facts
  lock : ∀ a, fixed a → bound a
  out : ∀ a, seen a → ¬fixed a
  closed : ∀ r, laws r → contains bound r.needs →
    ∃ a, r.gives = some a ∧ bound a ∧ ¬seen a
  clash : ∀ a, bound a → bound (-a) → seen a ∧ seen (-a)
  passive : ∀ o, options o → ¬bound o.trigger

variable {laws : Law Int → Prop} {options : Choice → Prop} {fixed seen : Facts}

/-- 给定一套包住所有可能派生的上界，逐项归纳只取下界。 -/
theorem bounded (u : Envelope laws options fixed seen) (row : Facts)
    (inside : ∀ a, row a → u.bound a) {a : Int}
    (d : Derived laws (fun t => fixed t ∨ row t) a) :
    u.bound a ∧ (seen a → row a) := by
  induction d with
  | input a h =>
    rcases h with y|y
    · exact ⟨u.lock _ y,fun s => (u.out _ s y).elim⟩
    · exact ⟨inside a y,fun _ => y⟩
  | step r a h g _ ih =>
    obtain ⟨b,k,p,n⟩ := u.closed r h (fun t w => (ih t w).1)
    cases Option.some.inj (g.symm.trans k)
    exact ⟨p,fun s => (n s).elim⟩

theorem realizes_all (u : Envelope laws options fixed seen) (row : Facts)
    (inside : ∀ a, row a → u.bound a) (clean : Replay.consistent row) :
    Extends laws options fixed seen row (Derived laws (fun t => fixed t ∨ row t)) := by
  have low := fun {x} (d : Derived laws (fun t => fixed t ∨ row t) x) =>
    bounded u row inside d
  refine ⟨canonical ?_,?_,?_,?_⟩
  · intro r h g ready
    obtain ⟨b,k,_⟩ := u.closed r h (fun t w => (low (ready t w)).1)
    cases g.symm.trans k
  · intro a yes no
    have s := u.clash _ (low yes).1 (low no).1
    exact clean a ((low yes).2 s.1) ((low no).2 s.2)
  · intro o active present
    exact False.elim (u.passive _ active (low present).1)
  · intro a s
    exact ⟨fun h => (low h).2 s,fun p => .input a (.inr p)⟩

/-- 任意其他候选的局部判断须在模型上满足投射与规则。该类也不能补回禁组。 -/
theorem exact_range {B : Type} (forbidden : Facts → Prop)
    (boxes : B → Envelope laws options fixed seen)
    (cover : ∀ r : Facts, (∀ a, r a → seen a) → ¬forbidden r →
      ∃ i, ∀ a, r a → (boxes i).bound a)
    (conflict : ∀ r m, Extends laws options fixed seen r m → ¬forbidden r)
    (row : Facts) (typed : ∀ a, row a → seen a) :
    (∃ m, Extends laws options fixed seen row m) ↔
    Replay.consistent row ∧ ¬forbidden row := by
  constructor
  · rintro ⟨m,ok⟩
    exact ⟨fun a h n => ok.2.1 a (ok.1.1 _ (.inr h)) (ok.1.1 _ (.inr n)),conflict row m ok⟩
  · rintro ⟨clean,good⟩
    obtain ⟨i,w⟩ := cover _ typed good
    exact ⟨_,realizes_all (boxes i) row w clean⟩

/-- 在固定受诊者及同一决定下，a,p 是腹满、腹痛，f,n 是脉浮原称、脉数原称，
c,u 是咳、小便利。下标使用报告所列同一版七书表的已绑定坐标。 -/
def blocked (row : Facts) :=
  (row 1469 ∧ row 24128 ∧ row 3289) ∨ (row 1469 ∧ row 24128 ∧ row 31898) ∨
  (row 3289 ∧ row 6917 ∧ row 24082)

def released (row : Facts) :=
  (¬row 1469 ∧ ¬row 3289) ∨ (¬row 1469 ∧ ¬row 6917) ∨ (¬row 1469 ∧ ¬row 24082) ∨
  (¬row 24128 ∧ ¬row 3289) ∨ (¬row 24128 ∧ ¬row 6917) ∨
  (¬row 24128 ∧ ¬row 24082) ∨ (¬row 3289 ∧ ¬row 31898)

theorem seven (r : Facts) : ¬blocked r ↔ released r := by
  unfold blocked released
  grind

theorem force {m : Facts} {g : Facts} (ok : fits laws g m) {xs : List Int} {y : Int}
    (rule : laws ⟨xs,some y⟩) (give : contains m xs) : m y := by
  obtain ⟨_,e,h⟩ := ok.2 _ rule give
  cases e
  exact h

theorem deny {m : Facts} {g : Facts} (ok : fits laws g m) {xs : List Int}
    (rule : laws ⟨xs,none⟩) (give : contains m xs) : False := by
  obtain ⟨_,e,_⟩ := ok.2 _ rule give
  contradiction

/-- 只需七条律。每个明给前件均按原表检查，未给不置反。 -/
theorem excludes {row m : Facts}
    (fullness : laws ⟨[1469,2503,24128],some 37037⟩)
    (wu : laws ⟨[3289],some 16562⟩) (rapid : laws ⟨[31898],some 16562⟩)
    (down : laws ⟨[16562,37037],none⟩) (floating : laws ⟨[2503,3289],some 34667⟩)
    (cough : laws ⟨[6917,24082],some 33957⟩)
    (sweat : laws ⟨[33957,34667],none⟩)
    (patient : fixed 2503) (ok : Extends laws options fixed seen row m) : ¬blocked row := by
  have h := ok.1
  have mp : m 2503 := h.1 _ (.inl patient)
  have inc : ∀ a, row a → m a := fun _ x => h.1 _ (.inr x)
  have need : row 1469 → row 24128 → m 37037 := by
    intro a b
    exact force h fullness (by simp [contains,inc _ a,inc _ b,mp])
  have stop : m 16562 → m 37037 → False := fun a b =>
    deny h down (by simp [contains,a,b])
  rintro (⟨a,b,f⟩|⟨a,b,n⟩|⟨f,c,u⟩)
  · exact stop (force h wu (by simp [contains,inc _ f])) (need a b)
  · exact stop (force h rapid (by simp [contains,inc _ n])) (need a b)
  · have x := force h cough (by simp [contains,inc _ c,inc _ u])
    have y := force h floating (by simp [contains,mp,inc _ f])
    exact deny h sweat (by simp [contains,x,y])

/-- 选择任意一组可以自由明给肯否的观察。全肯定足以测出是否有禁组。 -/
theorem free_iff (menu : Facts) :
    (∀ r : Facts, (∀ a, r a → menu a) → ¬blocked r) ↔ released menu := by
  rw [←seven]
  constructor
  · exact fun h => h menu (fun _ => id)
  · intro h r sub b
    apply h
    unfold blocked at *
    rcases b with ⟨a,p,f⟩|⟨a,p,n⟩|⟨f,c,u⟩
    · exact .inl ⟨sub _ a,sub _ p,sub _ f⟩
    · exact .inr (.inl ⟨sub _ a,sub _ p,sub _ n⟩)
    · exact .inr (.inr ⟨sub _ f,sub _ c,sub _ u⟩)

def tests (n : Nat) := List.range n
def total (n : Nat) : Nat :=
  (((tests n).flatMap fun a => (tests n).flatMap fun p =>
    (tests n).flatMap fun f => (tests n).flatMap fun z =>
    (tests n).flatMap fun c => (tests n).filter fun u =>
      !((a==1 && p==1 && (f==1 || z==1)) || (f==1 && c==1 && u==1)))).length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem enumerated :
    total 2 = 46 ∧ total 3 = 660 ∧ total 2 * 2^16 = 3014656 ∧
    total 3 * 3^16 = 28410835860 := by decide

/-- 拆开腹诊、脉象和咳溲三组。中间的脉象在此兼容性问题中恰有三类。 -/
def interfaceCode (f n : Bool) := if f then 2 else if n then 1 else 0
abbrev possible (ab f n cu : Bool) := ¬(ab ∧ (f ∨ n)) ∧ ¬(f ∧ cu)

theorem three (f n g z : Bool) :
    interfaceCode f n = interfaceCode g z ↔
      ∀ a c : Bool, possible a f n c ↔ possible a g z c := by
  cases f <;> cases n <;> cases g <;> cases z <;> decide

theorem lower {X : Type} (code : Bool → Bool → X)
    (readout : X → Bool → Bool → Prop)
    (ok : ∀ f n a c, readout (code f n) a c ↔ possible a f n c) (f n g z : Bool)
    (eq : code f n = code g z) : interfaceCode f n = interfaceCode g z := by
  apply (three f n g z).mpr
  intro a c
  rw [←ok,←ok,eq]

theorem two_free : (∀ a p f n c u : Bool,
    (a = false ∨ p = false ∨ (f = false ∧ n = false)) →
    (f = false ∨ c = false ∨ u = false) →
    possible (a && p) f n (c && u)) := by decide

/-- f、n 只指脉名的肯定记录。direct 为真时脉浮直接给最终许可，
    否则只问合读表在相同 22 项上的可扩充性。未记和明否只在此问同答。 -/
def panelFor (direct : Bool) (x : (Bool × Bool) × (Bool × Bool)) :=
  possible x.2.1 x.1.1 x.1.2 (direct && x.2.2)

abbrev panel := panelFor true

def classes (direct : Bool) (x : Bool × Bool) :=
  if direct then interfaceCode x.1 x.2 else interfaceCode false (x.1 || x.2)

/-- 两表分别有三种和两种续答集合。证明不要求原记录相互独立。 -/
theorem least_for {C : Type} (direct : Bool) (k : Bool × Bool → C) :
    Core.Keeps (panelFor direct) Prod.fst Prod.snd k ↔
    ∀ x y, k x = k y → classes direct x = classes direct y := by
  rw [Core.rows_iff _ k (fun x => ⟨(false,false),by simp [panelFor,possible]⟩)]
  have test (x y : Bool × Bool) :
      (∀ b, panelFor direct (x,b) ↔ panelFor direct (y,b)) ↔
      classes direct x = classes direct y := by
    rcases x with ⟨f,n⟩
    rcases y with ⟨g,z⟩
    cases direct
    · simp only [panelFor, Prod.forall]
      cases f <;> cases n <;> cases g <;> cases z <;> decide
    · simp only [panelFor, Bool.true_and, classes, ↓reduceIte, Prod.forall]
      exact (three f n g z).symm
  simp only [test]

theorem least_panel {C : Type} (k : Bool × Bool → C) :
    Core.Keeps panel Prod.fst Prod.snd k ↔
    ∀ f n g z, k (f,n) = k (g,z) → interfaceCode f n = interfaceCode g z := by
  simp only [panel, least_for, Prod.forall, classes, ↓reduceIte]

/-- 合读允许的两类只答本次可补性。若编码还要兼答原表问题，恰须保留原三类。 -/
theorem two_readings {C : Type} (k : Bool × Bool → C) :
    (∀ d, Core.Keeps (panelFor d) Prod.fst Prod.snd k) ↔
    Core.Keeps panel Prod.fst Prod.snd k := by
  refine ⟨fun h => h true,fun h d => ?_⟩
  have refineCode (x y : Bool × Bool) :
      classes true x = classes true y → classes d x = classes d y := by
    rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;> cases d <;> decide
  exact (least_for d k).mpr fun x y e => refineCode x y ((least_for true k).mp h x y e)

end MedicalHarness.Unified.Interface
