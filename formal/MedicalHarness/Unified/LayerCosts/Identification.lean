import MedicalHarness.Unified.Irredundance

namespace MedicalHarness.Unified.LayerCosts.Identification
open Global

/-- 只读原项时，任何一组问题的联合答案集都相同，故无法由该集合识别构造。 -/
theorem same_projection {A X K B : Type} (T : A → Prop) (p : X → A)
    (U : K → X → Prop) (same : ∀ k, ExactProjection T (U k) p) (q : A → B)
    {i j : K} (ne : i ≠ j) :
    ¬∃ d : (B → Prop) → K, ∀ k, d (Core.image (U k) (q ∘ p)) = k := by
  rintro ⟨d,read⟩
  have one k := (Core.image_eq (same k) q)
  exact ne ((read i).symm.trans ((congrArg d ((one i).trans (one j).symm)).trans (read j)))

variable {I A X : Type}

/-- 每个标记 i 允许从各出口共有的条件 C i 中移入任意子集。 -/
def valid (C k : I → A → Prop) := ∀ i a, k i a → C i a

/-- 对每个已选试验 x 读取整组最小隐值。原入口已激活且移入的条件都在，才有该标记。 -/
def answers (fire : X → I → Prop) (seen : X → A → Prop) (k : I → A → Prop) (x : X) (i : I) :=
  fire x i ∧ ∀ a, k i a → seen x a

/-- 识别所有移动方案，恰须每个条件都能在相应入口已激活时单独缺席。 -/
theorem recover_iff (C : I → A → Prop) (fire : X → I → Prop) (seen : X → A → Prop) :
    (∃ d : (X → I → Prop) → I → A → Prop, ∀ k, valid C k → d (answers fire seen k) = k) ↔
    ∀ i a, C i a → ∃ x, fire x i ∧ ¬seen x a ∧ ∀ b, C i b → b ≠ a → seen x b := by
  refine (Core.recover_iff (valid C) (answers fire seen) id).trans ?_
  constructor
  · intro determine i a member
    let less : I → A → Prop := fun j b => C j b ∧ ¬(j=i ∧ b=a)
    apply Classical.byContradiction
    intro no
    have equal : answers fire seen C = answers fire seen less := by
      funext x j
      apply propext
      constructor
      · exact fun h => ⟨h.1,fun b m => h.2 b m.1⟩
      · rintro ⟨active,yes⟩
        refine ⟨active,fun b hb => ?_⟩
        by_cases e : j=i ∧ b=a
        · obtain ⟨rfl,rfl⟩ := e
          exact Classical.byContradiction fun miss =>
            no ⟨x,active,miss,fun c hc diff => yes c ⟨hc,fun eq => diff eq.2⟩⟩
        · exact yes b ⟨hb,e⟩
    have same : C = less := determine C less (fun _ _ h => h) (fun _ _ h => h.1) equal
    have miss : less i a := (congrFun (congrFun same i) a) ▸ member
    exact miss.2 ⟨rfl,rfl⟩
  · intro test k l hk hl equal
    have incl (u v : I → A → Prop) (ok : valid C u) (ok' : valid C v)
        (e : answers fire seen u = answers fire seen v) (i a) (m : u i a) : v i a := by
      obtain ⟨x,active,miss,others⟩ := test i a (ok i a m)
      apply Classical.byContradiction
      intro absent
      have yes : answers fire seen v x i :=
        ⟨active,fun b hb => others b (ok' i b hb) (fun eq => absent (eq ▸ hb))⟩
      rw [← e] at yes
      exact miss (yes.2 a m)
    funext i a
    exact propext ⟨incl k l hk hl equal i a,incl l k hl hk equal.symm i a⟩

end MedicalHarness.Unified.LayerCosts.Identification

namespace MedicalHarness.Unified.LayerCosts.Shift
open Irredundance Irredundance.Factor

variable {A I J X : Type}

/-- 每个入口可以选取不同的附加前件。所有入口都已检查的部分还可从出口删掉。
    逐次允许任意固定的其余赋值，出口判断可以是显项，也可以是假。 -/
theorem move (v : Val A) (entry extra : I → Val A) (guard : J → Val A)
    (remove : Val A) (answer : J → Prop)
    (inside : ∀ i j, sub (extra i) (guard j)) (shared : ∀ i, sub remove (extra i)) :
    (∀ i j, sub (entry i) v → sub (guard j) v → answer j) ↔
    ∃ mark : Prop, (∀ i, sub (entry i) v → sub (extra i) v → mark) ∧
      ∀ j, mark → (∀ a, guard j a → ¬remove a → v a) → answer j := by
  constructor
  · intro all
    refine ⟨∃ i, sub (entry i) v ∧ sub (extra i) v, fun i x y => ⟨i,x,y⟩, ?_⟩
    rintro j ⟨i,x,y⟩ rest
    apply all i j x
    intro a h
    by_cases m : remove a
    · exact y a (shared i a m)
    · exact rest a h m
  · rintro ⟨mark,start,finish⟩ i j x y
    exact finish j (start i x (fun a m => y a (inside i j a m))) (fun a h _ => y a h)

variable {K : I → Type} {D : (i : I) → K i → Type}

def leastMark (arm : (i : I) → (k : K i) → D i k → X → Prop)
    (choice : (i : I) → (k : K i) → D i k) (i : I) (v : X) :=
  ∃ k, arm i k (choice i k) v

/-- 第一族见证区分两个标记，与各自的条件选择无关。
    第二族只开一条入口，用于区分这条入口的不同选择。 -/
theorem distinct (valid : X → Prop) (arm : (i : I) → (k : K i) → D i k → X → Prop)
    (tags : ∀ i j, i ≠ j → ∃ v, valid v ∧ ∀ p q,
      ¬(leastMark arm p i v ↔ leastMark arm q j v))
    (choices : ∀ i k (a b : D i k), a ≠ b → ∃ v, valid v ∧
      (∀ l, l ≠ k → ∀ d, ¬arm i l d v) ∧ ¬(arm i k a v ↔ arm i k b v))
    (p q : (i : I) → (k : K i) → D i k) (rename : I → I)
    (same : ∀ v, valid v → ∀ i, leastMark arm p i v ↔ leastMark arm q (rename i) v) :
    rename = id ∧ p = q := by
  have fixed (i) : i = rename i := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,h,t⟩ := tags i (rename i) ne
    exact t p q (same v h i)
  refine ⟨funext fun i => (fixed i).symm,?_⟩
  funext i k
  apply Classical.byContradiction
  intro ne
  obtain ⟨v,h,alone,n⟩ := choices i k (p i k) (q i k) ne
  have single (r : (i : I) → (k : K i) → D i k) :
      leastMark arm r i v ↔ arm i k (r i k) v := by
    refine ⟨?_,fun w => ⟨k,w⟩⟩
    rintro ⟨l,e⟩
    by_cases eq : l=k
    · subst l
      exact e
    · exact (alone l eq _ e).elim
  have e := same v h i
  rw [←fixed i,single p,single q] at e
  exact n e

end MedicalHarness.Unified.LayerCosts.Shift
