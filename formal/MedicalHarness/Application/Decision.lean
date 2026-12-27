import MedicalHarness.Unified.Core
import MedicalHarness.Application.Obstruction

/-! 方案和投影的量词次序。T 是病史解释域，R x a 是在同一解释 x 下
    经审查有依据的完整决定。没有决定的解释仍属于 T。 -/
namespace MedicalHarness.Application.Decision
open MedicalHarness.Unified MedicalHarness.Global

universe u v w s i
variable {X : Type u} {A : Type v} {B : Type w} {K : Type s}
variable (T : X → Prop) (R : X → A → Prop)

def shared (a : A) := Possible T ∧ ∀ x, T x → R x a
def gap (x : X) := T x ∧ ¬∃ a, R x a

/-- 任何汇总都同时带回解释域。若上游只保留有方的解释，准确的条件就是没有缺口。 -/
theorem domain_iff :
    ExactProjection T (fun z : X × A => T z.1 ∧ R z.1 z.2) Prod.fst ↔
      ¬∃ x, gap T R x := by
  constructor
  · rintro h ⟨x,t,n⟩
    obtain ⟨⟨y,a⟩,⟨_,r⟩,rfl⟩ := (h x).mp t
    exact n ⟨a,r⟩
  · intro h
    apply Core.projection
    · exact fun z hz => hz.1
    · intro x t
      have someA : ∃ a, R x a := Classical.byContradiction fun n => h ⟨x,t,n⟩
      obtain ⟨a,r⟩ := someA
      exact ⟨(x,a),⟨t,r⟩,rfl⟩

/-- 传递一个中间读数，把有相同读数的解释允许的全部后段接回来。 -/
def stitch (k : X → K) (x : X) (a : A) :=
  T x ∧ ∃ y, T y ∧ k y = k x ∧ R y a

theorem no_loss (k : X → K) (x : X) (a : A) (t : T x) (r : R x a) :
    stitch T R k x a := ⟨t,x,t,rfl,r⟩

/-- 若末端还核验 C，则只须排除能穿过 C 的误接。允许不同解释的未审方案不同。 -/
theorem reviewed_iff (k : X → K) (C : X → A → Prop) :
    (∀ x a, (stitch T R k x a ∧ C x a) ↔ T x ∧ R x a ∧ C x a) ↔
      ∀ x y a, T x → T y → k x = k y → R y a → C x a → R x a := by
  constructor
  · exact fun h x y a hx hy e r c => ((h x a).mp ⟨⟨hx,y,hy,e.symm,r⟩,c⟩).2.1
  · intro h x a
    constructor
    · rintro ⟨⟨hx,y,hy,e,r⟩,c⟩
      exact ⟨hx,h x y a hx hy e.symm r c,c⟩
    · exact fun ⟨t,r,c⟩ => ⟨no_loss T R k x a t r,c⟩

theorem stitch_iff (k : X → K) :
    (∀ x a, stitch T R k x a ↔ T x ∧ R x a) ↔ Core.Determines T k R := by
  constructor
  · intro h x y hx hy e
    exact funext fun a => propext
      ⟨fun r => ((h y a).mp ⟨hy,x,hx,e,r⟩).2,
       fun r => ((h x a).mp ⟨hx,y,hy,e.symm,r⟩).2⟩
  · intro h x a
    refine ⟨?_,fun z => no_loss T R k x a z.1 z.2⟩
    rintro ⟨t,y,u,e,r⟩
    exact ⟨t,h y x u t e ▸ r⟩

/-- 有条件的补传需要分开的是有方向的误接对。一次采集可返回整组读数。 -/
theorem repair_iff {I : Type i} {Y : I → Type w} (k : X → K) (C : X → A → Prop)
    (o : (j : I) → X → Y j) (ask : I → Prop) :
    let key := fun x => (k x, fun j : {j // ask j} => o j.val x)
    (∀ x a, (stitch T R key x a ∧ C x a) ↔ T x ∧ R x a ∧ C x a) ↔
    ∀ x y a, T x → T y → k x = k y → R y a → C x a → ¬R x a →
      ∃ j, ask j ∧ o j x ≠ o j y := by
  dsimp only
  rw [reviewed_iff]
  constructor
  · intro h x y a hx hy e r c n
    apply Classical.byContradiction
    exact fun miss => n (h x y a hx hy (Prod.ext e (funext fun j =>
      Classical.byContradiction fun ne => miss ⟨j.val,j.property,ne⟩)) r c)
  · intro h x y a hx hy e r c
    apply Classical.byContradiction
    intro n
    obtain ⟨j,m,d⟩ := h x y a hx hy (Prod.mk.inj e).1 r c n
    exact d (congrFun (Prod.mk.inj e).2 ⟨j,m⟩)

section Labels
variable (p : A → B)

/-- 共同的制本一定给出共同的方名。 -/
theorem project (b : B) :
    Core.image (shared T R) p b → shared T (fun x => Core.image (R x) p) b := by
  rintro ⟨a,⟨someX,h⟩,rfl⟩
  exact ⟨someX,fun x t => ⟨a,h x t,rfl⟩⟩

def supports (b : B) (x : X) := T x ∧ Core.image (R x) p b

/-- 若任意追加资料后两种求交顺序都相同，则每个实际出现的名称必有一个
    在所有支持该名称的解释中都能用的制本。检验每个名称的最大支持域已足够。 -/
theorem all_contexts_iff :
    (∀ S : X → Prop, (∀ x, S x → T x) →
      Core.image (shared S R) p = shared S (fun x => Core.image (R x) p)) ↔
    (∀ b, Possible (supports T R p b) →
      ∃ a, p a = b ∧ ∀ x, supports T R p b x → R x a) := by
  constructor
  · intro h b live
    have hb : shared (supports T R p b) (fun x => Core.image (R x) p) b :=
      ⟨live,fun _ z => z.2⟩
    rw [← h _ (fun _ z => z.1)] at hb
    obtain ⟨a,⟨_,all⟩,e⟩ := hb
    exact ⟨a,e,all⟩
  · intro h S sub
    funext b
    apply propext
    refine ⟨project S R p b,?_⟩
    rintro ⟨⟨x,s⟩,members⟩
    obtain ⟨a,e,u⟩ := h b ⟨x,sub x s,members x s⟩
    exact ⟨a,⟨⟨x,s⟩,fun y hy => u y ⟨sub y hy,members y hy⟩⟩,e⟩

/-- 在给定的支持域上，名称的逆向提升被极小无共同细案组恰好阻断。
    某一行的同名制本有限就能从任意大解释域提取有限证据。 -/
theorem failed_lift (b : B) (present : shared T (fun x => Core.image (R x) p) b)
    (x : X) (hx : T x) (catalog : List A)
    (complete : ∀ a, R x a → p a = b → a ∈ catalog) :
    ¬Core.image (shared T R) p b ↔
      ∃ U : X → Prop, (∀ y, U y → T y) ∧
        Obstruction.Minimal (fun y a => R y a ∧ p a = b) U ∧
        ∃ rows : List X, rows.length ≤ catalog.length + 1 ∧ ∀ y, U y → y ∈ rows := by
  let ok := fun y a => R y a ∧ p a = b
  constructor
  · intro no
    apply Obstruction.finite_anchor ok T x hx catalog (fun a h => complete a h.1 h.2)
    rintro ⟨a,h⟩
    exact no ⟨a,⟨present.1,fun y t => (h y t).1⟩,(h x hx).2⟩
  · rintro ⟨U,sub,h,_⟩ ⟨a,⟨_,w⟩,e⟩
    exact h.1.2 ⟨a,fun y u => ⟨w y (sub y u),e⟩⟩

end Labels
end MedicalHarness.Application.Decision
