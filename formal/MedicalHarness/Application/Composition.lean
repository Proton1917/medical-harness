import MedicalHarness.Unified.RecipeFactors
import MedicalHarness.Studies.WB01G

/-! 每个方案同时指定药位、制备、服法、时点和复察分支。作用的支持可依赖整方。 -/
namespace MedicalHarness.Application.Composition
open MedicalHarness.Unified MedicalHarness.Global

variable {A B D G R I V : Type}

/-- 可行性与作用覆盖共用同一份证据。 -/
def fits (C : A → Prop) (H : A → G → Prop) (goals : G → Prop) (a : A) :=
  C a ∧ ∀ g, goals g → H a g

/-- 先按骨架求解，再补开放量。前提要求在允许量域上可行性与作用确实不变，
    而且每个保留的骨架至少有一组可用量。保留全部只读骨架的检验。 -/
theorem parameter_family (legal : A → D → Prop) (C : A → Prop) (H : A → G → Prop)
    (whole : A × D → Prop) (action : A × D → G → Prop)
    (lift : ∀ a, C a → ∃ d, legal a d)
    (scope : ∀ a d, whole (a,d) ↔ C a ∧ legal a d)
    (stable : ∀ a d, legal a d → action (a,d) = H a) (goals : G → Prop) :
    ∀ e, Reachable (fits C H goals) e ↔
      Reachable (fits whole action goals) (e ∘ Prod.fst) := by
  apply (Core.all_tests _ _ _).mp
  apply Core.projection
  · rintro ⟨a,d⟩ ⟨ok,all⟩
    obtain ⟨c,l⟩ := (scope a d).mp ok
    rw [stable a d l] at all
    exact ⟨c,all⟩
  · rintro a ⟨c,all⟩
    obtain ⟨d,l⟩ := lift a c
    exact ⟨(a,d),⟨(scope a d).mpr ⟨c,l⟩,by rw [stable a d l]; exact all⟩,rfl⟩

/-- 从各窗口能否无误判定整方，恰取决于每一份不合格方案能否被某个窗口单独排除。
    包括用单味、两两投影判断整方和额外检查工序两种情形。 -/
theorem local_iff (view : I → A → V) (ok : A → Prop) :
    RecipeFactors.Join view ok = ok ↔
    ∀ a, ¬ok a → ∃ i, ∀ b, ok b → view i b ≠ view i a := by
  constructor
  · intro eq a bad
    apply Classical.byContradiction
    intro no
    apply bad
    rw [← eq]
    intro i
    apply Classical.byContradiction
    intro missing
    exact no ⟨i,fun b h e => missing ⟨b,h,e⟩⟩
  · intro separate
    funext a
    apply propext
    refine ⟨fun h => ?_,fun ha i => ⟨a,ha,rfl⟩⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,hi⟩ := separate a bad
    obtain ⟨b,hb,e⟩ := h i
    exact hi b hb e

/-- 替换后的每一种复察结果都需由一张整方覆盖原方案的整组作用。
    反向也成立时，任意要求下的复察答案集都不变。 -/
theorem substitution_iff (C : A → Prop) (H : A → G → Prop) (read : A → R)
    (C' : B → Prop) (H' : B → G → Prop) (read' : B → R) :
    (∀ goals r, Core.image (fits C H goals) read r →
      Core.image (fits C' H' goals) read' r) ↔
    ∀ a, C a → ∃ b, C' b ∧ read' b = read a ∧ ∀ g, H a g → H' b g := by
  constructor
  · intro preserve a ha
    obtain ⟨b,⟨hb,covers⟩,eq⟩ :=
      preserve (H a) (read a) ⟨a,⟨ha,fun _ h => h⟩,rfl⟩
    exact ⟨b,hb,eq,covers⟩
  · rintro replace goals _ ⟨a,⟨ha,all⟩,rfl⟩
    obtain ⟨b,hb,eq,covers⟩ := replace a ha
    exact ⟨b,⟨hb,fun g h => covers g (all g h)⟩,eq⟩

/-- 《温病条辨·上焦篇》五一条。两支都可进入同一加法，缺药位所据目标则不能触发。 -/
theorem juice_branches :
    let p := MedicalHarness.Studies.WB01G.paths
    let ask := MedicalHarness.Studies.WBCore.answers
    ask p[3] ["但热不寒","舌干","口渴"] = ["瘅疟、五汁饮"] ∧
    ask p[4] ["微寒多热","舌干","口渴"] = ["瘅疟、五汁饮"] ∧
    ask p[5] ["五汁饮","欲清表热"] = ["加竹叶连翘"] ∧
    ask p[5] ["五汁饮"] = [] := by decide

end MedicalHarness.Application.Composition
