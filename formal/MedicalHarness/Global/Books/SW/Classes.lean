import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Studies.SW31

/-! 《热论》受病、两感、病衰与《伤寒论》病类。对齐限于所选病程和观察。 -/
namespace MedicalHarness.Global.Books.SW.Classes
open MedicalHarness.Studies MedicalHarness.Studies.SWCore

/-- 复用旧题前十五行。取原行的全部输入时能推导，只留日数时正反都可。 -/
theorem day_open (r : Rule) (hr : r ∈ SW31.rules.take 15) :
    (∀ m, Valid SW31.rules r.needs m → m r.gives) ∧
    OpenAt SW31.rules (r.needs.filter (·.axis == .time)) r.gives := by
  have test : ∀ row ∈ SW31.rules.take 15,
      row.gives ∈ run SW31.rules row.needs ∧
      row.gives ∉ run SW31.rules (row.needs.filter (·.axis == .time)) := by decide
  exact ⟨entails.mpr (test r hr).1,undecided (test r hr).2⟩

/-- 《伤寒例》“当”所列相邻两日，按同一起点计算才有共同日次。
    即使把发病日限定在此范围，仍不能只据此确定对应哪一经。 -/
theorem two_windows (d : Nat) (lo : 2 ≤ d) (hi : d ≤ 6) :
    ∃ a b : Nat, 1 ≤ a ∧ a < b ∧ b ≤ 6 ∧ d ∈ [a,a+1] ∧ d ∈ [b,b+1] := by
  refine ⟨d-1,d,by omega,by omega,hi,?_,by simp⟩
  simp only [List.mem_cons, List.not_mem_nil]
  omega

/-- 取相同受病表现，甚至另给相同提纲表现。单向提纲容许有此病和无此病两种补全。
    结论限于所列前提，不排除别条另有明确判属。 -/
theorem headings_open {S : Type} (seen heading : List S) :
    ∃ signs : S → Prop, (∀ s ∈ seen, signs s) ∧
      ∀ member : Prop, member → ∀ s ∈ heading, signs s :=
  ⟨(· ∈ seen ++ heading),fun _ h => List.mem_append_left _ h,
    fun _ _ _ h => List.mem_append_right _ h⟩

/-- 《类经》提出阳阴合病即两感。单取此方向，不能从两感反推合病。
    一般的两类同属也未给出合病所需的齐病不传。 -/
theorem joint_reading :
    (∃ dual joint : Prop, dual ∧ ¬joint ∧ (joint → dual)) ∧
    (∃ dual joint : Prop, dual ∧ joint ∧ (joint → dual)) ∧
    (∃ together transmitted joint : Prop, together ∧ transmitted ∧ ¬joint ∧
      (joint ↔ together ∧ ¬transmitted)) :=
  ⟨⟨True,False,trivial,id,False.elim⟩,⟨True,True,trivial,trivial,id⟩,
   ⟨True,True,False,trivial,trivial,id,False.elim,fun h => h.2 trivial⟩⟩

/-- 第五日顺次少阴受病与第148条。仅对齐同次观察、同一起日、同一义项，
    并另准由受病判作相应病类时才加入正面判属。两边输入各自另给。 -/
def compatible (x y : Event) (swDay shDay : Nat)
    (ordered signs148 sameOrigin sameSense infer : Prop) :=
  ∃ member : Event → Prop,
    (ordered → swDay = 5 → swDay = shDay → sameOrigin → sameSense → infer → member x) ∧
    (signs148 → shDay ∈ [5,6] → ¬member y)

theorem fifth_iff (x y : Event) (d e : Nat) (a b origin sense infer : Prop) :
    compatible x y d e a b origin sense infer ↔
      ¬(x = y ∧ a ∧ d = 5 ∧ d = e ∧ b ∧ e ∈ [5,6] ∧ origin ∧ sense ∧ infer) := by
  constructor
  · rintro ⟨m,p,n⟩ ⟨rfl,ha,hd,de,hb,he,ho,hs,hi⟩
    exact n hb he (p ha hd de ho hs hi)
  · intro h
    exact ⟨fun z => x = z ∧ a ∧ d = 5 ∧ d = e ∧ origin ∧ sense ∧ infer,
      fun ha hd de ho hs hi => ⟨rfl,ha,hd,de,ho,hs,hi⟩,
      fun hb he ⟨eq,ha,hd,de,ho,hs,hi⟩ => h ⟨eq,ha,hd,de,hb,he,ho,hs,hi⟩⟩

theorem fifth_models (x : Event) :
    compatible x x 5 5 True True True True False ∧
    ¬compatible x x 5 5 True True True True True ∧
    compatible x x 6 6 True True True True True ∧
    compatible x { x with occurrence := x.occurrence+1 } 5 5 True True True True True := by
  simp [fifth_iff]
  intro h
  have he := congrArg Event.occurrence h
  simp at he

end MedicalHarness.Global.Books.SW.Classes
