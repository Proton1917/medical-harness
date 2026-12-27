import MedicalHarness.Unified.LayerCosts.Cases.AlphaTrials
import MedicalHarness.Unified.LayerCosts.Cases.LinkBase
import MedicalHarness.Unified.LayerCosts.Cases.MData

/-! 甲、丙共用 26 个可能重合位置。按原候选中的实际律计数。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight Tight.Expanded
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {B R : Type} {rs : List (Clause Int B)} {r : Clause Int B}
    {hidden : Val B → Prop} {p : Fin 5 → Group Int Int R} {g : Arcs}
    {law : R → Clause Int B}

def credits : List Nat :=
  [23694,23696,23697,23700,23701,23704,24557,24559,24560,24563,25337,25354,
   26773,26774,26776,27304,27305,27306,27307,27309,
   23776,27038,27040,27041,27042,27044]

theorem credit_count : credits.length = 26 ∧ credits.Nodup ∧ ∀ i ∈ credits, i ∈ M409.ids :=
  by decide +kernel

theorem reader_paid (m : M409.Assignment rs) : Reader.probe.pays rs (m.pick 25193) := by
  have eq : (M409.row 25193).probe = Reader.probe := by
    have shape : (M409.row 25193).probe =
        ⟨val [2503,33829,33831,35979],some 33825,fun x => (35979 : Int) ≠ 0 ∧ x = 35979⟩ :=
      rfl
    rw [shape]
    simp only [Reader.probe,Probe.mk.injEq]
    refine ⟨?_,True.intro,?_⟩
    · funext x
      simp [Direct.K,put,val,or_assoc]
    · funext x
      simp
  rw [←eq]
  exact (m.paid 25193 (by decide +kernel)).pays

def Path (s : Sheet) (rs : List (Clause Int B)) (t : Clause Int B) :=
  ∃ a, s.block.Uses rs t a

def Base (rs : List (Clause Int B)) (t : Clause Int B) :=
  Path alpha rs t ∨ Path gamma rs t ∨ LeftCharge rs t

def Paid (rs : List (Clause Int B)) (t : Clause Int B) :=
  Base rs t ∨
  (∃ i ∈ ([33830,33831,34973] : Terms), Scope.Pays source rs (Direct.readRange i) t) ∨
  (t.gives = some (.inl 33825) ∧ vis t Hidden.point ∧ hid t (H rs Hidden.point)) ∨
  ∃ z, t.gives = some (.inr z) ∧ Reader.Need alpha.block rs (val star) t z

/-- 不预设候选没有重复律。只收取有见证的实际律，每条收一次。 -/
theorem collect (rs : List (Clause Int B)) (q : Clause Int B → Prop) :
    ∃ l : List (Clause Int B), l.Nodup ∧ ∀ t, t ∈ l ↔ t ∈ rs ∧ q t := by
  induction rs with
  | nil => exact ⟨[],List.nodup_nil,by simp⟩
  | cons r rs ih =>
    obtain ⟨l,nd,mem⟩ := ih
    by_cases take : q r ∧ r ∉ l
    · refine ⟨r :: l,List.nodup_cons.mpr ⟨take.2,nd⟩,fun t => ?_⟩
      rw [List.mem_cons,List.mem_cons,mem,or_and_right]
      exact or_congr ⟨fun h => ⟨h,h.symm ▸ take.1⟩,And.left⟩ Iff.rfl
    refine ⟨l,nd,fun t => ?_⟩
    rw [List.mem_cons,or_and_right]
    refine ⟨fun h => .inr ((mem t).mp h),?_⟩
    rintro (⟨rfl,yes⟩|h)
    · exact Classical.byContradiction fun no => take ⟨yes,no⟩
    exact (mem t).mpr h

/-- 按实际律记录列组与费用，共用升弧也保留重数。 -/
structure Book (rs : List (Clause Int B)) (law : R → Clause Int B)
    (g : Arcs) (p : Fin 5 → Group Int Int R) : Prop where
  ok : Plan g p
  cost : ∀ l : List (Clause Int B), l.Nodup → (∀ t ∈ rs, Path alpha rs t → t ∈ l) →
    g.length + sum (fun j => (p j).cost) ≤ l.length
  active : ∀ a ∈ (p 0).exits 33825, (p 0).start a = alpha.block.start rs (law a)
  minus : Hidden.Negative alpha.block rs law p

theorem subtotal (e : Exact rs source Replay.consistent hidden) (book : Book rs law g p)
    {l : List (Clause Int B)} (cover : ∀ t ∈ rs, Base rs t → t ∈ l) :
    g.length + sum (fun j => (p j).cost) + 7 + 1 ≤ l.length := by
  obtain ⟨a,ndA,ma⟩ := collect rs (Path alpha rs)
  obtain ⟨c,ndC,mc⟩ := collect rs (Path gamma rs)
  have fee := book.cost a ndA fun t h u => (ma t).mpr ⟨h,u⟩
  obtain ⟨v,n,_⟩ := network e gamma_valid
  have small := n.cost c [] fun t h x u => .inl ((mc t).mpr ⟨h,x,u⟩)
  have lower := seven n.covers
  obtain ⟨t,mem,leftPay,_⟩ := first e
  have nd : (t :: (a ++ c)).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_append.mp h with ha|hc
      · obtain ⟨_,x,u⟩ := (ma _).mp ha
        exact leftPay.apart mem (.inl rfl) u
      obtain ⟨_,x,u⟩ := (mc _).mp hc
      exact leftPay.apart mem (.inr rfl) u
    refine List.nodup_append.mpr ⟨ndA,ndC,?_⟩
    rintro x h _ k rfl
    obtain ⟨m,_,u⟩ := (ma _).mp h
    obtain ⟨_,_,w⟩ := (mc _).mp k
    exact separate m u w
  have inc : ∀ x ∈ t :: (a ++ c), x ∈ l := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|k
    · exact cover _ mem (.inr (.inr leftPay))
    rcases List.mem_append.mp k with ha|hc
    · obtain ⟨m,u⟩ := (ma _).mp ha
      exact cover x m (.inl u)
    obtain ⟨m,u⟩ := (mc _).mp hc
    exact cover x m (.inr (.inl u))
  have bound := count (ys := l) nd Eq (fun x h => ⟨_,inc x h,rfl⟩)
    (fun _ _ _ _ _ u w => u.trans w.symm)
  simp only [List.length_nil,List.length_cons,List.length_append] at small bound
  omega

/-- 上述 26 个实际位置均被路径或 36155 的首步占用，且甲恰好用尽 25 条。 -/
def Full (rs : List (Clause Int B)) (m : M409.Assignment rs)
    (g : Arcs) (p : Fin 5 → Group Int Int R) :=
  g.length + sum (fun j => (p j).cost) = 25 ∧ ∀ i ∈ credits, Base rs (m.pick i)

/-- 占满预算时只需查抽取出的真实律。对其他候选律无任何位置约束。 -/
structure Routing (rs : List (Clause Int B)) (m : M409.Assignment rs)
    (law : R → Clause Int B) (g : Arcs) (p : Fin 5 → Group Int Int R) : Prop where
  overlap : ∀ t ∈ m.list, Base rs t → t ∈ credits.map m.pick
  readers : Full rs m g p → ∀ i ∈ ([33830,33831,34973] : Terms), ∀ t ∈ rs, t ∈ m.list ∨ Base rs t →
    Scope.Pays source rs (Direct.readRange i) t → t = m.pick 25193
  outlet : Full rs m g p → ∀ t ∈ rs, t ∈ m.list ∨ Base rs t → t.gives = some (.inl 33825) →
    vis t Hidden.point → hid t (H rs Hidden.point) →
    t = m.pick 25193 ∨ ∃ a ∈ (p 0).exits 33825, law a = t
  assigned : Full rs m g p → ∀ t ∈ rs, t ∈ m.list ∨ Base rs t → ∀ z, t.gives = some (.inr z) →
    Reader.Need alpha.block rs (val star) t z → Hidden.Slot alpha.block rs law g p t z

theorem eight (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (book : Book rs law g p) (route : Routing rs m law g p) :
    ∃ extra : List (Clause Int B), extra.Nodup ∧ extra ⊆ rs ∧ (∀ t ∈ extra, t ∉ m.list) ∧
      8 ≤ extra.length ∧ ∀ t ∈ extra, Paid rs t := by
  obtain ⟨l,nd,mem⟩ := collect rs (fun t => Paid rs t ∧ t ∉ m.list)
  refine ⟨l,nd,fun _ h => ((mem _).mp h).1,fun _ h => ((mem _).mp h).2.2,?_,
    fun _ h => ((mem _).mp h).2.1⟩
  apply Classical.byContradiction
  intro short
  let core := l.filter fun t => decide (Base rs t)
  have part : core.length ≤ l.length := List.length_filter_le _ _
  let taken := (credits.map m.pick).filter fun t => decide (Base rs t)
  have sizes : (credits.map m.pick).length = 26 := by rw [List.length_map,credit_count.1]
  have cap : taken.length ≤ (credits.map m.pick).length := List.length_filter_le _ _
  have cover (t) (h : t ∈ rs) (u : Base rs t) : t ∈ core ++ taken := by
    by_cases old : t ∈ m.list
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨route.overlap t old u,decide_eq_true u⟩))
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr
      ⟨(mem _).mpr ⟨h,.inl u,old⟩,decide_eq_true u⟩))
  have total := subtotal e book cover
  rw [List.length_append] at total
  have low := (optimal book.ok).1
  have budget : g.length + sum (fun j => (p j).cost) ≤ 25 := by omega
  have full : Full rs m g p := by
    refine ⟨by omega,?_⟩
    intro i hi
    have eq : taken = credits.map m.pick := List.Sublist.eq_of_length List.filter_sublist (by omega)
    have inside : m.pick i ∈ taken := eq.symm ▸ List.mem_map.mpr ⟨i,hi,rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp inside).2
  have all (t) (h : t ∈ rs) (w : Paid rs t) : t ∈ m.list ∨ Base rs t := by
    by_cases old : t ∈ m.list
    · exact .inl old
    have hl := (mem _).mpr ⟨h,w,old⟩
    have eql : core = l := List.Sublist.eq_of_length List.filter_sublist (by omega)
    rw [←eql] at hl
    exact .inr (of_decide_eq_true (List.mem_filter.mp hl).2)
  have only (i) (hi : i ∈ ([33830,33831,34973] : Terms)) :
      Direct.Sole rs (Direct.K i) 35979 33825 (m.pick 25193) :=
    Direct.sole_of_range direct hi fun t h =>
      route.readers full i hi t h.mem (all t h.mem (.inr (.inl ⟨i,hi,h⟩))) h
  have charges : Hidden.Charges alpha.block rs law p (m.pick 25193) :=
    ⟨fun t h a v w => route.outlet full t h (all t h (.inr (.inr (.inl ⟨a,v,w⟩)))) a v w,
      book.active,book.minus⟩
  obtain ⟨t,h,z,head,need,missing⟩ := Reader.extra e direct indirect
    (m.mem 25193 (by decide +kernel)) (reader_paid m) only charges book.ok budget
  exact missing (route.assigned full t h (all t h (.inr (.inr (.inr ⟨z,head,need⟩)))) z head need)

end MedicalHarness.Unified.LayerCosts.Alpha
