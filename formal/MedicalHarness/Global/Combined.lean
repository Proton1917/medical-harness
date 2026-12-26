import MedicalHarness.Global.Coverage
import MedicalHarness.Global.Moisture
import MedicalHarness.Global.Books.SW
import MedicalHarness.Global.Books.LS
import MedicalHarness.Global.Books.NJ
import MedicalHarness.Global.Books.BC
import MedicalHarness.Studies.X02
import MedicalHarness.Studies.X07
import MedicalHarness.Studies.X10
import MedicalHarness.Studies.X13
import MedicalHarness.Studies.SH06C
import MedicalHarness.Studies.SH06A

/-! 共享量、必需的非空实例、解释开关与全体规则。数值与类属不能逐例换读。
同一份采纳表分别用于共同模型、分支可达和输入扩展。 -/
namespace MedicalHarness.Global.Combined
open MedicalHarness.Studies MedicalHarness.Prevention
open MedicalHarness.Global.Books

/-- 固定传本与试验前提，未启用的对应不能由模型擅自打开。 -/
structure Profile where
  alternate : Bool
  channel : String → Prop
  classes : Conflict.Membership → Bool
  inheritAvoidance : Prop
  names : String → Prop
  copy : Nat → Prop
  promote : BCCore.Claim → Prop
  originalTotal : Prop
  enforceSum : Prop
  equalNextDay : Prop

/-- 那些已共同核过的参数。X04 同一分类表还须容纳第四条可达实例。
容量的 24 分之一合计为一格；按正文原数和按分项校数是两条不同的要求。 -/
def Structure (p : Profile) :=
  (X19.localTables (X19.compare p.alternate) ∧ SW.Aligned p.alternate p.channel) ∧
  (∃ t : Conflict.Taxonomy, WB.liveTables t ∧
    (∀ k, p.classes k = true → Conflict.correspondence t k) ∧
    ∃ avoid, WB.avoidRule t.2 p.inheritAvoidance avoid) ∧
  (∃ v q m, BC.Joint p.names v ∧ BC.SameEntry p.copy v ∧ BC.LongTheory p.promote q ∧
    BCCore.Fits BC346.allRows m) ∧
  (∃ total, (p.originalTotal → total = NJ42.stated 16) ∧
            (p.enforceSum → total = (NJ42.capacities 16).sum ∧ total = LS30.capacity.sum)) ∧
  (p.equalNextDay → ∀ done remains, X20.nextSong done remains ↔ X20.nextJin done) ∧
  (∃ h, X02.joint h ∧ ¬h.ill true .spleen 2) ∧
  (∃ h, X02.joint h ∧ h.ill true .spleen 2)

theorem quantity_iff (raw add : Prop) :
    (∃ total, (raw → total = NJ42.stated 16) ∧
              (add → total = (NJ42.capacities 16).sum ∧ total = LS30.capacity.sum)) ↔
    ¬(raw ∧ add) := by
  constructor
  · rintro ⟨n,a,b⟩ ⟨r,h⟩
    have e := (a r).symm.trans (b h).2
    have k := X15.common_gap.2.1
    omega
  · intro no
    by_cases a : raw
    · exact ⟨_,fun _ => rfl,fun v => (no ⟨a,v⟩).elim⟩
    · exact ⟨_,fun r => (a r).elim,fun _ => ⟨rfl,X15.common_gap.1⟩⟩

theorem post_iff (merge : Prop) :
    (merge → ∀ done remains, X20.nextSong done remains ↔ X20.nextJin done) ↔ ¬merge :=
  ⟨fun h a => X20.witnesses.1.2 ((h a True True).mp X20.witnesses.1.1),
    fun h a => (h a).elim⟩

def Conditions (p : Profile) :=
  (¬p.channel "厥阴" ∧ ¬p.channel "太阴" ∧ (p.alternate = true → ¬p.channel "少阴")) ∧
  ((∃ k, p.classes k ≠ true) ∧ ¬p.inheritAvoidance) ∧
  ((∀ s ∈ BC.rejected, ¬p.names s) ∧ (¬p.copy 215 ∧ ¬p.copy 230) ∧
   ∀ q ∈ BC.longClaims, ¬p.promote q) ∧
  ¬(p.originalTotal ∧ p.enforceSum) ∧ ¬p.equalNextDay

theorem structural_iff (p : Profile) : Structure p ↔ Conditions p := by
  unfold Structure Conditions
  rw [SW.alignment_iff,WB.joined_iff,BC.joint_iff,quantity_iff,post_iff]
  exact ⟨fun h => ⟨h.1.2,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,
    fun h => ⟨⟨X19.local_consistency p.alternate,h.1⟩,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
      ⟨_,X02.prediction_open.1⟩,⟨_,X02.prediction_open.2⟩⟩⟩

/-- 原读保存正文总数。采用的计算分支按分项求和，原数仍作为独立观察可读。
仅要求三篇共同的三个阳经取相同血气。未将两个书名中的“温病”直接等同。 -/
def selectedProfile (original alt : Bool) : Profile where
  alternate := alt
  channel := fun k => k ∈ ["太阳","少阳","阳明"]
  classes := fun _ => false
  inheritAvoidance := False
  names := fun _ => False
  copy := fun _ => False
  promote := fun _ => False
  originalTotal := original = true
  enforceSum := original = false
  equalNextDay := False

theorem scoped_model (original alt : Bool) : Structure (selectedProfile original alt) := by
  apply (structural_iff _).mpr
  refine ⟨⟨by simp [selectedProfile], by simp [selectedProfile], fun _ => by simp [selectedProfile]⟩,
    ⟨⟨.exclusive,by simp [selectedProfile]⟩,id⟩, ⟨fun _ _ => id,⟨id,id⟩,fun _ _ => id⟩,?_,id⟩
  intro h
  exact Bool.noConfusion (h.1.symm.trans h.2)

theorem strict_refuted (p : Profile) (align : p.channel "厥阴" ∨ p.channel "太阴") :
    ¬Structure p := by
  intro h
  exact align.elim ((structural_iff _).mp h).1.1 ((structural_iff _).mp h).1.2.1

/-- 满足全部共用参数与每例所有已采用命题。构造的总赋值按输入取值，
    规则、参数及版本对每一例相同。没有在病例之间切换 p。 -/
def All {R A S : Type} (book : CorpusTheory R Profile (A → Prop))
    (p : Profile) (observed : S → A → Prop) :=
  Structure p ∧ ∃ m : S → A → Prop, ∀ s, book.Models p (m s) ∧ ∀ a, observed s a → m s a

theorem full_iff {R A S : Type} (book : CorpusTheory R Profile (A → Prop))
    (p : Profile) (observed : S → A → Prop) (compile : R → Joint.Law A → Prop)
    (sent : Joint.Law A → Prop)
    (both : ∀ q, sent q ↔ Joint.Active book p compile q)
    (faithful : ∀ r, book.accept p r → ∀ m, book.meaning p r m ↔
      ∀ q, compile r q → Joint.obey m q) :
    All book p observed ↔ Conditions p ∧ ∀ s, Joint.Safe sent (observed s) := by
  constructor
  · rintro ⟨p0,m,h⟩
    exact ⟨(structural_iff _).mp p0,fun s =>
      (Joint.corpus_iff book p compile sent both faithful _).mp ⟨m s,h s⟩⟩
  · rintro ⟨hp,h⟩
    refine ⟨(structural_iff _).mpr hp,fun s => Joint.Derived sent (observed s), ?_⟩
    intro s
    have ok := Joint.canonical (h s)
    exact ⟨(Joint.corpus_exact book p compile sent both faithful _).mpr ok.2,ok.1⟩

theorem strict_full {R A S : Type} (book : CorpusTheory R Profile (A → Prop))
    (p : Profile) (observed : S → A → Prop) (strong : ∀ channel, p.channel channel) :
    ¬All book p observed :=
  fun h => strict_refuted p (Or.inl (strong _)) h.1

/-- 使用原条件表的两个完备前件。51 条的“可”与 83 条的“不可”均按本次
    处置的最终判断时，任一容纳同次脉浮和咽喉干燥的解释必失败。 -/
theorem source_branches :
    (SH06A.readings.any (fun b => b.line == 339 && b.groups == [["脉浮"]] &&
      b.claim == "可发汗，宜麻黄汤")) ∧
    (SH06C.readings.any (fun b => b.line == 454 && b.groups == [["咽喉干燥"]] &&
      b.claim == "不可发汗")) := by decide

structure Decision where
  floating : Prop
  dry : Prop
  permits : Prop
  forbids : Prop

def sameAct (s : Decision) :=
  (s.floating → s.permits) ∧ (s.dry → s.forbids) ∧ (s.permits → ¬s.forbids)

theorem overlap_iff (floating dry : Prop) :
    (∃ m, sameAct m ∧ (m.floating ↔ floating) ∧ (m.dry ↔ dry)) ↔ ¬(floating ∧ dry) := by
  constructor
  · rintro ⟨_,⟨yes,no,norm⟩,a,b⟩ ⟨p,q⟩
    exact norm (yes (a.mpr p)) (no (b.mpr q))
  · intro h
    exact ⟨⟨floating,dry,floating,dry⟩,⟨id,id,fun p q => h ⟨p,q⟩⟩,Iff.rfl,Iff.rfl⟩

theorem uniform_refuted {Θ M : Type} (valid : Θ → Bool × Bool → M → Prop)
    (project : M → Decision) (uses : ∀ θ x m, valid θ x m →
      sameAct (project m) ∧ ((project m).floating ↔ x.1 = true) ∧ ((project m).dry ↔ x.2 = true)) :
    ¬Uniform (fun _ => True) valid :=
  Joint.nonuniform (true,true) trivial (fun θ m h =>
    (overlap_iff _ _).mp ⟨_,uses θ _ m h⟩ ⟨rfl,rfl⟩)

/-- 《医宗金鉴》的分层读法作为另一个模型。可汗之证保持可达；
禁令可以在具备一般指征时生效。两种解释绝不能共用原模型的强制结论。 -/
theorem indications_not_final (floating dry : Prop) :
    ∃ indication ban choice : Prop, (indication ↔ floating) ∧ (ban ↔ dry) ∧
      (choice ↔ indication ∧ ¬ban) ∧ (ban → ¬choice) :=
  ⟨floating,dry,floating ∧ ¬dry,Iff.rfl,Iff.rfl,Iff.rfl,fun b v => v.2 b⟩

end MedicalHarness.Global.Combined
