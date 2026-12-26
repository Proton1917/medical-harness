import MedicalHarness.Global.Interpretation.Regions
import MedicalHarness.Global.Joint
import MedicalHarness.Global.Solver.Regions

/-! 跨背景结论以带有背景标识的模型为论域。未检查、配置矛盾、给定输入矛盾
    与相容模型中的分歧分开。允许的解释及输入在查询前给定。 -/
namespace MedicalHarness.Global.Interpretation.Robustness

variable {I M N A : Type}

def Models (allowed : I → Prop) (theory : I → Theory M) : Theory (I × M) :=
  fun z => allowed z.1 ∧ theory z.1 z.2

def Query (q : I → M → Prop) (z : I × M) := q z.1 z.2

def AllChecked (allowed checked : I → Prop) :=
  ∀ i, allowed i → checked i

def Robust (allowed checked : I → Prop) (theory : I → Theory M) (q : I → M → Prop) :=
  AllChecked allowed checked ∧ Forced (Models allowed theory) (Query q)

theorem possible_iff (allowed : I → Prop) (theory : I → Theory M) :
    Possible (Models allowed theory) ↔ ∃ i, allowed i ∧ Possible (theory i) :=
  ⟨fun ⟨⟨i,m⟩,on,h⟩ => ⟨i,on,m,h⟩,fun ⟨i,on,m,h⟩ => ⟨(i,m),on,h⟩⟩

theorem reachable_iff (allowed : I → Prop) (theory : I → Theory M) (q : I → M → Prop) :
    Reachable (Models allowed theory) (Query q) ↔
    ∃ i, allowed i ∧ Reachable (theory i) (q i) :=
  ⟨fun ⟨⟨i,m⟩,⟨on,h⟩,k⟩ => ⟨i,on,m,h,k⟩,fun ⟨i,on,m,h,k⟩ => ⟨(i,m),⟨on,h⟩,k⟩⟩

theorem robust_iff (allowed checked : I → Prop) (theory : I → Theory M) (q : I → M → Prop) :
    Robust allowed checked theory q ↔ AllChecked allowed checked ∧
      (∃ i, allowed i ∧ Possible (theory i)) ∧
      ∀ i, allowed i → Possible (theory i) → Forced (theory i) (q i) := by
  constructor
  · rintro ⟨done,h,p⟩
    exact ⟨done,(possible_iff _ _).mp h,
      fun i a m => ⟨m,fun x hx => p (i,x) ⟨a,hx⟩⟩⟩
  · rintro ⟨done,some,all⟩
    exact ⟨done,(possible_iff _ _).mpr some,
      fun ⟨i,x⟩ h => (all i h.1 ⟨x,h.2⟩).2 x h.2⟩

theorem unchecked_blocks {allowed checked : I → Prop} {i : I}
    (admitCase : allowed i) (gap : ¬checked i) (theory : I → Theory M) (q : I → M → Prop) :
    ¬Robust allowed checked theory q :=
  fun h => gap (h.1 i admitCase)

theorem incompatible_not_forced {T : Theory M} (bad : ¬Possible T) (q : Theory M) :
    ¬Forced T q ∧ ¬Forced T (fun m => ¬q m) :=
  ⟨fun h => bad h.1,fun h => bad h.1⟩

theorem input_conflict {T input : Theory M} (base : Possible T)
    (bad : ¬Reachable T input) :
    Possible T ∧ ¬Possible (fun m => T m ∧ input m) := ⟨base,bad⟩

def Opposed (allowed : I → Prop) (theory : I → Theory M) (q : I → M → Prop) :=
  ∃ i j, allowed i ∧ allowed j ∧ i ≠ j ∧ Forced (theory i) (q i) ∧
    Forced (theory j) (fun m => ¬q j m)

/-- 目标的两个取值分别来自同一背景的双模型，或不同背景中的相反必然结论。
    二者可以同时出现，不能用跨背景分歧冒充每份背景自身都未定。 -/
theorem disagreement_iff (allowed : I → Prop) (theory : I → Theory M) (q : I → M → Prop) :
    Underdetermined (Models allowed theory) (Query q) ↔
      (∃ i, allowed i ∧ Underdetermined (theory i) (q i)) ∨ Opposed allowed theory q := by
  constructor
  · rintro ⟨⟨⟨i,x⟩,⟨a,u⟩,p⟩,⟨⟨j,y⟩,⟨b,v⟩,n⟩⟩
    by_cases same : ∃ k, allowed k ∧ Underdetermined (theory k) (q k)
    · exact .inl same
    right
    refine ⟨i,j,a,b,?_,⟨⟨x,u⟩,?_⟩,⟨⟨y,v⟩,?_⟩⟩
    · rintro rfl
      exact same ⟨_,a,⟨x,u,p⟩,y,v,n⟩
    · intro z h
      exact Classical.byContradiction fun k => same ⟨i,a,⟨x,u,p⟩,z,h,k⟩
    · exact fun z h k => same ⟨j,b,⟨z,h,k⟩,y,v,n⟩
  · rintro (⟨i,a,⟨x,u,p⟩,y,v,n⟩ | ⟨i,j,a,b,_,⟨⟨x,u⟩,p⟩,⟨⟨y,v⟩,n⟩⟩)
    · exact ⟨⟨(i,x),⟨a,u⟩,p⟩,⟨(i,y),⟨a,v⟩,n⟩⟩
    · exact ⟨⟨(i,x),⟨a,u⟩,p x u⟩,⟨(j,y),⟨b,v⟩,n y v⟩⟩

/-- 多个背景的辅助量分别可以消去。投影保留背景编号，禁止交换不同读法的见证。 -/
theorem project (allowed : I → Prop) (t : I → Theory M) (u : I → Theory N)
    (p : I → N → M) (correct : ∀ i, allowed i → ExactProjection (t i) (u i) (p i)) :
    ExactProjection (Models allowed t) (Models allowed u)
      (fun x => (x.1,p x.1 x.2)) := by
  rintro ⟨i,m⟩
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨n,k,e⟩ := (correct i a m).mp h
    exact ⟨(i,n),⟨a,k⟩,by simp [e]⟩
  · rintro ⟨⟨j,n⟩,⟨a,k⟩,e⟩
    change (j,p j n) = (i,m) at e
    cases e
    exact ⟨a,(correct i a _).mpr ⟨n,k,rfl⟩⟩

theorem strengthen {t u q : Theory M} (sub : ∀ m, u m → t m)
    (live : Possible u) (h : Forced t q) : Forced u q :=
  ⟨live,fun m k => h.2 m (sub m k)⟩

theorem positive_model (T q : Theory M) :
    Possible (fun m => T m ∧ q m) ↔ Reachable T q := Iff.rfl

/-- 为检验一个原子能否为假，添加单一拒绝条件。原子为假不要求显式的反面证据。 -/
theorem negative_model (rules : Joint.Law A → Prop) (given : A → Prop) (a : A) :
    Possible (Joint.fits (fun r => rules r ∨ r = ⟨[a],none⟩) given) ↔
      Reachable (Joint.fits rules given) (fun m => ¬m a) := by
  constructor
  · rintro ⟨m,g,h⟩
    refine ⟨m,⟨g,fun r k => h r (.inl k)⟩,fun k => ?_⟩
    obtain ⟨_,e,_⟩ := h _ (.inr rfl) (by simp [Joint.contains,k])
    contradiction
  · rintro ⟨m,⟨g,h⟩,n⟩
    refine ⟨m,g,?_⟩
    rintro r (k | rfl)
    · exact h r k
    · intro k
      exact False.elim (n (k a (by simp)))

/-- 收窄时只要求每个新模型有一个旧模型投影。反向扩展未必存在，
    因而只能把旧背景的必然结论传给相容的新背景，不能反向传递。 -/
theorem narrowing (t : Theory M) (u : Theory N) (p : N → M)
    (covered : ∀ y, u y → t (p y)) (q : Theory M) :
    (Reachable u (q ∘ p) → Reachable t q) ∧
    (Reachable u (fun y => ¬q (p y)) → Reachable t (fun x => ¬q x)) ∧
    (Possible u → Forced t q → Forced u (q ∘ p)) :=
  ⟨fun ⟨y,h,v⟩ => ⟨p y,covered y h,v⟩,
   fun ⟨y,h,v⟩ => ⟨p y,covered y h,v⟩,
   fun live claim => ⟨live,fun y h => claim.2 (p y) (covered y h)⟩⟩

/-- 在同一模型中见到一例，与每个相容模型都见到一例不同。
    各背景中都可取到一个正例也不能替代必然性。 -/
theorem possible_in_each_not_forced (i : I) :
    (∀ _ : I, Reachable (fun _ : Bool => True) (· = true)) ∧
    Underdetermined (Models (fun _ : I => True) (fun _ _ => True))
      (Query (fun _ v => v = true)) :=
  ⟨fun _ => ⟨true,trivial,rfl⟩,
   ⟨(i,true),⟨trivial,trivial⟩,rfl⟩,⟨(i,false),⟨trivial,trivial⟩,Bool.false_ne_true⟩⟩

end MedicalHarness.Global.Interpretation.Robustness
