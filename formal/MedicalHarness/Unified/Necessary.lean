import MedicalHarness.Global.Interpretation.Regions
import MedicalHarness.Unified.Irredundance

/-! 在已固定的前件下，分别考查可明给肯否的表现。
    允许域在加入医学推论前给出，不能把求解失败的资料事后删掉。 -/
namespace MedicalHarness.Unified.Necessary
open Global Global.Joint Global.Interpretation.Regions

variable {Q X C Θ : Type}

/-- 只在所选观察上给全肯否。病程、分类及其他观察均可留待补全。 -/
def pin (v : Q → Prop) : Evidence Q := ⟨v,fun i => ¬v i⟩

theorem pin_iff (v w : Q → Prop) : (pin v).Fits w ↔ w = v := by
  constructor
  · rintro ⟨yes,no⟩
    exact funext fun i => propext ⟨fun h =>
      Classical.byContradiction fun n => no i n h,yes i⟩
  · rintro rfl
    exact ⟨fun _ => id,fun _ => id⟩

/-- 允许的联合取值 D 可以含预先确定的词义或测法限制。
    M 表示满足固定前件及候选全部条件的模型，read 只取出有关表现。 -/
def covers (D : Region (Q → Prop)) (M : Region X) (read : X → Q → Prop) :=
  ∀ e : Evidence Q, (∃ v, D v ∧ e.Fits v) → ∃ x, M x ∧ e.Fits (read x)

theorem covers_iff (D : Region (Q → Prop)) (M : Region X) (read : X → Q → Prop) :
    covers D M read ↔ ∀ v, D v → ∃ x, M x ∧ read x = v := by
  constructor
  · intro h v hv
    obtain ⟨x,hx,p⟩ := h (pin v) ⟨v,hv,(pin_iff v v).mpr rfl⟩
    exact ⟨x,hx,(pin_iff _ _).mp p⟩
  · rintro h e ⟨v,hv,p⟩
    obtain ⟨x,hx,rfl⟩ := h v hv
    exact ⟨x,hx,p⟩

/-- 正反均可给证时，全域补全恰要求任何确定的联合限制都已由允许域蕴涵。
    反向用可实现的整个像作测试，不能把联合限制拆成逐项判断。 -/
theorem restriction_iff (D : Region (Q → Prop)) (M : Region X) (read : X → Q → Prop) :
    covers D M read ↔
      ∀ R : Region (Q → Prop), (∀ x, M x → R (read x)) → Included D R := by
  rw [covers_iff,Irredundance.boundary_iff M read D Eq (fun _ => rfl)
    (fun _ _ _ => Eq.trans)]
  exact ⟨fun h R => h R (fun _ _ e hr => e ▸ hr),fun h R _ => h R⟩

/-- 不同候选可在不同前件上排除不同联合取值。参数必须先固定。 -/
theorem no_uniform {A : C → Type} (D : ∀ c, Region (A c → Prop)) (M : Θ → C → Region X)
    (read : Θ → ∀ c, X → A c → Prop)
    (excluded : ∀ θ, ∃ c, ∃ R : Region (A c → Prop),
      (∀ x, M θ c x → R (read θ c x)) ∧ Outside (D c) R) :
    ¬∃ θ, ∀ c, covers (D c) (M θ c) (read θ c) := by
  rintro ⟨θ,h⟩
  obtain ⟨c,R,all,v,hv,no⟩ := excluded θ
  exact no ((restriction_iff _ _ _).mp (h c) R all v hv)

/-- 只保留一组表现中至少有一项，完全不指定是哪一项。
    未记时可选未被否定的一项，明否全部才足以排除。 -/
theorem one_of_iff (s : Region Q) (e : Evidence Q) :
    (∃ v, e.Fits v ∧ Overlap s v) ↔
      Disjoint e.negative e.positive ∧ ∃ i, s i ∧ ¬e.negative i := by
  constructor
  · rintro ⟨v,⟨p,n⟩,i,hs,hv⟩
    exact ⟨fun j h y => n j h (p j y),i,hs,fun h => n i h hv⟩
  · rintro ⟨d,i,hs,h⟩
    exact ⟨fun j => ¬e.negative j,
      ⟨fun j p n => d j n p,fun _ n f => f n⟩,i,hs,h⟩

/-- 只要求至少一项时，明否全部必冲突，任少一项明否便有解。
    因而每个真子集上的全部肯否取值都可能与该规则相容。 -/
theorem joint_only (s : Region Q) :
    (¬∃ v, (Evidence.mk (fun _ => False) s).Fits v ∧ Overlap s v) ∧
    ∀ e : Evidence Q, Disjoint e.negative e.positive →
      ∀ i, s i → ¬e.negative i → ∃ v, e.Fits v ∧ Overlap s v := by
  exact ⟨fun h => by
    obtain ⟨_,i,hs,n⟩ := (one_of_iff s _).mp h
    exact n hs,fun e d i hs n => (one_of_iff s e).mpr ⟨d,i,hs,n⟩⟩

/-- 《风论》饮酒中风的命名、漏风适用范围、进食所见、汗出的投射。
    可直接给漏风 l，也可在有依据时由命名接入。没有反向推病因。 -/
def meal (link a l eat sweat : Prop) :=
  ∃ name scope sign : Prop, (a → name) ∧ (link → name → scope) ∧
    (l → scope) ∧ (scope → eat → sign) ∧ (sign → sweat)

theorem meal_iff (link a l eat sweat : Prop) :
    meal link a l eat sweat ↔ (l ∨ link ∧ a) → eat → sweat := by
  constructor
  · rintro ⟨_,_,_,title,join,given,atMeal,see⟩ h e
    exact see (atMeal (h.elim given (fun b => join b.1 (title b.2))) e)
  · intro h
    exact ⟨a,l ∨ link ∧ a,sweat,id,fun b x => .inr ⟨b,x⟩,Or.inl,h,id⟩

theorem meal_separation :
    meal False True False True False ∧ ¬meal True True False True False ∧
    meal True True False True True ∧ meal True False True True True ∧
    meal True True False False False := by
  simp [meal_iff]

/-- 把每餐必见改为至少一次。无汗记录覆盖了所有合格机会才足以反驳。
    记录窗不全时，构造一个窗外的见汗事件。 -/
theorem occasion_iff (eligible observed : Region X) :
    (∃ sweat, Overlap eligible sweat ∧ Disjoint observed sweat) ↔
      Outside eligible observed := by
  constructor
  · rintro ⟨_,⟨i,e,s⟩,d⟩
    exact ⟨i,e,fun o => d i o s⟩
  · rintro ⟨i,e,n⟩
    exact ⟨fun j => j = i,⟨i,e,rfl⟩,fun j h eq => n (eq ▸ h)⟩

/-- 改为每种背景中至少有一例具备所列联合表现。
    只要该表现本来可给证，就能保留全部记录。见证与本次病例可以不同。 -/
theorem possibility_all (D R : C → Region (Q → Prop))
    (witness : ∀ c, Overlap (D c) (R c)) :
    ∃ M : C → Region (Q → Prop), ∀ c, covers (D c) (M c) id ∧ Overlap (M c) (R c) := by
  exact ⟨D,fun c => ⟨fun _ p => p,witness c⟩⟩

/-! 以下数组按归档原子原号列最短所需规则，数组下标只在本段有效。
    复算程序另在生效全表检查各步和逐撤见证。 -/

def grain : Array (Law Int) := #[
  ⟨[2503,38506],some 36553⟩, ⟨[36553],some 38031⟩,
  ⟨[721,31900,-33774,38031],some 38153⟩, ⟨[38153],some 33721⟩,
  ⟨[721,31900,-33774,38031],some 38155⟩, ⟨[38155],some 1469⟩]

theorem grain_blocked (m : Int → Prop) (ok : Replay.consistent m)
    (all : ∀ r ∈ grain, obey m r)
    (facts : contains m [2503,38506,721,31900,-33774]) :
    ¬m (-33721) ∧ ¬m (-1469) := by
  constructor
  · intro n
    exact Replay.trace_sound grain m ok all [-33721,2503,38506,721,31900,-33774]
      [0,1,2,3] (by simpa only [contains,List.forall_mem_cons] using And.intro n facts)
      (by decide)
  · intro n
    exact Replay.trace_sound grain m ok all [-1469,2503,38506,721,31900,-33774]
      [0,1,4,5] (by simpa only [contains,List.forall_mem_cons] using And.intro n facts)
      (by decide)

def wind : Array (Law Int) := #[
  ⟨[7005],some 7004⟩, ⟨[7004],some 7083⟩,
  ⟨[7083,7085],some 7084⟩, ⟨[7084],some 721⟩]

theorem wind_blocked (m : Int → Prop) (ok : Replay.consistent m)
    (all : ∀ r ∈ wind, obey m r) (facts : contains m [7005,7085,-721]) : False :=
  Replay.trace_sound wind m ok all _ [0,1,2,3] facts (by decide)

/-- 若撤去转用后每种联合给证都已在全表中有见证，重新要求一项任意联合
    关系时，可实现范围恰为该关系与预定观察域之交。关系不得改变其他规则。 -/
theorem reimpose {D : Region (Q → Prop)} {M : Region X} {read : X → Q → Prop}
    (free : covers D M read) (R : Region (Q → Prop)) (v : Q → Prop) (ok : D v) :
    (∃ x, M x ∧ R (read x) ∧ (pin v).Fits (read x)) ↔ R v := by
  have image : ExactProjection (Core.image M read) M read := fun _ => Iff.rfl
  have member : Core.image M read v := (covers_iff _ _ _).mp free v ok
  simpa only [member,true_and,and_assoc,pin_iff] using (Core.restrict image R v).symm

end MedicalHarness.Unified.Necessary
