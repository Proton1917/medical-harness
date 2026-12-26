import MedicalHarness.Global.Interpretation.Referents
import MedicalHarness.Global.Interpretation.Classification

/-! 同一字形只给出待比较的一组义项。例如天干的辛、五味的辛不能只据字形互换。
    气化、经名、受病与部位各用所涉体系的标签。跨体系须有适用于当前观察的有向
    依据。本模块检验给定依据的后果，不从某次恰好同值认定词义。 -/
namespace MedicalHarness.Global.Interpretation.Senses
open MedicalHarness.Global.Interpretation.Classification
open MedicalHarness.Global.Interpretation.Regions
open MedicalHarness.Global.Interpretation.Referents

variable {X K S I : Type} {L : I → Type}

/-- R 是在观察、时点、前件、例外及所选读法固定后仍可用的对应。 -/
def Closed (R : X → X → Prop) (v : X → Prop) := ∀ x y, R x y → v x → v y

def Path (R : X → X → Prop) (x y : X) := x = y ∨ Relation.TransGen R x y

theorem path_closed (R : X → X → Prop) (x : X) : Closed R (Path R x) := by
  rintro a b h (rfl|p)
  · exact .inr (.single h)
  · exact .inr (.tail p h)

/-- 在只有给定正向对应的情况下，可达性恰好刻画所有许可解释都保留的蕴含。 -/
theorem path_iff (R : X → X → Prop) (x y : X) :
    Path R x y ↔ ∀ v, Closed R v → v x → v y := by
  constructor
  · rintro (rfl|p) v h k
    · exact k
    · induction p with
      | single q => exact h _ _ q k
      | tail _ q ih => exact h _ _ q ih
  · exact fun h => h _ (path_closed R x) (.inl rfl)

/-- 以同名键压缩整族解释，要求同键义项在两个方向均有依据。
    若尚有额外背景约束，判据应改用 Referents.reduction_iff 在该背景上检查。 -/
theorem lossless_iff (R : X → X → Prop) (name : X → K) :
    ExactProjection (Closed R) (Reduced name (Closed R)) (fun m => m ∘ name) ↔
    ∀ x y, name x = name y → Path R x y ∧ Path R y x := by
  rw [reduction_iff]
  constructor
  · intro h x y eq
    exact ⟨(path_iff _ _ _).mpr fun m k => (h m k x y eq).mp,
      (path_iff _ _ _).mpr fun m k => (h m k x y eq).mpr⟩
  · intro h m k x y eq
    obtain ⟨p,q⟩ := h x y eq
    exact ⟨(path_iff _ _ _).mp p m k,(path_iff _ _ _).mp q m k⟩

/-- 体系索引和该体系内的标签合成一个有类型的义项。观察只选一次。 -/
def atState (v : View S I L) (s : S) (x : Sigma L) := v x.1 s x.2

/-- 跨体系转用仅限给定域。每一步都在同一 s 下取对应，不能把来自其他患者或
    其他时点的可用方向补入。命题不要求每个观察只能取一个标签。 -/
theorem transfer_on_iff (edge : S → Sigma L → Sigma L → Prop)
    (domain : Region S) (i j : I) (a : L i) (b : L j) :
    (∀ s, domain s → Path (edge s) ⟨i,a⟩ ⟨j,b⟩) ↔
    ∀ v : View S I L, (∀ s, Closed (edge s) (atState v s)) →
      ∀ goal : Region S, Forward domain (fun s => v j s b) goal →
        Forward domain (fun s => v i s a) goal := by
  constructor
  · intro h v ok
    apply (transfer_iff v domain i j a b).mp
    exact fun s d => (path_iff _ _ _).mp (h s d) _ (ok s)
  · intro h
    let v : View S I L := fun k s x => Path (edge s) ⟨i,a⟩ ⟨k,x⟩
    have ok (s : S) : Closed (edge s) (atState v s) := path_closed _ _
    exact fun s d => (transfer_iff v domain i j a b).mpr (h v ok) s d (.inl rfl)

/-- 正面证据逐项向前传递，明确的反面禁止到达。共同后件不倒推出前件。 -/
def Fits (R : X → X → Prop) (yes no m : X → Prop) :=
  Closed R m ∧ Included yes m ∧ Disjoint no m

def Conflict (R : X → X → Prop) (yes no : X → Prop) :=
  ∃ x y, yes x ∧ no y ∧ Path R x y

theorem possible_iff (R : X → X → Prop) (yes no : X → Prop) :
    Possible (Fits R yes no) ↔ ¬Conflict R yes no := by
  constructor
  · rintro ⟨m,h,p,n⟩ ⟨x,y,hx,hy,link⟩
    exact n y hy ((path_iff _ _ _).mp link m h (p x hx))
  · intro ok
    refine ⟨fun y => ∃ x, yes x ∧ Path R x y,?_,fun x k => ⟨x,k,.inl rfl⟩,?_⟩
    · rintro a b h ⟨x,p,q⟩
      exact ⟨x,p,path_closed _ _ a b h q⟩
    · rintro y h ⟨x,p,q⟩
      exact ok ⟨x,y,p,h,q⟩

def Joined (base : Theory S) (yes no : View S I L)
    (edge : S → Sigma L → Sigma L → Prop) (r : Result S I L) :=
  Accepts base yes no r ∧ Closed (edge r.state) (fun x => r.member x.1 x.2)

/-- 允许同一观察有多个标签。给定全部有向对应后，恰好排除从某个已肯定标签
    通到某个明否标签的观察。未记的归属不作明否。 -/
theorem joint_projection (base : Theory S) (yes no : View S I L)
    (edge : S → Sigma L → Sigma L → Prop) :
    ExactProjection (fun s => base s ∧ ¬Conflict (edge s) (atState yes s) (atState no s))
      (Joined base yes no edge) Result.state := by
  intro s
  dsimp only
  rw [← possible_iff]
  constructor
  · rintro ⟨h,m,k,p,n⟩
    exact ⟨⟨s,fun i a => m ⟨i,a⟩⟩,⟨⟨h,fun i a => ⟨p ⟨i,a⟩,n ⟨i,a⟩⟩⟩,k⟩,rfl⟩
  · rintro ⟨⟨_,m⟩,⟨⟨h,k⟩,c⟩,rfl⟩
    exact ⟨h,fun x => m x.1 x.2,c,fun x => (k x.1 x.2).1,fun x => (k x.1 x.2).2⟩

/-- 只有在试设合并时才补入这些双向边。可与原有的单向边交错使用。 -/
def identified (R : X → X → Prop) (name : X → K) (x y : X) :=
  R x y ∨ name x = name y

theorem merged_possible_iff (R : X → X → Prop) (name : X → K) (yes no : X → Prop) :
    Possible (Reduced name (Fits R yes no)) ↔ ¬Conflict (identified R name) yes no := by
  rw [← possible_iff]
  constructor
  · rintro ⟨v,h,p,n⟩
    refine ⟨v ∘ name,?_,p,n⟩
    rintro x y (k|e)
    · exact h _ _ k
    · simp [e]
  · rintro ⟨m,h,p,n⟩
    have same (x y : X) (e : name x = name y) : m x ↔ m y :=
      ⟨h _ _ (.inr e),h _ _ (.inr e.symm)⟩
    obtain ⟨v,hv⟩ := (StateSpace.descends name m).mpr same
    have eq : v ∘ name = m := funext fun x => propext (hv x)
    refine ⟨v,?_⟩
    unfold Reduced
    rw [eq]
    exact ⟨fun x y k => h x y (.inl k),p,n⟩

/-- 只有原解释相容时，才把失败归给新增的同名假设。冲突两端不必直接同名，
    中间某步错误的等同也可能使原有的对应连成一条通向明否项的链。 -/
theorem new_conflict_iff {R : X → X → Prop} (name : X → K) {yes no : X → Prop}
    (base : Possible (Fits R yes no)) :
    ¬Possible (Reduced name (Fits R yes no)) ↔
      ∃ x y, yes x ∧ no y ∧ Path (identified R name) x y ∧ ¬Path R x y := by
  rw [merged_possible_iff]
  constructor
  · intro h
    obtain ⟨x,y,p,n,path⟩ := Classical.byContradiction h
    exact ⟨x,y,p,n,path,fun r => (possible_iff _ _ _).mp base ⟨x,y,p,n,r⟩⟩
  · exact fun ⟨x,y,p,n,path,_⟩ h => h ⟨x,y,p,n,path⟩

/-- 三个同名义项只获准从 x 转到 y。同一观察可同时有 x 和 y，且明否 z。
    反向与转到第三义均无保证。额外强制同名全同则排除了这个相容背景。 -/
theorem one_way_countermodel (name : X → K) (x y z : X)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (first : name x = name y) (second : name y = name z) :
    let R := fun a b => a = x ∧ b = y
    let T := Fits R (· = x) (· = z)
    (∃ m, T m ∧ m x ∧ m y ∧ ¬m z) ∧
    Path R x y ∧ ¬Path R y x ∧ ¬Path R x z ∧
    ¬ExactProjection (Closed R) (Reduced name (Closed R)) (fun m => m ∘ name) ∧
    ¬Possible (Reduced name T) := by
  intro R T
  let m := fun a => a = x ∨ a = y
  have closed : Closed R m := fun _ _ h _ => .inr h.2
  have nz : ¬m z := fun h => h.elim (Ne.symm xz) (Ne.symm yz)
  have valid : T m := ⟨closed,fun _ h => .inl h,fun _ h => h.symm ▸ nz⟩
  have back : ¬Path R y x := by
    have one : Closed R (· = y) := fun _ _ h _ => h.2
    exact fun p => xy ((path_iff _ _ _).mp p _ one rfl)
  have third : ¬Path R x z :=
    fun p => nz ((path_iff _ _ _).mp p m closed (.inl rfl))
  refine ⟨⟨m,valid,.inl rfl,.inr rfl,nz⟩,.inr (.single ⟨rfl,rfl⟩),back,third,
    fun h => back (((lossless_iff _ _).mp h x y first).2),?_⟩
  exact (new_conflict_iff name ⟨m,valid⟩).mpr
    ⟨x,z,rfl,rfl,.inr (.single (.inr (first.trans second))),third⟩

/-- 两条单向关系各有适用例，却要求相反的语境。将其跨例拼接不能保证转用。 -/
theorem separate_contexts (gate : S → Prop) (left right : S)
    (on : gate left) (off : ¬gate right) (x y z : X)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    let edge := fun s a b => (gate s ∧ a = x ∧ b = y) ∨ (¬gate s ∧ a = y ∧ b = z)
    Path (edge left) x y ∧ Path (edge right) y z ∧ ¬∃ s, Path (edge s) x z := by
  intro edge
  refine ⟨.inr (.single (.inl ⟨on,rfl,rfl⟩)),.inr (.single (.inr ⟨off,rfl,rfl⟩)),?_⟩
  rintro ⟨s,p⟩
  let m := fun a => a = x ∨ gate s ∧ a = y
  have h : Closed (edge s) m := by
    rintro a b (⟨g,_,e⟩|⟨n,e,_⟩) k
    · exact .inr ⟨g,e⟩
    · exact (k.elim (fun d => xy (d.symm.trans e)) (fun d => n d.1)).elim
  exact ((path_iff _ _ _).mp p m h (.inl rfl)).elim (Ne.symm xz) (fun d => yz d.2.symm)

end MedicalHarness.Global.Interpretation.Senses
