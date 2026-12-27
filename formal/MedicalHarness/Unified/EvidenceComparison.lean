import MedicalHarness.Unified.Modality
import MedicalHarness.Unified.Classification
import MedicalHarness.Unified.HistoryQuery
import MedicalHarness.Unified.MaximalInputs


/-! 同诊补证和跨书等同。以下结果只比较同一受诊者、同一发作、同一判定时点已经对齐的列。
    先固定共同参数和全部适用规则，等同是另加的条件。 -/
namespace MedicalHarness.Unified.EvidenceComparison

open MedicalHarness.Global
open Core (image answers Determines)

variable {X Y A B L R : Type}

/-- 每个旧模型至少有一种扩充，且另加限制后能用同一个函数分类，
    恰须所见相同的旧模型有共同的可取答案。限制在此允许任意模型子集。 -/
theorem common_choice (T : X → Prop) (U : Y → Prop) (π : Y → X) (p : X → A)
    (q : Y → B) [Nonempty B] (sound : ∀ y, U y → T (π y)) :
    (∃ V : Y → Prop, (∀ y, V y → U y) ∧ ExactProjection T V π ∧
        Determines V (p ∘ π) q) ↔
    ∀ a, image T p a → ∃ b, ∀ x, T x → p x = a → answers U π q x b := by
  constructor
  · rintro ⟨V,sub,exactly,d⟩ a _
    obtain ⟨f,h⟩ := (Core.recover_iff V (p ∘ π) q).mpr d
    refine ⟨f a,?_⟩
    intro x hx e
    obtain ⟨y,hy,rfl⟩ := (exactly x).mp hx
    exact ⟨y,sub y hy,rfl,(h y hy).symm.trans (congrArg f e)⟩
  · intro common
    have choices (a : A) : ∃ b, ∀ x, T x → p x = a → answers U π q x b := by
      by_cases h : image T p a
      · exact common a h
      · exact ⟨Classical.ofNonempty,fun x hx he => (h ⟨x,hx,he⟩).elim⟩
    obtain ⟨f,h⟩ := (Core.fixed (Y := fun _ : A => B)
      (fun a b => ∀ x, T x → p x = a → answers U π q x b)).mpr choices
    let V := fun y => U y ∧ f (p (π y)) = q y
    refine ⟨V,fun _ v => v.1,Core.projection _ _ _ (fun y v => sound y v.1) ?_,
      (Core.recover_iff V _ _).mp ⟨f,fun _ v => v.2⟩⟩
    intro x hx
    obtain ⟨y,hy,eq,t⟩ := h (p x) x hx rfl
    exact ⟨y,⟨hy,by rw [eq,t]⟩,eq⟩

/-- 旧观察和旧目标都原样读取时，精确扩充不改变能否自动分类。 -/
theorem conservative {T : X → Prop} {U : Y → Prop} {π : Y → X}
    (h : ExactProjection T U π) (p : X → A) (q : X → B) :
    Determines U (p ∘ π) (q ∘ π) ↔ Determines T p q := by
  have lift (a : A) (b : B) : answers U (p ∘ π) (q ∘ π) a b ↔ answers T p q a b :=
    (projection_reachable h (fun x => p x = a ∧ q x = b)).symm
  simp only [Core.unique_iff,lift]

/-- 与病程查询共用有号列。none 指模型没有取该项的任一面。 -/
noncomputable def read (m : HistoryQuery.State) (x : Int) : Option Bool := by
  classical
  exact if m x then some true else if m (-x) then some false else none

theorem reads_iff {I Q : Type} (m : HistoryQuery.Table I) (ok : ∀ i, Replay.consistent (m i))
    (ask : Q → I × Int) (result : Q → Option Bool) :
    HistoryQuery.reads ask result m ↔ ∀ i, read (m (ask i).1) (ask i).2 = result i := by
  classical
  apply forall_congr'
  intro i
  have safe := ok (ask i).1 (ask i).2
  cases h : result i with
  | none => simp [read]; grind
  | some b => cases b <;> simp [read] <;> grind

theorem signs (m : HistoryQuery.State) (ok : Replay.consistent m) (x y : Int) :
    read m x = read m y ↔ ((m x ↔ m y) ∧ (m (-x) ↔ m (-y))) := by
  classical
  have u := ok x
  have v := ok y
  unfold read
  split <;> split <;> simp_all <;> grind

section
variable (T : X → Prop) (j w : X → A)

def aligned (x : X) := T x ∧ j x = w x

/-- 两个单问各自保留所有取值。 -/
def separate :=
  ExactProjection (image T j) (aligned T j w) j ∧
  ExactProjection (image T w) (aligned T j w) w

theorem marginal_iff : separate T j w ↔
    ∀ a, (image T j a ∨ image T w a) → answers T j w a a := by
  constructor
  · rintro ⟨l,r⟩ a (left|right)
    · obtain ⟨x,⟨t,e⟩,rfl⟩ := (l a).mp left
      exact ⟨x,t,rfl,e.symm⟩
    · obtain ⟨x,⟨t,e⟩,rfl⟩ := (r a).mp right
      exact ⟨x,t,e,rfl⟩
  · intro agree
    constructor
    · apply Core.projection _ _ _ (fun x h => ⟨x,h.1,rfl⟩)
      intro a ha
      obtain ⟨x,h,l,r⟩ := agree a (.inl ha)
      exact ⟨x,⟨h,l.trans r.symm⟩,l⟩
    · apply Core.projection _ _ _ (fun x h => ⟨x,h.1,rfl⟩)
      intro a ha
      obtain ⟨x,h,l,r⟩ := agree a (.inr ha)
      exact ⟨x,⟨h,l.trans r.symm⟩,r⟩

/-- 单加两列等同，联合回答全保真与整行全保真等价。 -/
theorem full_iff : ExactProjection T (aligned T j w) id ↔
    ∀ a b, answers T j w a b → a = b := by
  constructor
  · rintro h _ _ ⟨x,t,rfl,rfl⟩
    obtain ⟨y,⟨_,e⟩,eq⟩ := (h x).mp t
    exact (show y = x from eq) ▸ e
  · intro h
    exact Core.projection _ _ _ (fun _ t => t.1)
      (fun x t => ⟨x,⟨t,h _ _ ⟨x,t,rfl,rfl⟩⟩,rfl⟩)

theorem paired_iff :
    ExactProjection (image T (fun x => (j x,w x))) (aligned T j w) (fun x => (j x,w x)) ↔
    ExactProjection T (aligned T j w) id := by
  constructor
  · intro h
    rw [full_iff]
    rintro a b ⟨x,t,rfl,rfl⟩
    obtain ⟨y,⟨_,e⟩,eq⟩ := (h _).mp ⟨x,t,rfl⟩
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    exact l.symm.trans (e.trans r)
  · intro h
    exact Core.compose (Core.projection _ _ _ (fun x t => ⟨x,t,rfl⟩) (fun _ q => q)) h

end

variable {T : X → Prop} {j w : X → Option Bool}
def choices (T : X → Prop) (j w : X → Option Bool) (a b : Prop) :=
  ∀ r s, answers T j w r s ↔ (a → r = some true) ∧ (b → s = some true)

/-- 已核联合答案为两个可选集的积时，未受强制者可以是三值中的任意一个。
    允许这个积须另给共同见证，不由两边单问得出。 -/
theorem classes {a b : Prop} (h : choices T j w a b) :
    (∃ x, aligned T j w x) ∧
    (separate T j w ↔ (a ↔ b)) ∧
    (ExactProjection T (aligned T j w) id ↔ a ∧ b) ∧
    (Determines T j w ↔ b) ∧ (Determines T w j ↔ a) := by
  have ne : (none : Option Bool) ≠ some true := by decide
  obtain ⟨x,t,l,r⟩ := (h (some true) (some true)).mpr ⟨fun _ => rfl,fun _ => rfl⟩
  refine ⟨⟨x,t,l.trans r.symm⟩,?_,?_,?_,?_⟩
  · rw [marginal_iff]
    constructor
    · intro keep
      constructor
      · intro ha
        apply Classical.byContradiction
        intro no
        obtain ⟨y,g,_,e⟩ := (h (some true) none).mpr ⟨fun _ => rfl,fun k => (no k).elim⟩
        exact ne (((h none none).mp (keep _ (.inr ⟨y,g,e⟩))).1 ha)
      · intro hb
        apply Classical.byContradiction
        intro no
        obtain ⟨y,g,e,_⟩ := (h none (some true)).mpr ⟨fun k => (no k).elim,fun _ => rfl⟩
        exact ne (((h none none).mp (keep _ (.inl ⟨y,g,e⟩))).2 hb)
    · rintro iff' _ (⟨y,g,rfl⟩|⟨y,g,rfl⟩)
      · have k := ((h _ _).mp ⟨y,g,rfl,rfl⟩).1
        exact (h _ _).mpr ⟨k,fun hb => k (iff'.mpr hb)⟩
      · have k := ((h _ _).mp ⟨y,g,rfl,rfl⟩).2
        exact (h _ _).mpr ⟨fun ha => k (iff'.mp ha),k⟩
  · simp only [full_iff,show ∀ r s, answers T j w r s ↔ _ from h]
    constructor
    · intro keep
      constructor
      · apply Classical.byContradiction
        intro no
        exact ne (keep none (some true) ⟨fun ha => (no ha).elim,fun _ => rfl⟩)
      · apply Classical.byContradiction
        intro no
        exact Ne.symm ne (keep (some true) none ⟨fun _ => rfl,fun hb => (no hb).elim⟩)
    · rintro ⟨ha,hb⟩ _ _ ⟨e,f⟩
      exact (e ha).trans (f hb).symm
  · rw [Core.unique_iff]
    constructor
    · intro unique
      apply Classical.byContradiction
      intro no
      exact ne (unique (some true) none (some true)
        ((h _ _).mpr ⟨fun _ => rfl,fun hb => (no hb).elim⟩) ⟨x,t,l,r⟩)
    · intro hb _ _ _ s u
      exact (((h _ _).mp s).2 hb).trans (((h _ _).mp u).2 hb).symm
  · constructor
    · intro det
      apply Classical.byContradiction
      intro no
      obtain ⟨y,g,p,q⟩ := (h none (some true)).mpr ⟨fun ha => (no ha).elim,fun _ => rfl⟩
      exact ne (p.symm.trans ((det y x g t (q.trans r.symm)).trans l))
    · intro ha y z g f _
      exact (((h _ _).mp ⟨y,g,rfl,rfl⟩).1 ha).trans (((h _ _).mp ⟨z,f,rfl,rfl⟩).1 ha).symm

/-- 两组给证均只限制本诊已给的项。其余规则、共同量、身份及完整合法性归于 T。 -/
def given (T : X → Prop) (left : X → L → Prop) (right : X → R → Prop)
    (s : L → Prop) (t : R → Prop) (x : X) :=
  T x ∧ (∀ i, s i → left x i) ∧ (∀ k, t k → right x k)

/-- none 表示整组给齐。some i 只撤指定的有号项 i，不把它改成反号。 -/
def except (i : Option L) (a : L) := i ≠ some a

private theorem enlarge (s : L → Prop) :
    ∃ i, (∀ a, s a → except i a) ∧ (i = none ↔ ∀ a, s a) := by
  by_cases h : ∀ a, s a
  · exact ⟨none,fun _ _ => by simp [except],by simp [h]⟩
  · obtain ⟨a,ha⟩ := Classical.not_forall.mp h
    exact ⟨some a,fun b hb e => ha ((Option.some.inj e).symm ▸ hb),by simp [h]⟩

/-- 两项完整前件各自足够，有无共同模型仍须逐格另查。
    enabled 表示第二条原说是否纳入。未纳入时右边只用全给边界。 -/
theorem compress (enabled : Prop) (left : X → L → Prop) (right : X → R → Prop)
    (first : ∀ x, T x → (∀ i, left x i) → j x = some true)
    (second : ∀ x, T x → enabled → (∀ k, right x k) → w x = some true)
    (witness : ∀ i k, (¬enabled → k = none) → ∀ u v,
       (i = none → u = some true) → (enabled → k = none → v = some true) →
       answers (given T left right (except i) (except k)) j w u v)
    (s : L → Prop) (t : R → Prop) :
    choices (given T left right s t) j w (∀ i, s i) (enabled ∧ ∀ k, t k) := by
  obtain ⟨i,l,h⟩ := enlarge s
  obtain ⟨k,r,off,g⟩ :
      ∃ k, (∀ a, t a → except k a) ∧ (¬enabled → k = none) ∧
        (enabled → k = none → ∀ a, t a) := by
    by_cases on : enabled
    · obtain ⟨k,r,g⟩ := enlarge t
      exact ⟨k,r,fun n => (n on).elim,fun _ e => g.mp e⟩
    · exact ⟨none,fun _ _ => by simp [except],fun _ => rfl,fun e => (on e).elim⟩
  intro u v
  constructor
  · rintro ⟨x,⟨ok,a,b⟩,rfl,rfl⟩
    exact ⟨fun all => first x ok (fun p => a p (all p)),
           fun all => second x ok all.1 (fun p => b p (all.2 p))⟩
  · rintro ⟨hu,hv⟩
    obtain ⟨x,⟨ok,a,b⟩,xu,xv⟩ := witness i k off u v
      (fun e => hu (h.mp e)) (fun on e => hv ⟨on,g on e⟩)
    exact ⟨x,⟨ok,fun p q => a p (l p q),fun p q => b p (r p q)⟩,xu,xv⟩

/-- 两组非空时，先无资料、再给齐左组、最后两组齐备。
    单问保真依次成立、失败、成立。整行保真只在最后成立。 -/
theorem nonmonotone [Nonempty L] [Nonempty R]
    (F : (L → Prop) → (R → Prop) → X → Prop)
    (boundary : ∀ s t, choices (F s t) j w (∀ a, s a) (True ∧ ∀ b, t b)) :
    let first := F (fun _ => False) (fun _ => False)
    let next := F (fun _ => True) (fun _ => False)
    let last := F (fun _ => True) (fun _ => True)
    separate first j w ∧ ¬separate next j w ∧ separate last j w ∧
    ¬ExactProjection first (aligned first j w) id ∧
    ¬ExactProjection next (aligned next j w) id ∧
    ExactProjection last (aligned last j w) id := by
  have a := classes (boundary (fun _ => False) (fun _ => False))
  have b := classes (boundary (fun _ => True) (fun _ => False))
  have c := classes (boundary (fun _ => True) (fun _ => True))
  dsimp only
  rw [a.2.1,b.2.1,c.2.1,a.2.2.1,b.2.2.1,c.2.2.1]
  simp

/- 下列 e 沿用 keepJ、keepW 中的给证菜单，未选择时不约束患者。
   吴氏三种例外及恶寒各占一个明否开关。 -/
def zhangMenu (e : Classification.Exam) : Fin 3 → Prop
  | 0 => e.noStool
  | 1 => e.interiorFull
  | 2 => e.difficult

def wuMenu (e : Classification.Exam) : Fin 13 → Prop
  | 0 => e.warm
  | 1 => e.summer = false
  | 2 => e.damp = false
  | 3 => e.malaria = false
  | 4 => e.redBoth
  | 5 => e.thickVoice
  | 6 => e.coarseBoth
  | 7 => e.blocked
  | 8 => e.scantUrine
  | 9 => e.yellowCoat
  | 10 => e.heatOnly
  | 11 => e.averseCold = false
  | 12 => e.lateWorse

/-- 用三项和十三项的联合边界核对既有局部分类命题。第243条不在这份菜单内。 -/
theorem local_criteria (F : (Fin 3 → Prop) → (Fin 13 → Prop) → X → Prop)
    (boundary : ∀ s t, choices (F s t) j w (∀ a, s a) (True ∧ ∀ b, t b))
    (e : Classification.Exam) (omit243 : e.retchOnGrain = false) :
    let T := F (zhangMenu e) (wuMenu e)
    let a := Classification.Restores .w .j Classification.keepJ e
    let b := Classification.Restores .j .w Classification.keepW e
    (separate T j w ↔ (a ↔ b)) ∧ (ExactProjection T (aligned T j w) id ↔ a ∧ b) ∧
    (Determines T j w ↔ b) ∧ (Determines T w j ↔ a) := by
  have l : (∀ a, zhangMenu e a) ↔ Classification.Restores .w .j Classification.keepJ e := by
    simp [Classification.restore_j_iff, omit243, Fin.forall_fin_succ, zhangMenu]
  have r : (True ∧ ∀ b, wuMenu e b) ↔ Classification.Restores .j .w Classification.keepW e := by
    simp [Classification.restore_w_iff, Classification.wu, Fin.forall_fin_succ, wuMenu, and_assoc]
  simpa only [l,r] using (classes (boundary (zhangMenu e) (wuMenu e))).2

end MedicalHarness.Unified.EvidenceComparison

/-!
固定共同量和给证范围。若已指定受诊者，身份留在模型条件中，不再作为可撤项。
未记录某项既不要求给出反面，也不禁止继续补入该项。
-/
namespace MedicalHarness.Unified.EvidenceComparison.Visibility
open Global Global.Joint

variable {A M N I : Type}

/-- read 从本家模型中只取落在共同给证范围的有号项。 -/
def Fits (T : Theory M) (read : M → A → Prop) (s : A → Prop) :=
  Reachable T (fun m => Within s (read m))

/-- 先有合法证据和本家见证，再查全表是否无解。 -/
def Detect (legal home joint : (A → Prop) → Prop) (s : A → Prop) :=
  legal s ∧ home s ∧ ¬joint s

variable {T : Theory M} {U : Theory N} {read : M → A → Prop} {p : N → M}
  {legal home joint : (A → Prop) → Prop} {s t : A → Prop}

theorem fits_down (sub : Within t s) (ok : Fits T read s) : Fits T read t := by
  obtain ⟨m,hm,k⟩ := ok
  exact ⟨m,hm,fun x hx => k x (sub x hx)⟩

/-- 检出一份本家行的扩充障碍，只须合查它的全部可给部分。 -/
theorem row_iff (m : M) (localModel : T m) (admissible : legal (read m)) :
    (∃ s, Within s (read m) ∧ Detect legal (Fits T read) (Fits U (read ∘ p)) s) ↔
      ¬Fits U (read ∘ p) (read m) := by
  constructor
  · rintro ⟨s,sub,_,_,bad⟩ ok
    exact bad (fits_down sub ok)
  · intro bad
    exact ⟨read m,fun _ => id,admissible,⟨m,localModel,fun _ => id⟩,bad⟩

/-- 本家行的可给部分不包含在任何全表模型的可给部分中，才存在可检出差别的给证。 -/
theorem exists_iff (admissible : ∀ m, T m → legal (read m)) :
    (∃ s, Detect legal (Fits T read) (Fits U (read ∘ p)) s) ↔
      ∃ m, T m ∧ ¬∃ n, U n ∧ Within (read m) (read (p n)) := by
  constructor
  · rintro ⟨s,ok,⟨m,hm,sub⟩,bad⟩
    exact ⟨m,hm,(row_iff (U := U) (p := p) m hm (admissible m hm)).mp
      ⟨s,sub,ok,⟨m,hm,sub⟩,bad⟩⟩
  · rintro ⟨m,hm,k⟩
    obtain ⟨s,_,d⟩ := (row_iff (U := U) (p := p) m hm (admissible m hm)).mpr k
    exact ⟨s,d⟩

/-- 一次检出即可否定完整恢复。未预设准许的给证能点名一份完整解释。 -/
theorem not_exact (d : Detect legal (Fits T read) (Fits U (read ∘ p)) s) :
    ¬ExactProjection T U p :=
  fun h => d.2.2 (((Core.all_tests T U p).mp h (fun m => Within s (read m))).mp d.2.1)

/-- 保留已有全表边界中本书能补的禁组。候选面板可列肯否，实际给证仍须合法。 -/
theorem detectable_cores {C D : (Int → Prop) → Prop} {obs : M → Int → Prop} (pool : Int → Prop)
    (verified : MaximalInputs.Boundary D (Fits U (obs ∘ p)) C) :
    (∃ s, Within s pool ∧ Detect D (Fits T obs) (Fits U (obs ∘ p)) s) ↔
      Covered (fun c => C c ∧ Fits T obs c) pool := by
  constructor
  · rintro ⟨s,sm,leg,ok,bad⟩
    have hit : Covered C s := Classical.byContradiction fun no =>
      bad ((verified.exactOn s leg).mpr no)
    obtain ⟨c,k,sub⟩ := hit
    exact ⟨c,⟨k,fits_down sub ok⟩,fun x h => sm x (sub x h)⟩
  · rintro ⟨c,⟨k,ok⟩,sub⟩
    have leg := verified.admissible c k
    exact ⟨c,sub,leg,ok,fun v => (verified.exactOn c leg).mp v ⟨c,k,fun _ => id⟩⟩

/-- 对合法且本家能补的输入逐一撤项，恰好只须检查全表无解是否消失。 -/
theorem minimal_detect
    (domain : ∀ s t, Within t s → legal s → legal t)
    (weaken : ∀ s t, Within t s → home s → home t) :
    MinimalBad (Detect legal home joint) s ↔
      legal s ∧ home s ∧ MinimalBad (fun t => ¬joint t) s := by
  constructor
  · rintro ⟨⟨leg,h,bad⟩,min⟩
    exact ⟨leg,h,bad,fun x hx deny => min x hx
      ⟨domain s _ (fun _ a => a.1) leg,weaken s _ (fun _ a => a.1) h,deny⟩⟩
  · rintro ⟨leg,h,bad,min⟩
    exact ⟨⟨leg,h,bad⟩,fun x hx d => min x hx d.2.2⟩

/-- 检出本身不必沿超集保持。只对全表无解用单调性，仍可得到包含极小。 -/
theorem inclusion_iff
    (domain : ∀ s t, Within t s → legal s → legal t)
    (weaken : ∀ s t, Within t s → home s → home t)
    (forget : ∀ s t, Within t s → joint s → joint t) :
    MinimalBad (Detect legal home joint) s ↔ Detect legal home joint s ∧
      ∀ t, Within t s → Detect legal home joint t → Within s t := by
  rw [minimal_detect domain weaken,
      Joint.minimal_iff (bad := fun t => ¬joint t) (fun t u sub no ok => no (forget u t sub ok))]
  constructor
  · rintro ⟨leg,h,bad,min⟩
    exact ⟨⟨leg,h,bad⟩,fun t sub d => min t sub d.2.2⟩
  · rintro ⟨⟨leg,h,bad⟩,min⟩
    exact ⟨leg,h,bad,fun t sub no => min t sub ⟨domain _ _ sub leg,weaken _ _ sub h,no⟩⟩

variable {H G : I → (A → Prop) → Prop}

/-- 所有读法用同一份 s。每种读法的本家补全可不同，给证不能随读法重选。 -/
def Across (legal : (A → Prop) → Prop) (H G : I → (A → Prop) → Prop) (s : A → Prop) :=
  ∀ i, Detect legal (H i) (G i) s

/-- 本家最强读法有解、全表最弱读法无解，恰好检出所有读法。 -/
theorem endpoints (hi lo : I)
    (strong : ∀ i s, legal s → H hi s → H i s)
    (weak : ∀ i s, legal s → G i s → G lo s) :
    Across legal H G = Detect legal (H hi) (G lo) := by
  funext s
  apply propext
  exact ⟨fun all => ⟨(all hi).1,(all hi).2.1,(all lo).2.2⟩,
    fun d i => ⟨d.1,strong i s d.1 d.2.1,fun ok => d.2.2 (weak i s d.1 ok)⟩⟩

/-- 先对所有读法要求检出，再取极小，等于筛选最弱全表的极小禁组。 -/
theorem across_minimal (hi lo : I)
    (domain : ∀ s t, Within t s → legal s → legal t)
    (weaken : ∀ s t, Within t s → H hi s → H hi t)
    (strong : ∀ i s, legal s → H hi s → H i s)
    (weak : ∀ i s, legal s → G i s → G lo s) :
    MinimalBad (Across legal H G) s ↔
      legal s ∧ H hi s ∧ MinimalBad (fun t => ¬G lo t) s := by
  rw [endpoints hi lo strong weak, minimal_detect domain weaken]

/-- 每一读法各自都极小，还须每次单撤在最强全表上也能补。 -/
theorem both_orders (top : I)
    (domain : ∀ s t, Within t s → legal s → legal t)
    (weaken : ∀ i s t, Within t s → H i s → H i t)
    (strong : ∀ i s, legal s → G top s → G i s) :
    (∀ i, MinimalBad (Detect legal (H i) (G i)) s) ↔
      MinimalBad (Across legal H G) s ∧
        ∀ x, s x → G top (fun y => s y ∧ y ≠ x) := by
  constructor
  · intro all
    have k := (minimal_detect domain (weaken top)).mp (all top)
    refine ⟨⟨fun i => (all i).1,fun x hx d => (all top).2 x hx (d top)⟩,?_⟩
    exact fun x hx => Classical.byContradiction (k.2.2.2 x hx)
  · rintro ⟨across,each⟩ i
    exact ⟨across.1 i,fun x hx d => d.2.2 (strong i _ d.1 (each x hx))⟩

end MedicalHarness.Unified.EvidenceComparison.Visibility

/-! 同一组给证的联合分类。全部读法共用必要方向和边界见证。
    每个读法仍各有自己的模型类，不要求把不同语气解释为同一法律。 -/
namespace MedicalHarness.Unified.EvidenceComparison

open MedicalHarness.Global
open Core (image answers Determines)

variable {X Y A B L R I : Type}

/-- 所有读法都服从公共部分，同时满足全部读法的见证对任何一项都有效。
    只在公共部分核对两条必要推论，在合并表上核对每个允许组合的存在性。 -/
theorem family_boundary {lo hi : X → Prop} (family : I → X → Prop)
    (below : ∀ i x, family i x → lo x) (above : ∀ i x, hi x → family i x)
    (enabled : Prop) (left : X → L → Prop) (right : X → R → Prop)
    (j w : X → Option Bool)
    (first : ∀ x, lo x → (∀ u, left x u) → j x = some true)
    (second : ∀ x, lo x → enabled → (∀ v, right x v) → w x = some true)
    (witness : ∀ u v, (¬enabled → v = none) → ∀ a b,
      (u = none → a = some true) → (enabled → v = none → b = some true) →
      answers (given hi left right (except u) (except v)) j w a b)
    (i : I) (s : L → Prop) (t : R → Prop) :
    choices (given (family i) left right s t) j w (∀ a, s a) (enabled ∧ ∀ b, t b) := by
  apply compress enabled left right (fun x hx => first x (below i x hx))
    (fun x hx => second x (below i x hx)) _ s t
  intro u v off a b l r
  obtain ⟨x,⟨h,ls,rs⟩,p,q⟩ := witness u v off a b l r
  exact ⟨x,⟨above i x h,ls,rs⟩,p,q⟩

/-- 只需保存联合回答，完全不限定新理论的内部对象或隐藏结构。 -/
theorem same_pairs {T : X → Prop} {U : Y → Prop} {p : X → A} {q : X → B}
    {f : Y → A} {g : Y → B}
    (preserve : ExactProjection (image T (fun x => (p x, q x))) U (fun y => (f y, g y)))
    (a : A) (b : B) : answers U f g a b ↔ answers T p q a b := by
  have eq := (preserve (a,b)).symm
  simpa only [answers,image,Prod.mk.injEq] using eq

/-- 在任何原样保留两名联合读数的新理论中，强制等同须双方的充分条件均齐。
    只从一名决定另一名时，恰须目标一方的充分条件齐。 -/
theorem classification_limit {T : X → Prop} {U : Y → Prop} {j w : X → Option Bool}
    {f g : Y → Option Bool} {a b : Prop}
    (bounds : choices T j w a b)
    (preserve : ExactProjection (image T (fun x => (j x, w x))) U (fun y => (f y, g y))) :
    (∃ y, U y) ∧ ((∀ y, U y → f y = g y) ↔ a ∧ b) ∧
      (Determines U f g ↔ b) ∧ (Determines U g f ↔ a) := by
  have equal : choices U f g a b :=
    fun u v => (same_pairs preserve u v).trans (bounds u v)
  obtain ⟨⟨y,⟨hy,_⟩⟩,_,full,jw,wj⟩ := classes equal
  refine ⟨⟨y,hy⟩,?_,jw,wj⟩
  rw [← full,full_iff]
  exact ⟨fun h _ _ ⟨z,t,e,k⟩ => e.symm.trans ((h _ t).trans k),
         fun h z t => h _ _ ⟨z,t,rfl,rfl⟩⟩

/-- 观测到相同的类名而有不同许可时，额外隐项也不能在保留整组回答下
    把许可变为类名的函数。两份证据可来自不同记录，不预设两次处置相同。 -/
theorem differing_actions {T : X → Prop} {U : Y → Prop} {p : X → A} {q : X → B}
    {f : Y → A} {g : Y → B}
    (preserve : ExactProjection (image T (fun x => (p x, q x))) U (fun y => (f y, g y)))
    {x z} (u : T x) (v : T z) (labels : p x = p z) (acts : q x ≠ q z) :
    ¬Determines U f g := by
  intro d
  have one := (same_pairs preserve (p z) (q x)).mpr ⟨x,u,labels,rfl⟩
  have two := (same_pairs preserve (p z) (q z)).mpr ⟨z,v,rfl,rfl⟩
  exact acts ((Core.unique_iff _ _ _).mp d _ _ _ one two)

end MedicalHarness.Unified.EvidenceComparison

/-! 五书分诊与错合的判据。先固定共用读法，再问局部见证能否相同。
病程标签沿用 Event 和 Action。强制等式是另加的试验，不能从合案成功推出。 -/
namespace MedicalHarness.Unified.EvidenceComparison.CaseWitness

open MedicalHarness.Global Global.Interpretation.Regions Global.Interpretation.ActionDomains
open Global.Joint Global.Solver

section General
variable {I K A X V : Type}

/-- 一个标签配一份见证。同一标签内需要同一份见证满足全部资料。 -/
def assigned (θ : A → Prop) (key : I → K) (piece : I → A → X → Prop) : A → Prop :=
  Core.image (fun z : A × (K → X) => θ z.1 ∧ ∀ k i, key i = k → piece i z.1 (z.2 k)) Prod.fst

theorem assigned_iff (θ : A → Prop) (key : I → K) (piece : I → A → X → Prop) (a : A) :
    assigned θ key piece a ↔ θ a ∧ ∀ k, ∃ x, ∀ i, key i = k → piece i a x := by
  rw [assigned, Core.fibres (Y := fun _ : K => X) θ
    (fun k t x => ∀ i, key i = k → piece i t x)]

theorem apart_iff (θ : A → Prop) (piece : I → A → X → Prop) (a : A) :
    assigned θ id piece a ↔ θ a ∧ ∀ i, Possible (piece i a) := by
  rw [assigned_iff]
  exact and_congr_right fun _ => ⟨fun h i => let ⟨x,t⟩ := h i; ⟨x,t i rfl⟩,
    fun h i => let ⟨x,t⟩ := h i; ⟨x,fun j e => (show j = i from e).symm ▸ t⟩⟩

/-- 这是两份资料原来各能扩充时，要求共用见证造成失败的充要条件。 -/
theorem loss_iff {θ : A → Prop} {row : Bool → A → X → Prop} {a : A}
    (ok : assigned θ id row a) (key : Bool → K) :
    ¬assigned θ key row a ↔
      key false = key true ∧ Disjoint (row false a) (row true a) := by
  obtain ⟨base,each⟩ := (apart_iff _ _ _).mp ok
  obtain ⟨l,hl⟩ := each false
  obtain ⟨r,hr⟩ := each true
  rw [assigned_iff]
  constructor
  · intro no
    constructor
    · apply Classical.byContradiction
      intro different
      apply no
      refine ⟨base,fun k => ?_⟩
      by_cases e : key false = k
      · refine ⟨l,?_⟩
        rintro (_|_) h
        · exact hl
        · exact (different (e.trans h.symm)).elim
      · refine ⟨r,?_⟩
        rintro (_|_) h
        · exact (e h).elim
        · exact hr
    · intro x left right
      exact no ⟨base,fun _ => ⟨x,fun i _ => by cases i <;> assumption⟩⟩
  · rintro ⟨eq,empty⟩ ⟨_,all⟩
    obtain ⟨x,fit⟩ := all (key true)
    exact empty x (fit false eq) (fit true rfl)

/-- 投影到一对跨语境读数。两边各自可能取同一个值，尚须同一模型落在对角线上。 -/
def equated (left right : X → Prop) (j w : X → V) :=
  ∃ x, left x ∧ right x ∧ j x = w x

theorem diagonal_iff (left right : X → Prop) (j w : X → V) :
    equated left right j w ↔ ∃ v, Core.answers (Intersect left right) j w v v := by
  constructor
  · rintro ⟨x,h,k,e⟩
    exact ⟨j x,x,⟨h,k⟩,rfl,e.symm⟩
  · rintro ⟨_,x,⟨h,k⟩,u,v⟩
    exact ⟨x,h,k,u.trans v.symm⟩

/-- 失败若在新等式加入之前已经发生，只归为空交。
    另一种失败必须先有共同见证，再排除所有对角线取值。 -/
theorem two_causes (left right : X → Prop) (j w : X → V) :
    ¬equated left right j w ↔ Disjoint left right ∨
      (Overlap left right ∧ ∀ v, ¬Core.answers (Intersect left right) j w v v) := by
  rw [diagonal_iff,disjoint_iff]
  constructor
  · intro h
    by_cases e : Overlap left right
    · exact .inr ⟨e,fun v hit => h ⟨v,hit⟩⟩
    · exact .inl e
  · rintro (no|⟨_,no⟩) ⟨v,x,t,u,w'⟩
    · exact no ⟨x,t⟩
    · exact no v ⟨x,t,u,w'⟩

/-- 同一见证给出的答集包含于两边答集的交。若给定背景中能按读数重建右侧是否成立，
    就能拿左侧见证同时满足两侧，反向包含也成立。 -/
theorem common_readout (T l r : X → Prop) (q : X → V)
    (enough : Core.Determines T q r) (v : V) :
    Core.image (fun x => T x ∧ l x ∧ r x) q v ↔
      Core.image (Intersect T l) q v ∧ Core.image (Intersect T r) q v := by
  constructor
  · rintro ⟨x,⟨t,h,k⟩,e⟩
    exact ⟨⟨x,⟨t,h⟩,e⟩,⟨x,⟨t,k⟩,e⟩⟩
  · rintro ⟨⟨x,⟨t,h⟩,e⟩,⟨y,⟨s,k⟩,f⟩⟩
    exact ⟨x,⟨t,h,(enough y x s t (f.trans e.symm)) ▸ k⟩,e⟩

/-- 与实算用的有号规则、真析取共用一个模型。其他共同量、时序及限制留给 extra。 -/
theorem model_union (rules : List (Law Int)) (ops : List Options.Choice)
    (l r : HistoryQuery.State) (extra : HistoryQuery.State → Prop) :
    Possible (fun x => Derivations.Model rules ops (Core.Evidence.join l r) x ∧ extra x) ↔
    Overlap (fun x => Derivations.Model rules ops l x ∧ extra x)
      (fun x => Derivations.Model rules ops r x ∧ extra x) := by
  constructor
  · rintro ⟨x,⟨⟨inc,law⟩,rest⟩,ok⟩
    exact ⟨x,⟨⟨⟨fun a h => inc a (.inl h),law⟩,rest⟩,ok⟩,
      ⟨⟨fun a h => inc a (.inr h),law⟩,rest⟩,ok⟩
  · rintro ⟨x,⟨⟨⟨hl,law⟩,rest⟩,ok⟩,hr⟩
    exact ⟨x,⟨⟨fun a h => h.elim (hl a) (hr.1.1.1 a),law⟩,rest⟩,ok⟩

end General

abbrev Act := Modality.Core.Act

/-- 记载不足时，把所有未被原文排除的行动标记并列。
    有一个相容的不同人标记已足以破坏必然同指，无须断言明知异人。 -/
theorem identity_requires_evidence {allowed : Theory (Bool → Act)} {tag : Bool → Act}
    (ok : allowed tag)
    (different : (tag false).event.episode.course.person ≠
                 (tag true).event.episode.course.person) :
    ¬Forced allowed (fun f => f false = f true) := by
  intro h
  exact different (congrArg (fun x : Act => x.event.episode.course.person) (h.2 _ ok))

theorem later_is_separate (a b : Act) (time : Event → Nat)
    (h : a.event.Before time b.event) :
    a.event.episode.course = b.event.episode.course ∧ a ≠ b :=
  ⟨h.1 ▸ rfl,fun e => (Event.before_scope h).2.2.1 (congrArg Action.event e)⟩

/-! 取方向相反的两份资料，问同一组规范能否兼容。
    第一份给宜或本诊最终许可。第二份只给来源语境中的肯定，
    是否转作目标语境的肯定另行决定，目标还须有适用条件。 -/
abbrev Witness := Norms Act × Prop × Prop

def positive (a : Act) (adv perm : Prop) (m : Witness) :=
  Valid (Requires a adv) (Requires a perm) (fun _ => False) True True m.1

def caution (b : Act) (source active : Prop) (m : Witness) :=
  (source → m.2.1) ∧ Valid (fun _ => False) (fun _ => False)
    (Requires b (m.2.2 ∧ active)) True True m.1

def share (a b : Act) (adv perm source bridge active : Prop) :=
  ∃ m, positive a adv perm m ∧ caution b source active m ∧ (bridge → m.2.1 = m.2.2)

/-- 不预设宜即许可，也不由许可推断已经实施。使用原行动规范作必要性和充分性证明。 -/
theorem share_iff (a b : Act) (adv perm source bridge active : Prop) :
    share a b adv perm source bridge active ↔
      ¬(a = b ∧ (adv ∨ perm) ∧ source ∧ bridge ∧ active) := by
  constructor
  · rintro ⟨m,⟨yes,can,_,u,v⟩,⟨seen,_,_,no,_⟩,eq⟩ ⟨e,h,s,k,t⟩
    have hit := no a ⟨⟨(eq k) ▸ seen s,t⟩,e⟩
    exact h.elim (fun p => u trivial a (yes a ⟨p,rfl⟩) hit)
      (fun p => v trivial a (can a ⟨p,rfl⟩) hit)
  · intro ok
    have possible : Possible (Valid (Requires a adv) (Requires a perm)
        (Requires b ((source ∧ bridge) ∧ active)) True True) := by
      apply (valid_iff _ _ _ _ _).mpr
      constructor
      · rintro _ _ ⟨h,rfl⟩ ⟨⟨⟨s,k⟩,t⟩,e⟩
        exact ok ⟨e,.inl h,s,k,t⟩
      · rintro _ _ ⟨h,rfl⟩ ⟨⟨⟨s,k⟩,t⟩,e⟩
        exact ok ⟨e,.inr h,s,k,t⟩
    obtain ⟨m,x,y,z,ex⟩ := possible
    exact ⟨(m,source,source ∧ bridge),⟨x,y,fun _ => False.elim,ex⟩,
      ⟨id,fun _ => False.elim,fun _ => False.elim,z,ex⟩,
      fun k => propext ⟨fun s => ⟨s,k⟩,And.left⟩⟩

/-- 保留各自语境时连共同见证都存在，故两边各自也能扩充。
    再加等同后若无解，属于上面第二种原因。 -/
theorem prior_overlap (a b : Act) (adv perm source active : Prop) :
    Overlap (positive a adv perm) (caution b source active) := by
  obtain ⟨m,l,r,_⟩ := (share_iff a b adv perm source False active).mpr
    (fun bad => bad.2.2.2.1)
  exact ⟨m,l,r⟩

theorem after_equating (a b : Act) (adv perm source active : Prop) :
    (∃ v, Core.answers (Intersect (positive a adv perm) (caution b source active))
        (fun m => m.2.1) (fun m => m.2.2) v v) ↔
    ¬(a = b ∧ (adv ∨ perm) ∧ source ∧ active) := by
  rw [←diagonal_iff]
  have same : equated (positive a adv perm) (caution b source active)
      (fun m => m.2.1) (fun m => m.2.2) ↔ share a b adv perm source True active :=
    ⟨fun ⟨m,h,k,e⟩ => ⟨m,h,k,fun _ => e⟩,fun ⟨m,h,k,e⟩ => ⟨m,h,k,e trivial⟩⟩
  rw [same,share_iff,true_and]

/-- 若标准化后的来源与禁令已经锁定，原先两列各自有解。
    此时直接要求同键的一份见证，在正面被触发时就遇到空交。 -/
theorem already_opposed (a : Act) (adv perm : Prop) :
    let l := positive a adv perm
    let r := fun m : Witness => caution a True True m ∧ m.2.1 = m.2.2
    Possible l ∧ Possible r ∧ (Disjoint l r ↔ adv ∨ perm) := by
  dsimp only
  obtain ⟨m,u,_⟩ := prior_overlap a a adv perm True True
  obtain ⟨n,_,v,e⟩ := (share_iff a a False False True True True).mpr
    (fun bad => bad.2.1.elim id id)
  refine ⟨⟨m,u⟩,⟨n,v,e trivial⟩,?_⟩
  constructor
  · intro no
    apply Classical.byContradiction
    intro neither
    obtain ⟨w,h,k,eq⟩ := (share_iff a a adv perm True True True).mpr
      (fun bad => neither bad.2.1)
    exact no w h ⟨k,eq trivial⟩
  · rintro p w h ⟨k,eq⟩
    exact (share_iff a a adv perm True True True).mp ⟨w,h,k,fun _ => eq⟩
      ⟨rfl,p,trivial,trivial,trivial⟩

/-- 邵书整词试给宜、另案把范围放大为通禁时，单问最终许可，两边都可以不取许可。
    但一个模型不能同时给宜和禁。该反例不把未取许可写成明否。 -/
theorem hidden_advice (a : Act) :
    let l := positive a True False
    let r := fun m : Witness => caution a True True m ∧ m.2.1 = m.2.2
    let ask := fun m : Witness => m.1.permit a
    Disjoint l r ∧ Overlap (Core.image l ask) (Core.image r ask) := by
  dsimp only
  refine ⟨(already_opposed a True False).2.2.mpr (.inl trivial),False,?_,?_⟩
  · let m : Norms Act := ⟨fun _ => True,fun _ => False,fun _ => False,fun _ => False⟩
    exact ⟨(m,False,False),⟨fun _ _ => trivial,fun _ h => h.1,fun _ => id,
      fun _ _ _ => id,fun _ _ _ => id⟩,rfl⟩
  · let m : Norms Act := ⟨fun _ => False,fun _ => False,fun _ => True,fun _ => False⟩
    exact ⟨(m,True,True),⟨⟨id,fun _ => id,fun _ => id,fun _ _ => trivial,
      fun _ _ h => h.elim,fun _ _ h => h.elim⟩,rfl⟩,rfl⟩

/-- 在这里的宜、许可、禁令片段，单看被比较的目标动作是否禁止，
    就足以判断整列有无共同见证。对有其他限制的全表须逐项另验。 -/
theorem ban_suffices (a b : Act) (adv perm source bridge active : Prop) :
    let l := positive a adv perm
    let r := fun m : Witness => caution b source active m ∧ (bridge → m.2.1 = m.2.2)
    let q := fun m : Witness => m.1.ban b
    share a b adv perm source bridge active ↔ Overlap (Core.image l q) (Core.image r q) := by
  dsimp only
  constructor
  · rintro ⟨x,h,r⟩
    exact ⟨x.1.ban b,⟨x,h,rfl⟩,⟨x,r,rfl⟩⟩
  · rintro ⟨v,⟨x,⟨ad,pe,_,u,w⟩,hx⟩,⟨y,⟨⟨seen,_,_,no,_⟩,copy⟩,hy⟩⟩
    apply (share_iff _ _ _ _ _ _ _).mpr
    rintro ⟨rfl,h,s,k,t⟩
    have hy' : y.1.ban a := no a ⟨⟨(copy k) ▸ seen s,t⟩,rfl⟩
    have hit : x.1.ban a := (hy.trans hx.symm).mp hy'
    exact h.elim (fun p => u trivial a (ad a ⟨p,rfl⟩) hit)
      (fun p => w trivial a (pe a ⟨p,rfl⟩) hit)

/-- 标签在见证表外索引病程，表内 a 是本列的行动槽。若标签相同才要求共用本列。
    这与保留整张行动规范并分别代入原行动 a、b 的判断一致。 -/
def pieces (a : Act) (adv perm source bridge active : Prop)
    (side : Bool) (_ : Unit) (m : Witness) :=
  if side then caution a source active m ∧ (bridge → m.2.1 = m.2.2)
  else positive a adv perm m

theorem indexed_iff (a b : Act) (adv perm source bridge active : Prop) :
    assigned (fun _ => True) (fun i : Bool => if i then b else a)
      (pieces a adv perm source bridge active) () ↔
    share a b adv perm source bridge active := by
  have separate : assigned (fun _ => True) id (pieces a adv perm source bridge active) () := by
    apply (apart_iff _ _ _).mpr
    refine ⟨trivial,?_⟩
    rintro (_|_)
    · obtain ⟨m,l,_⟩ := prior_overlap a a adv perm source active
      exact ⟨m,l⟩
    · obtain ⟨m,_,r,x⟩ := (share_iff a a False False source bridge active).mpr
        (fun no => no.2.1.elim id id)
      exact ⟨m,r,x⟩
  have both : ¬assigned (fun _ => True) (fun i : Bool => if i then b else a)
      (pieces a adv perm source bridge active) () ↔
      a = b ∧ ¬share a a adv perm source bridge active := by
    rw [loss_iff separate,disjoint_iff]
    rfl
  rw [share_iff] at both ⊢
  grind

/-! 错误的试设：mix 抹去不同的行动标签，take 将所引的话归入该案当诊，
    cross 另把原话接成目标语境的判断，active 对应目标禁令的实际适用条件。
    whole 取脉浮大整词，floated 只说本次另给单称脉浮，可以同时为真。
    64 套读法中低两位都关时，单称脉浮才直接给最终许可。 -/
def direct (n : Nat) : Bool := n % 4 == 0
def every (_ : Nat) : Bool := true
def original (n : Nat) : Bool := n < 32

def scenario (a b : Act) (whole floated take cross mix : Bool)
    (active : Nat → Bool) (n : Nat) :=
  share a (if mix then a else b) whole (floated ∧ direct n) take cross (active n)

def lost (whole floated take cross mix : Bool) (active : Nat → Bool) :=
  (List.range 64).filter fun n =>
    take && cross && mix && active n && (whole || (floated && direct n))

theorem lost_iff (a b : Act) (different : a ≠ b)
    (whole floated take cross mix : Bool) (active : Nat → Bool) (n : Nat) :
    n ∈ lost whole floated take cross mix active ↔
    n < 64 ∧ ¬scenario a b whole floated take cross mix active n := by
  have acts : a = (if mix then a else b) ↔ mix = true := by
    cases mix <;> simp [different]
  simp only [lost,List.mem_filter,List.mem_range,scenario,share_iff,acts,
    Bool.and_eq_true,Bool.or_eq_true]
  grind

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem loss_counts (whole floated take cross mix : Bool) :
    (lost whole floated take cross mix every).length =
      (if take && cross && mix then if whole then 64 else if floated then 16 else 0 else 0) ∧
    (lost whole floated take cross mix original).length =
      (if take && cross && mix then if whole then 32 else if floated then 8 else 0 else 0) := by
  unfold lost
  generalize (take && cross && mix) = gate
  cases gate <;> cases whole <;> cases floated <;> decide

/-- 陈书案4叶（173）单称脉浮，案5张（175）明言风温。
    原诊已经具名，不需要再移按。以案1杨或案3吴代叶时，尚须另拆浮弦。 -/
theorem chen (split cross mix : Bool) :
    (lost false true true cross mix every).length = (if cross && mix then 16 else 0) ∧
    (lost false split true cross mix every).length =
      (if split && cross && mix then 16 else 0) := by
  rw [(loss_counts _ _ _ _ _).1,(loss_counts _ _ _ _ _).1]
  cases split <;> cases cross <;> cases mix <;> decide

/-- 邵书沈妇（248）与另案下的介按（231、240）。
    按语的归属、语境扩大、行动错合三者缺一，都不能由此排除读法。 -/
theorem shao (take cross mix : Bool) :
    (lost true false take cross mix every).length = (if take && cross && mix then 64 else 0) ∧
    (lost false true take cross mix every).length = (if take && cross && mix then 16 else 0) ∧
    (lost true false take cross mix original).length = (if take && cross && mix then 32 else 0) ∧
    (lost false true take cross mix original).length = (if take && cross && mix then 8 else 0) ∧
    (lost false false take cross mix every).length = 0 := by
  simp only [(loss_counts _ _ _ _ _).1,(loss_counts _ _ _ _ _).2]
  cases take <;> cases cross <;> cases mix <;> decide

end MedicalHarness.Unified.EvidenceComparison.CaseWitness
