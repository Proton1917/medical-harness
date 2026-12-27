import MedicalHarness.Unified.Core
import MedicalHarness.Global.Interpretation.Objects
import MedicalHarness.Studies.WBMoreRecipes1

/-! 一个制本的同一药位可以有多条处理记录。来源有序，所据的前件也随来源而定。
本节保留原有的结论原子，检验能否从整组及合用规则恢复各条记录。 -/
namespace MedicalHarness.Unified.Preparation
open MedicalHarness.Global MedicalHarness.Global.Joint
open MedicalHarness.Global.Interpretation.Objects
open MedicalHarness.Studies.WBMoreRecipes1

variable {S V K A I : Type}

/-- 按同一药位的分项次序同时投影来源和值。即使有重复动作，也可逐项逆推。 -/
theorem ordered_restore (xs : List (S × V)) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [ih]

theorem ordered_unique (xs ys : List (S × V)) (order : xs.map Prod.fst = ys.map Prod.fst)
    (values : xs.map Prod.snd = ys.map Prod.snd) : xs = ys := by
  let p (r : List (S × V)) := (r.map Prod.fst,r.map Prod.snd)
  exact (Core.recover_iff (fun _ => True) p id).mp
    ⟨fun t => t.1.zip t.2,fun r _ => ordered_restore r⟩ xs ys trivial trivial
    (Prod.ext order values)

/-- 两项译值确有差别时，允许解码者使用任意附加资料，充要条件是两项可区分。 -/
theorem pair_decoder (a b : K) (u v : V) (ne : u ≠ v) :
    (∃ f : K → V, f a = u ∧ f b = v) ↔ a ≠ b := by
  letI : Nonempty V := ⟨u⟩
  simpa [Core.Determines,ne,Ne.symm ne,eq_comm (a := b)] using
    (Core.recover_iff (fun _ : Bool => True) (fun i => if i then b else a)
      (fun i => if i then v else u))

/-- 核同一药位上确有两处所据原文。简体释义的切分另由分项对读检验。 -/
theorem four_wordings :
    form01C[3].entries[3].drug.wording = "磁石（水煮二斤，搗煎去渣入後藥）" ∧
    form01H[3].entries[8].drug.wording = "枇杷葉（去淨毛，炙，六分）" ∧
    form01I[2].entries[34].drug.wording =
      "大黃（八兩，共為細末，以高米醋一斤半，熬濃，曬乾為末，再加醋熬，如是三次，曬乾，末之）" ∧
    form01I[3].entries[8].drug.wording = "小茴香（六分，酒浸，與當歸同炒黑）" :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- 紫雪丹磁石的两条记录连公式、律和整组都相同。附加资料若也相同就无解。 -/
theorem magnet_collision (extra : K) :
    ¬∃ f : (Nat × Nat × List String × K) → String,
      f (39858,36678,["水煮","捣煎去渣入后药"],extra) = "水煮" ∧
      f (39858,36678,["水煮","捣煎去渣入后药"],extra) = "捣煎去渣入后药" :=
  fun h => ((pair_decoder _ _ _ _ (by decide)).mp h) rfl

section Expansion

/-- s 遍历当前配置中生效的来源。前件齐全才读该来源，且每次读取必须有原结论。 -/
def Expanded (base : Theory (I → A → Prop)) (e : S → Entry K V A)
    (z : (I → A → Prop) × (I → S → Prop)) :=
  base z.1 ∧ (∀ i s, contains (z.1 i) (e s).requires → z.2 i s) ∧
    ∀ i s, z.2 i s → contains (z.1 i) (e s).requires ∧ z.1 i (e s).result

/-- 逐来源读出恰有一个扩充。原律必须成立，不能用没有前件的同名头代替。 -/
theorem expansion_iff (base : Theory (I → A → Prop)) (e : S → Entry K V A)
    (m : I → A → Prop) (read : I → S → Prop) :
    Expanded base e (m,read) ↔
      base m ∧ (∀ i s, obey (m i) (e s).rule) ∧
        read = fun i s => contains (m i) (e s).requires := by
  constructor
  · rintro ⟨h,go,back⟩
    exact ⟨h,fun i s req => ⟨_,rfl,(back i s (go i s req)).2⟩,
      funext fun i => funext fun s => propext ⟨fun p => (back i s p).1,go i s⟩⟩
  · rintro ⟨h,ok,rfl⟩
    refine ⟨h,fun _ _ p => p,?_⟩
    intro i s req
    obtain ⟨a,eq,ha⟩ := ok i s req
    exact ⟨req,(Option.some.inj eq).symm ▸ ha⟩

theorem exact_projection (base : Theory (I → A → Prop)) (e : S → Entry K V A)
    (included : ∀ m, base m → ∀ i s, obey (m i) (e s).rule) :
    ExactProjection base (Expanded base e) Prod.fst :=
  Core.projection _ _ _ (fun _ h => h.1) fun m h =>
    ⟨(m,_),(expansion_iff base e m _).mpr ⟨h,included m h,rfl⟩,rfl⟩

end Expansion

section Recovery

/-- 只在已给定的列上试验。先见原结论，再复核本条前件中被选中的项。 -/
def Recovers (m : I → A → Prop) (e : S → Entry K V A) (keep : A → Prop) :=
  ∀ i s, (m i (e s).result ∧ ∀ a ∈ (e s).requires, keep a → m i a) ↔
    contains (m i) (e s).requires

def Missing (m : I → A → Prop) (e : S → Entry K V A) (i : I) (s : S) (a : A) :=
  a ∈ (e s).requires ∧ ¬m i a

def Needed (m : I → A → Prop) (e : S → Entry K V A) (a : A) :=
  ∃ i s, m i (e s).result ∧ Missing m e i s a

/-- 已见结论时，复核必须在每个非空缺项集中查到至少一项。 -/
theorem recheck_iff (m : I → A → Prop) (e : S → Entry K V A)
    (ok : ∀ i s, obey (m i) (e s).rule) (keep : A → Prop) :
    Recovers m e keep ↔ ∀ i s, m i (e s).result → (∃ a, Missing m e i s a) →
      ∃ b, Missing m e i s b ∧ keep b := by
  constructor
  · rintro read i s head ⟨a,ha,no⟩
    apply Classical.byContradiction
    intro miss
    exact no ((read i s).mp ⟨head,fun b hb k =>
      Classical.byContradiction (fun t => miss ⟨b,⟨hb,t⟩,k⟩)⟩ a ha)
  · intro hits i s
    constructor
    · rintro ⟨head,checks⟩ a ha
      apply Classical.byContradiction
      intro bad
      obtain ⟨b,⟨hb,no⟩,k⟩ := hits i s head ⟨a,ha,bad⟩
      exact no (checks b hb k)
    · intro u
      obtain ⟨a,eq,ha⟩ := ok i s u
      exact ⟨(Option.some.inj eq).symm ▸ ha,fun a h _ => u a h⟩

/-- 若任何原结论所在的列对该来源至多缺一个前件，则所有缺项的并集
是唯一最小复核集。每个缺项都由同一列提供撤除它会误读的见证。 -/
theorem least_recheck (m : I → A → Prop) (e : S → Entry K V A)
    (ok : ∀ i s, obey (m i) (e s).rule)
    (one : ∀ i s, m i (e s).result →
      ∀ a b, Missing m e i s a → Missing m e i s b → a = b) (keep : A → Prop) :
    Recovers m e keep ↔ ∀ a, Needed m e a → keep a := by
  rw [recheck_iff m e ok]
  constructor
  · rintro hits a ⟨i,s,head,ha⟩
    obtain ⟨b,hb,k⟩ := hits i s head ⟨a,ha⟩
    exact one i s head b a hb ha ▸ k
  · rintro all i s head ⟨a,ha⟩
    exact ⟨a,ha,all a ⟨i,s,head,ha⟩⟩

end Recovery

/-- 化癥回生丹第 35 位，先一项和末一项同头。两列分别只取核对此处所需的三项。 -/
def rhubarb (last : Bool) : Entry String Bool Nat :=
  if last then ⟨"晒干为末",true,[52756,52829],52826⟩
  else ⟨"细末加高米醋一斤半熬浓晒干磨末",true,[52756],52826⟩

def exampleColumn (timed : Bool) (a : Nat) :=
  a = 52756 ∨ a = 52826 ∨ (a = 52829 ∧ timed = true)

theorem rhubarb_witness :
    (∀ i s, obey (exampleColumn i) (rhubarb s).rule) ∧
    (∀ i, contains (exampleColumn i) (rhubarb false).requires) ∧
    (∀ i, contains (exampleColumn i) (rhubarb true).requires ↔ i = true) := by
  refine ⟨fun i s _ => ⟨_,rfl,?_⟩,?_,?_⟩
  · cases s <;> exact Or.inr (Or.inl rfl)
  · intro i
    simp [contains,rhubarb,exampleColumn]
  · intro i
    simp [contains,rhubarb,exampleColumn]

/-- 两列都已选此方，见相同头。在这两列上，能辨出末项恰须复核末次醋熬后的标志。 -/
theorem time_required (keep : Nat → Prop) :
    Recovers exampleColumn rhubarb keep ↔ keep 52829 := by
  have gap (i s : Bool) (a : Nat) :
      Missing exampleColumn rhubarb i s a ↔ i = false ∧ s = true ∧ a = 52829 := by
    cases i <;> cases s <;> simp [Missing,exampleColumn,rhubarb] <;> omega
  rw [least_recheck _ _ rhubarb_witness.1 (by simp only [gap]; grind)]
  simp [Needed,gap,exampleColumn,rhubarb]

end MedicalHarness.Unified.Preparation
