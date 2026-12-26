import MedicalHarness.Global.Replay

/-! 把各输入列中的局部编号送到同一解释。列号仅供存储，不充当医学对象。 -/
namespace MedicalHarness.Global.Interpretation
open MedicalHarness.Global.Joint

variable {I A B : Type}

/-- 空后件表示拒绝。将全局的正反约束显式并入待验规则。 -/
def augment (laws : Law Int → Prop) (q : Law Int) :=
  laws q ∨ ∃ a : Int, q = ⟨[a,-a],none⟩

theorem signed_iff (laws : Law Int → Prop) (given m : Int → Prop) :
    fits (augment laws) given m ↔ fits laws given m ∧ Replay.consistent m := by
  constructor
  · rintro ⟨g,all⟩
    refine ⟨⟨g,fun q h => all q (.inl h)⟩,?_⟩
    intro a p n
    obtain ⟨_,e,_⟩ := all _ (.inr ⟨a,rfl⟩) (by simp [contains,p,n])
    contradiction
  · rintro ⟨⟨g,all⟩,ok⟩
    refine ⟨g,?_⟩
    rintro q (h|⟨a,rfl⟩)
    · exact all q h
    · intro h
      exact False.elim (ok a (h _ (by simp)) (h _ (by simp)))

/-- 编号替换不改变前件个数、方向或拒绝条件。 -/
def ground (decode : B → A) (r : Law B) : Law A :=
  ⟨r.needs.map decode, r.gives.map decode⟩

theorem ground_iff (decode : B → A) (q : Law B) (v : A → Prop) :
    obey v (ground decode q) ↔ obey (v ∘ decode) q := by
  cases q with
  | mk xs h => cases h <;> simp [ground,obey,contains]

/-- 若多列引用一个已绑定对象上的同一命题，各列对它的赋值必须相同。
    同一列内有多个编号指向同一命题时也适用。 -/
def Coherent (decode : I → B → A) (table : I → B → Prop) :=
  ∀ i j a b, decode i a = decode j b → (table i a ↔ table j b)

theorem coherent_iff (decode : I → B → A) (table : I → B → Prop) :
    Coherent decode table ↔ ∃ v : A → Prop, ∀ i, table i = v ∘ decode i := by
  constructor
  · intro h
    refine ⟨fun x => ∃ j b, decode j b = x ∧ table j b,?_⟩
    intro i
    funext a
    exact propext ⟨fun t => ⟨i,a,rfl,t⟩,
      fun ⟨j,b,e,t⟩ => (h j i b a e).mp t⟩
  · rintro ⟨v,h⟩ i j a b eq
    simp only [h,Function.comp_apply,eq]

def unionLaws (decode : I → B → A) (rows : I → Law B → Prop) (q : Law A) :=
  ∃ i r, rows i r ∧ ground (decode i) r = q

def unionFacts (decode : I → B → A) (given : I → B → Prop) (a : A) :=
  ∃ i b, given i b ∧ decode i b = a

theorem table_iff (decode : I → B → A) (rows : I → Law B → Prop)
    (given : I → B → Prop) (v : A → Prop) :
    fits (unionLaws decode rows) (unionFacts decode given) v ↔
      ∀ i, fits (rows i) (given i) (v ∘ decode i) := by
  constructor
  · rintro ⟨g,h⟩ i
    exact ⟨fun a t => g _ ⟨i,a,t,rfl⟩,
      fun r hr => (ground_iff _ _ _).mp (h _ ⟨i,r,hr,rfl⟩)⟩
  · intro h
    constructor
    · rintro _ ⟨i,b,t,rfl⟩
      exact (h i).1 _ t
    · rintro _ ⟨i,r,t,rfl⟩
      exact (ground_iff _ _ _).mpr ((h i).2 _ t)

/-- 全体共存要求一次拼接。各列单独存在模型只给出右侧的第二个条件。 -/
theorem joint_table_iff (decode : I → B → A) (rows : I → Law B → Prop)
    (given : I → B → Prop) :
    Possible (fits (unionLaws decode rows) (unionFacts decode given)) ↔
    ∃ table : I → B → Prop, Coherent decode table ∧ ∀ i, fits (rows i) (given i) (table i) := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨fun i => v ∘ decode i,(coherent_iff _ _).mpr ⟨v,fun _ => rfl⟩,
      (table_iff _ _ _ _).mp h⟩
  · rintro ⟨table,h,m⟩
    obtain ⟨v,e⟩ := (coherent_iff _ _).mp h
    exact ⟨v,(table_iff _ _ _ _).mpr (fun i => e i ▸ m i)⟩

/-- 同一编号域输入也必须按实参重新解释。安全列的最小闭包可直接作见证，
    但实际存表的每个已知和未知取值都必须能在共享处相容。 -/
theorem replay_joint (decode : I → Int → A) (rows : List (Law Int))
    (given : I → Int → Prop) (m : Replay.Columns) (index : I → Nat)
    (back : rows.all (Replay.back m))
    (kept : ∀ i a, given i a → index i ∈ Replay.values m a)
    (sign : ∀ i, Replay.consistent (column (Replay.values m) (index i)))
    (agree : Coherent decode (fun i => column (Replay.values m) (index i))) :
    Possible (fits (unionLaws decode (fun _ => augment (· ∈ rows))) (unionFacts decode given)) := by
  apply (joint_table_iff _ _ _).mpr
  refine ⟨_,agree,fun i => (signed_iff _ _ _).mpr ⟨⟨kept i,?_⟩,sign i⟩⟩
  exact fun r hr => Replay.back_sound _ _ (List.all_eq_true.mp back r hr) _

end MedicalHarness.Global.Interpretation
