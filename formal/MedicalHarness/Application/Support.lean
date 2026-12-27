import MedicalHarness.Global.Interpretation.FamilyCertificate
import MedicalHarness.Unified.Irredundance
import MedicalHarness.Unified.HerbAction
import MedicalHarness.Studies.WB02I

/-! 七书有号表中的补证及同条病机的转用。
    正向证成与筛除条件分列。前者向上封闭，后者要求可用域向下封闭。 -/
namespace MedicalHarness.Application.Support
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Unified

variable {A I X : Type}
abbrev Row (A : Type) := A → Prop

def add (e u : Row A) : Row A := fun a => e a ∨ u a
def rest (s e : Row A) : Row A := fun a => s a ∧ ¬e a

variable (F : I → Row A → Prop) (good : I → Row A → Prop) (e : Row A)

/-- i 指一处有据来源及其可能的析取成员。good 还核相容性和该成员未受阻。 -/
def offered (u : Row A) := ∃ i, Covered (F i) (add e u) ∧ good i (add e u)

def residual (u : Row A) :=
  ∃ i s, F i s ∧ u = rest s e ∧ good i (add e u)

/-- 把原表的正向闭合证书读成一条具名律的全部前件支持。 -/
theorem triggers (d : Solver.Provenance.Menu) (D : Interpretation.FamilyCertificate.Family)
    (G : Interpretation.FamilyCertificate.Table) (r : Law Int)
    (s : Interpretation.FamilyCertificate.Keys)
    (based : Interpretation.FamilyCertificate.Based d D G) (ok : D s)
    (closed : Interpretation.FamilyCertificate.Closed d G s) :
    Covered (Interpretation.FamilyCertificate.body G r.needs) s ↔
    contains (Interpretation.FamilyCertificate.provable d s) r.needs := by
  rw [Interpretation.FamilyCertificate.body_iff,
      Interpretation.FamilyCertificate.exact_atoms based ok closed]

/-- 对任意外给菜单，能补成当且仅当容得下一项经原病史重审的剩余支持。
    可以给多个同名来源，不要求补项后仍保留原先每个有据成员。 -/
theorem menu_iff
    (down : ∀ i u v, Within u v → good i v → good i u) (menu : Row A) :
    (∃ u, Within u menu ∧ offered F good e u) ↔ Covered (residual F good e) menu := by
  constructor
  · rintro ⟨u,sub,i,⟨s,item,part⟩,accepted⟩
    have within : Within (rest s e) u :=
      (Irredundance.remaining_iff s u e).mp
        (fun a h => (part a h).symm)
    refine ⟨rest s e,⟨i,s,item,rfl,down i _ (add e u) ?_ accepted⟩,fun a h => sub a (within a h)⟩
    exact fun a h => h.imp_right (within a)
  · rintro ⟨u,⟨i,s,item,rfl,accepted⟩,sub⟩
    refine ⟨_,sub,i,⟨s,item,?_⟩,accepted⟩
    intro a h
    exact (Classical.em (e a)).imp_right (fun n => ⟨h,n⟩)

def smallest (P : Row A → Prop) (u : Row A) :=
  P u ∧ ∀ v, Within v u → P v → Within u v

/-- 先扣原证，再在所有来源之间取极小。即使完整可行性本身不单调，仍恰好无漏。 -/
theorem residual_iff (down : ∀ i u v, Within u v → good i v → good i u) (u : Row A) :
    smallest (offered F good e) u ↔ smallest (residual F good e) u := by
  have shrink (v : Row A) (h : offered F good e v) :=
    (menu_iff F good e down v).mp ⟨v,fun _ => id,h⟩
  have use (v : Row A) (h : residual F good e v) : offered F good e v := by
    obtain ⟨i,s,item,rfl,ok⟩ := h
    exact ⟨i,⟨s,item,fun a ha => (Classical.em (e a)).imp_right (fun n => ⟨ha,n⟩)⟩,ok⟩
  constructor
  · rintro ⟨hit,minimal⟩
    obtain ⟨v,r,b⟩ := shrink u hit
    have eq : v = u := funext fun a => propext ⟨b a,minimal v b (use v r) a⟩
    exact ⟨eq ▸ r, fun w part hw => minimal w part (use w hw)⟩
  · rintro ⟨hit,minimal⟩
    refine ⟨use u hit,?_⟩
    intro v sub h
    obtain ⟨w,r,b⟩ := shrink v h
    exact fun a ha => b a (minimal w (fun x h' => sub x (b x h')) r a ha)

section Terminal
variable {B : Type} (T : X → Prop) (pos neg more : X → B → Prop)

def table (z : X × (B → Prop)) := T z.1 ∧ HerbAction.Allowed (pos z.1) (neg z.1) z.2

def expanded := table T (fun x a => pos x a ∨ more x a) neg

/-- 末端只记建议，没有后继依赖这些标记。多接一条理由后，
    保住全部前段病史只要求新增理由不遇同次反证。 -/
theorem histories_iff (ok : ∀ x, T x → ∀ a, pos x a → ¬neg x a) :
    ExactProjection T (expanded T pos neg more) Prod.fst ↔
      ∀ x, T x → ∀ a, more x a → ¬neg x a := by
  constructor
  · intro h x t a w n
    obtain ⟨⟨y,r⟩,⟨_,u,v⟩,rfl⟩ := (h x).mp t
    exact v a n (u a (.inr w))
  · intro enough
    apply Core.projection
    · exact fun _ h => h.1
    · exact fun x t => ⟨(x,fun a => pos x a ∨ more x a),
        ⟨t,fun _ => id,fun a n z => z.elim (fun u => ok x t a u n)
          (fun u => enough x t a u n)⟩,rfl⟩

/-- 保留旧表连同全部原有末端取值的条件更强。用只取原正据的一行即可检验。 -/
theorem all_rows_iff (ok : ∀ x, T x → ∀ a, pos x a → ¬neg x a) :
    (∀ z, table T pos neg z → expanded T pos neg more z) ↔
      ∀ x, T x → ∀ a, more x a → pos x a := by
  constructor
  · intro h x t a w
    have base : table T pos neg (x,pos x) := ⟨t,fun _ => id,fun b n y => ok x t b y n⟩
    exact (h _ base).2.1 a (.inr w)
  · rintro h ⟨x,r⟩ ⟨t,u,v⟩
    exact ⟨t,fun a z => u a (z.elim id (h x t a)),v⟩
end Terminal

open MedicalHarness.Studies

/-- 中焦八十五条。只让本句前三组所见供给同句“湿蕴”的条件位。
    零散湿蕴不能倒推其余输入，也不在本条以外复制这个判断。 -/
def enter (reuse : Bool) (g : List String) :=
  if reuse && (["舌白脘闷","寒起四末","渴喜热饮"].all g.contains) then "湿蕴" :: g else g

theorem malarial_iff (g : List String) (reuse : Bool) :
    "湿疟、厚朴草果汤" ∈ WBCore.answers WB02K.paths[0] (enter reuse g) ↔
    "舌白脘闷" ∈ g ∧ "寒起四末" ∈ g ∧ "渴喜热饮" ∈ g ∧ (reuse ∨ "湿蕴" ∈ g) := by
  rw [WBCore.answers_iff]
  have shape : WB02K.paths[0].needs = ["舌白脘闷","寒起四末","渴喜热饮","湿蕴"] := by decide
  have option : "湿疟、厚朴草果汤" ∈ WB02K.paths[0].options := by decide
  rw [shape,and_iff_left option]
  simp [enter]
  split <;> simp_all <;> grind

/-- 中焦六十五条。题域中的湿温已另定。两处释义只在本条条件位使用。 -/
def note (heat site : Bool) (g : List String) :=
  (if heat && g.contains "舌色灰滞" && g.contains "面目萎黄" then ["湿聚热蒸"] else []) ++
  (if site && g.contains "寒战热炽" then ["蕴于经络"] else []) ++ g

theorem separate_notes (heat site : Bool) :
    let g := ["寒战热炽","骨骱烦疼","舌色灰滞","面目萎黄"]
    ("湿痹、宣痹汤" ∈ WBCore.answers WB02I.paths[0] (note heat site g) ↔ heat ∧ site) ∧
    (∀ t ∈ g, WBCore.answers WB02I.paths[0] (note heat site (g.filter (· != t))) = []) := by
  cases heat <;> cases site <;> decide

end MedicalHarness.Application.Support
