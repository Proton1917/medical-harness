import MedicalHarness.Application.Obstruction
import MedicalHarness.Unified.Irredundance

/-! 将一个可行决定换成至多 k 个名称的名单。只求与每个原案所记集合相交。
    这是资料揭示后的表示下界，不是对新病例的预测。 -/
namespace MedicalHarness.Application.Width
open MedicalHarness.Unified

variable {X A O : Type}

def hits (Y : X → A → Prop) (x : X) (l : List A) := ∃ a ∈ l, Y x a

/-- 逐个非空报告组求最短名单即解全题。名单可以随报告改变。 -/
theorem lists_iff (T : X → Prop) (R : X → O → Prop) (Y : X → A → Prop) (k : Nat) :
    (∃ f : O → List A, (∀ o, (f o).length ≤ k) ∧ ∀ x o, T x → R x o → hits Y x (f o)) ↔
      Obstruction.Selects (fun x (l : {s : List A // s.length ≤ k}) => hits Y x l.val) T R := by
  rw [Obstruction.selection_iff]
  constructor
  · rintro ⟨f,len,cover⟩ o _
    exact ⟨⟨f o,len o⟩,fun x h => cover x o h.1 h.2⟩
  · intro possible
    have one (o : O) : ∃ l : List A, l.length ≤ k ∧ ∀ x, T x → R x o → hits Y x l := by
      by_cases h : MedicalHarness.Global.Reachable T (fun x => R x o)
      · obtain ⟨l,v⟩ := possible o h
        exact ⟨l.val,l.property,fun x t r => v x ⟨t,r⟩⟩
      · exact ⟨[],Nat.zero_le _,fun x t r => (h ⟨x,t,r⟩).elim⟩
    obtain ⟨f,h⟩ := (Core.fixed (fun o (l : List A) =>
      l.length ≤ k ∧ ∀ x, T x → R x o → hits Y x l)).mpr one
    exact ⟨f,fun o => (h o).1,fun x o => (h o).2 x⟩

/-- 共同报告中的若干案，若任意两案没有同一可计的名称，就必须各占一位。 -/
theorem separated (Y : X → A → Prop) (rows : List X) (nd : rows.Nodup)
    (apart : ∀ x ∈ rows, ∀ y ∈ rows, ∀ a, Y x a → Y y a → x = y)
    (l : List A) (cover : ∀ x ∈ rows, hits Y x l) : rows.length ≤ l.length :=
  Irredundance.count nd Y cover apart

namespace Cases

structure Entry where
  key : String
  yes : List String
  no : List String
  names : List String
  deriving DecidableEq

/-- 三书连续层中可定方名的十八案。保留当诊给证，只加同次自汗、渴甚的上位读数。
    明否汗出也限定本题的自汗取值。每行原段和符号在 width.py 中由两表重读。 -/
def sample : List Entry := [
  ⟨"A03", ["发热","头痛","干呕","恶风","汗出","鼻鸣"], [], ["桂枝汤"]⟩,
  ⟨"A04", ["咳"], [], ["大半夏汤"]⟩,
  ⟨"A06", [], [], ["厥证返魂丹","至宝丹"]⟩,
  ⟨"A07", [], [], ["二参竹沥汤","牛黄清心丸"]⟩,
  ⟨"A09", ["汗出"], [], ["桂枝加龙骨牡蛎汤"]⟩,
  ⟨"A10", [], [], ["八珍汤"]⟩,
  ⟨"D01", ["口渴"], ["头痛"], ["小柴胡汤"]⟩,
  ⟨"D02", [], ["发热"], ["大陷胸汤"]⟩,
  ⟨"D03", ["发热","汗出","自汗"], [], ["桂枝加附子汤"]⟩,
  ⟨"D04", ["伤寒","头痛","恶寒"], ["汗出","自汗"], ["麻黄汤"]⟩,
  ⟨"D05", ["伤寒","头痛"], ["汗出","自汗"], ["大青龙汤"]⟩,
  ⟨"D06", ["伤寒","发热","头痛","恶寒"], ["汗出","自汗"], ["麻黄汤"]⟩,
  ⟨"D07", ["伤寒","发热","头痛","恶寒"], ["汗出","自汗"], ["桂枝麻黄各半汤"]⟩,
  ⟨"D08", ["口渴","汗出","湿温","自汗"], [], ["三仁汤","大黄黄连泻心汤"]⟩,
  ⟨"D09", ["湿温"], [], ["泻心汤"]⟩,
  ⟨"D10", ["湿温"], ["恶寒","面赤"], ["白虎加人参汤"]⟩,
  ⟨"D11", ["汗出","湿温","自汗"], [], ["清凉承气汤"]⟩,
  ⟨"D12", ["口渴","温热","渴甚"], ["汗出","自汗"], ["增液承气汤","白虎汤"]⟩]

abbrev Report := String → Bool

/-- 只要求和原记录不冲突。未记位置不参与约束。 -/
def compatible (r : Entry) (o : Report) :=
  (∀ s ∈ r.yes, o s = true) ∧ ∀ s ∈ r.no, o s = false

def valid (o : Report) :=
  (o "自汗" → o "汗出") ∧ (o "渴甚" → o "口渴")

def named (r : Entry) (a : String) := a ∈ r.names

def agrees (r : Entry) (s : String) (b : Bool) :=
  (!(r.yes.contains s) || b) && (!(r.no.contains s) || !b)

def keep (fever head sweat : Bool) (r : Entry) :=
  agrees r "发热" fever && agrees r "头痛" head && agrees r "汗出" sweat

def names (fever head sweat : Bool) :=
  (sample.filter (keep fever head sweat)).map (fun r => r.names.headD "")

private theorem actual {r : Entry} {o : Report} (h : compatible r o) (s : String) :
    agrees r s (o s) = true := by
  have a := h.1 s
  have b := h.2 s
  simp [agrees]
  grind

theorem upper :
    (∀ f h s : Bool, (names f h s).length ≤ 11) ∧
    ∀ r ∈ sample, ∀ o, compatible r o → hits named r (names (o "发热") (o "头痛") (o "汗出")) := by
  refine ⟨by decide,?_⟩
  intro r hr o h
  have ok : ∀ a ∈ sample, a.names.headD "" ∈ a.names := by decide
  exact ⟨_,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [keep,actual h]⟩,rfl⟩,ok _ hr⟩

def common : Report := fun s => ["咳","汗出","口渴","自汗","湿温"].contains s

def fibre := sample.filter fun r => r.yes.all common && r.no.all fun k => !common k

private theorem fibre_data :
    fibre.Nodup ∧ fibre.length = 11 ∧ valid common ∧
    ∀ x ∈ fibre, ∀ y ∈ fibre, ∀ a ∈ x.names, a ∈ y.names → x = y := by
  unfold valid
  decide

/-- 即使使用完整的补全签名和可用病类，最坏的同一读数也不能少于十一名。 -/
theorem lower (f : Report → List String)
    (h : ∀ r ∈ sample, ∀ o, valid o → compatible r o → hits named r (f o)) :
    11 ≤ (f common).length := by
  obtain ⟨nd,len,v,apart⟩ := fibre_data
  rw [←len]
  apply separated named fibre nd apart
  intro r hr
  obtain ⟨hs,both⟩ := List.mem_filter.mp hr
  apply h r hs _ v
  simpa [List.all_eq_true,compatible] using both

end Cases
end MedicalHarness.Application.Width
