import MedicalHarness.Unified.LayerCosts.Cases.AlphaBook
import MedicalHarness.Unified.LayerCosts.Cases.M409

/-! 在同一次选取的 409 条律上核验甲、丙和 36155 首步的抵扣范围。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}
    {p : M409.Point} {s : Sheet} {t : Clause Int B}

/-- 无指定撤项时核对显后件，有指定撤项时先查该项能否被读取。
    仍可能重合的点，另查补回模型或扩大撤项模型。 -/
private def Away (s : Sheet) (p : M409.Point) :=
  (p.key = 0 ∧ p.head ∉ s.targets) ∨
  (p.key ≠ 0 ∧ ∀ i ∈ s.inputs, p.key ∉ s.values i) ∨
  (p.head ≠ 0 ∧ ∀ y ∈ s.targets, subset p.top (s.counters y) = true) ∨
  (p.key ≠ 0 ∧ p.head ≠ 0 ∧ p.head ∉ s.targets ∧
    ∃ i ∈ s.inputs, ∀ j ∈ s.inputs, j ≠ i → subset (s.values j) p.off = true)

private instance (s : Sheet) (p : M409.Point) : Decidable (Away s p) := by
  unfold Away
  infer_instance

private theorem apart (e : Exact rs source Replay.consistent hidden)
    (v : s.block.Valid source Replay.consistent) (old : p.Paid rs t)
    (no : Away s p) : ¬Path s rs t := by
  rintro ⟨a,used⟩
  rcases no with ⟨fixed,out⟩|⟨key,absent⟩|⟨add,wide⟩|⟨key,add,out,i,_,wide⟩
  · obtain ⟨_,y,_,col,_,_,eq,_,_,kind⟩ := used
    obtain rfl := Option.some.inj (eq.symm.trans (M409.gives_head old fixed))
    exact out ((show p.head = y from kind).symm ▸ col)
  · obtain ⟨i,y,_,_,cell,on,_⟩ := used
    have h : erase (s.block.row i) y p.key := on _ (M409.reads_key old key)
    exact absent i cell.1 h.1.2
  · apply used.not_paid e v old.mem (M409.Point.insert.mpr ⟨add,rfl⟩) _ old.pays
    intro y hy x hx
    exact sub_iff.mp (wide y hy) x (List.mem_cons.mpr (Or.symm hx))
  · have copy := used
    obtain ⟨_,y,z,col,_,_,eq,_,_,kind⟩ := copy
    cases z with
    | inl x =>
      have shape := old.pays.1.2
      rw [eq] at shape
      have same : p.head = x := shape.2.1 _ (M409.Point.insert.mpr ⟨add,rfl⟩)
      exact out ((same.trans (show x = y from kind)).symm ▸ col)
    | inr b =>
      exact old.absent key b eq (survives old.mem used eq i fun j ne x hx =>
        sub_iff.mp (wide j hx.1 ne) x hx.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem checked : ∀ i ∈ M409.ids, i ∈ credits ∨
    (Away alpha (M409.row i) ∧ Away gamma (M409.row i) ∧
      (34973 ∈ (M409.row i).w → (M409.row i).key = 0 ∧ (M409.row i).head ≠ 36155)) :=
  by decide +kernel

theorem overlap (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs) :
    ∀ t ∈ m.list, Base rs t → t ∈ credits.map m.pick := by
  intro t ht base
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have old := m.paid i hi
  rcases checked i hi with yes|⟨a,c,l⟩
  · exact List.mem_map.mpr ⟨i,yes,rfl⟩
  exfalso
  rcases base with path|path|first
  · exact apart e alpha_valid old a path
  · exact apart e gamma_valid old c path
  obtain ⟨fixed,ne⟩ := l (old.pays.1.1 _ first.2.2.1)
  have head := M409.gives_head old fixed
  rcases first.2.2.2 with vis|⟨_,hid,_⟩
  · exact ne (Sum.inl.inj (Option.some.inj (head.symm.trans vis)))
  cases Option.some.inj (head.symm.trans hid)

end MedicalHarness.Unified.LayerCosts.Alpha

/-! 三个复核输入都增给 35979。旧试验的可见前件和甲、丙的行模型已足以
    定位直接读者。另查给出 33825 的显律是否只能落在甲的本列。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight Tight.Expanded

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}

/-- 两块的原模型和 36155 的首步都没有 35979。 -/
private theorem base_without {t : Clause Int B} (u : Base rs t) :
    Sum.inl 35979 ∉ t.needs := by
  intro read
  have absent (s : Sheet) (p : Path s rs t)
      (test : ∀ i ∈ s.inputs, 35979 ∉ s.values i) : False := by
    obtain ⟨_,i,y,_,_,cell,on,_⟩ := p
    have yes : erase (s.block.row i) y 35979 := on _ read
    exact test i cell.1 yes.1.2
  rcases u with a|c|l
  · exact absent alpha a (by decide +kernel)
  · exact absent gamma c (by decide +kernel)
  · exact (by decide : 35979 ∉ left) (l.1 _ read)

private theorem one_reader : ∀ i ∈ M409.ids,
    35979 ∈ (M409.row i).w → i = 25193 := by decide +kernel

/-- 三路要在已分配范围内直接读 35979，只可能用同一条旧律。 -/
theorem readers (_e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (_engaged : ∀ i ∈ credits, Base rs (m.pick i)) :
    ∀ i ∈ ([33830,33831,34973] : Terms), ∀ t ∈ rs, t ∈ m.list ∨ Base rs t →
      Scope.Pays source rs (Direct.readRange i) t → t = m.pick 25193 := by
  intro i _ t _ used pay
  obtain ⟨x,eq,read⟩ := pay.required (· = 35979) (List.mem_singleton_self _)
  subst x
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (used.resolve_right (fun u => base_without u read))
  rw [one_reader j hj ((m.paid j hj).pays.1.1 _ read)]

/-- 丙不含 33825，36155 的首步也不能以它为显后件。 -/
private theorem on_alpha {t : Clause Int B} (u : Base rs t)
    (out : t.gives = some (.inl 33825)) : Path alpha rs t := by
  rcases u with a|⟨_,_,y,z,col,_,_,give,_,_,kind⟩|l
  · exact a
  · obtain rfl := Option.some.inj (give.symm.trans out)
    have same : (33825 : Int) = y := kind
    exact ((by decide : 33825 ∉ gamma.targets) (same.symm ▸ col)).elim
  · rcases l.2.2.2 with give|⟨_,give,_⟩
    · exact ((by decide : (33825 : Int) ≠ 36155) (Sum.inl.inj (Option.some.inj
        (out.symm.trans give)))).elim
    · cases Option.some.inj (give.symm.trans out)

private theorem outlet_test : ∀ i ∈ M409.ids,
    ((M409.row i).key = 0 ∨ (M409.row i).key ∈ ([2503,33829,34973,35979] : Terms)) →
    ((M409.row i).head = 33825 ∨
      ((M409.row i).head = 0 ∧ 33825 ∉ (M409.row i).w)) →
    i = 25193 ∨ i = 23697 := by decide +kernel

/-- 在 34973 这一路上，原位置只余 25193 与 23697。取等时后者必入甲。 -/
theorem source_out (_e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (engaged : ∀ i ∈ credits, Base rs (m.pick i)) :
    ∀ t ∈ rs, t ∈ m.list ∨ Base rs t → t.gives = some (.inl 33825) →
      vis t Hidden.point → hid t (H rs Hidden.point) →
      t = m.pick 25193 ∨ Path alpha rs t := by
  intro t _ u out seen _
  rcases u with old|paid
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp old
    have pay := m.paid i hi
    have key : (M409.row i).key = 0 ∨
        (M409.row i).key ∈ ([2503,33829,34973,35979] : Terms) := by
      apply Classical.or_iff_not_imp_left.mpr
      intro ne
      have p := seen _ (M409.reads_key pay ne)
      simpa [Hidden.point,put,or_assoc] using p
    have shape := pay.pays.1.2
    rw [out] at shape
    have ok : (M409.row i).head = 33825 ∨
        ((M409.row i).head = 0 ∧ 33825 ∉ (M409.row i).w) := by
      by_cases h : (M409.row i).head = 0
      · exact .inr ⟨h,shape.1⟩
      · exact .inl (shape.2.1 _ (M409.Point.insert.mpr ⟨h,rfl⟩))
    rcases outlet_test i hi key ok with rfl|rfl
    · exact .inl rfl
    · exact .inr (on_alpha (engaged 23697 (by decide)) out)
  · exact .inr (on_alpha paid out)

end MedicalHarness.Unified.LayerCosts.Alpha

/-! 甲的两种读者分支。若某个已付的隐后件在指定反模型中缺失，
    共同读者的显前件会把它限制到甲的路径中。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight.Expanded

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

/-- 36155 的首步必读 34973。丙除这一行外皆落在反模型中。
    在可见前件范围内，409 点若指定了撤项，则其位置属于 26 个旧账，
    或者整个补回模型都落在反模型中。 -/
private def CheckRise (xs v : Terms) :=
  34973 ∉ xs ∧ (∀ i ∈ gamma.inputs, i ≠ 34973 → subset (gamma.values i) v = true) ∧
    ∀ i ∈ M409.ids, (M409.row i).key ∈ xs → i ∈ credits ∨
      (M409.row i).head ≠ 0 ∧ subset (M409.row i).top v = true

private instance (xs v : Terms) : Decidable (CheckRise xs v) := by
  unfold CheckRise
  infer_instance

private theorem direct_check : CheckRise [2503,33829,33830] star := by decide +kernel
private theorem hidden_check : CheckRise (alpha.values 33827) (alpha.counters 33825) := by
  decide +kernel

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}

/-- 同时覆盖旧试验与甲、丙、36155 首步。丙的每条严格升弧在两行或更多行
    产生隐后件，故其后件不可能在所给反模型中缺失。 -/
private theorem to_alpha (m : M409.Assignment rs)
    (engaged : ∀ i ∈ credits, Base rs (m.pick i))
    {t : Clause Int B} (mem : t ∈ rs) (h : t ∈ m.list ∨ Base rs t)
    {z : B} (head : t.gives = some (.inr z))
    {xs v : Terms} (check : CheckRise xs v) (front : vis t (val xs))
    (off : ¬H rs (val v) z) : Path alpha rs t := by
  have base : Base rs t := by
    rcases h with h|paid
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have chosen := m.paid i hi
      have use := chosen.pays.1.2
      rw [head] at use
      obtain ⟨x,hx,read⟩ := use
      have key : (M409.row i).key ∈ xs := hx.2 ▸ front x read
      rcases check.2.2 i hi key with used|⟨live,inc⟩
      · exact engaged i used
      have insert : (M409.row i).probe.insert = some (M409.row i).head := by
        simp [M409.Point.probe,live]
      apply False.elim
      apply off
      apply chosen.pays.supply mem head insert
      intro a present
      exact sub_iff.mp inc a (List.mem_cons.mpr present.symm)
    · exact paid
  rcases base with path|⟨_,used⟩|left
  · exact path
  · exact (off (survives mem used head 34973 (fun i ne x hx =>
      sub_iff.mp (check.2.1 i hx.1 ne) x hx.2))).elim
  · exact (check.1 (front _ left.2.2.1)).elim

/-- 甲费用取等并占满旧位时，35979 的直接分支和隐项分支中，
    凡已计费的目标隐律，必有对应的甲路径。 -/
theorem source_rise (_e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (engaged : ∀ i ∈ credits, Base rs (m.pick i))
    (t : Clause Int B) (mem : t ∈ rs) (h : t ∈ m.list ∨ Base rs t)
    (z : B) (head : t.gives = some (.inr z))
    (need : Reader.Need alpha.block rs (val star) t z) : Path alpha rs t := by
  rcases need with ⟨v,_,off⟩|⟨v,_,off,_⟩
  · exact to_alpha m engaged mem h head direct_check v off
  · exact to_alpha m engaged mem h head hidden_check (fun x hx => (v x hx).2) off

end MedicalHarness.Unified.LayerCosts.Alpha

/-! 从同一份 409 位分配查明重合位置，再把 35979 的两类后件接回实际计费律。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight Tight.Expanded

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}

/-- 费用取等时，三路有用的读者只能是 25193 的占位。其余所需的
    33825 出口和隐项产生步骤均能定位到甲中各自的实际律。 -/
theorem routing (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs) :
    Routing rs m id (arcs rs) (groups rs) := by
  refine ⟨overlap e m,fun full => readers e m full.2,?_,?_⟩
  · intro full t mem use head front ready
    exact (source_out e m full.2 t mem use head front ready).imp_right fun path =>
      out_slot t mem path head
  · intro full t mem use z head need
    have path := source_rise e m full.2 t mem use z head need
    exact rise_slot t mem path z head

/-- 甲丙联合至少给出八条未在 409 个旧位置出现过的实际律。
    在同一候选表中同时计费，并保留与后续各块核对的触发证据。 -/
theorem eight_actual (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs) :
    ∃ extra : List (Clause Int B), extra.Nodup ∧ extra ⊆ rs ∧ (∀ t ∈ extra, t ∉ m.list) ∧
      8 ≤ extra.length ∧ ∀ t ∈ extra, Paid rs t :=
  eight e m (book e) (routing e m)

end MedicalHarness.Unified.LayerCosts.Alpha
