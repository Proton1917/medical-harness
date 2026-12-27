import MedicalHarness.Unified.LayerCosts.Scope
import MedicalHarness.Unified.LayerCosts.Tight

/-! 甲的额外输入若直接给显后件。先在任意精确扩充中取得三路共同的隐前件，
再用五组计价取等时的刚性，排除它的产生律已由甲的升弧支付的可能。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath.Tight.Expanded.Direct
open Global Global.Joint Irredundance Irredundance.Factor

section Closure
variable {A B : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
    {rs : List (Clause A B)} {r : Clause A B} {k D : Val A} {d y : A}

/-- 只限制在加 d 的这一份缺项点上实际启动且有用的读者。
    已能在 k 上取得的隐项，以及其他显后件，均不受限制。 -/
def Sole (rs : List (Clause A B)) (k : Val A) (d y : A) (r : Clause A B) :=
  ∀ t ∈ rs, vis t (put k d) → hid t (H rs (put k d)) → Sum.inl d ∈ t.needs →
    (t.gives = some (.inl y) ∨ ∃ z, t.gives = some (.inr z) ∧ ¬H rs k z) → t = r

/-- 若唯一读者只给显项，加上 d 不能增添任何可推得的隐项，包括有环的实现。 -/
theorem Sole.unchanged (only : Sole rs k d y r) (out : r.gives = some (.inl y)) :
    sub (H rs (put k d)) (H rs k) := by
  intro z h
  induction h with
  | step t z mem head v w ih =>
    apply Classical.byContradiction
    intro missing
    have no : Sum.inl d ∉ t.needs := by
      intro read
      have eq := only t mem v w read (.inr ⟨z,head,missing⟩)
      rw [eq,out] at head
      cases Option.some.inj head
    exact missing (.step t z mem head
      (fun a ha => (v a ha).resolve_right fun ad => no (ad ▸ ha)) ih)

/-- 给定真正的补回、撤项模型，唯一读者必在缺项点启动。
    它的所有隐前件在撤项后就能取得。 -/
theorem Sole.active (only : Sole rs k d y r) (out : r.gives = some (.inl y))
    (e : Exact rs old visible hidden) (base : old k)
    (gap : Section.Hole old visible (put k d) y) :
    r ∈ rs ∧ vis r (put k d) ∧ hid r (H rs k) := by
  obtain ⟨bad,leg,cap,off⟩ := gap
  obtain ⟨t,m,v,w,lost,kind⟩ := Section.first_read e bad leg cap base
    (fun hy => off (.inl hy))
  have read : Sum.inl d ∈ t.needs := by
    apply Classical.byContradiction
    intro no
    exact lost fun a ha => (v a ha).resolve_right fun ad => no (ad ▸ ha)
  have eq := only t m v w read (kind.imp_right fun ⟨z,h,_,n⟩ => ⟨z,h,n⟩)
  subst t
  exact ⟨m,v,fun b hb => only.unchanged out b (w b hb)⟩

/-- 三份缺项点共用一个直接读者时，若它们的可见交集仍可缺结论，
    就有一个隐前件在三条撤项路都可得，而在这个反模型中不可得。 -/
theorem common {k₁ k₂ k₃ : Val A}
    (e : Exact rs old visible hidden) (out : r.gives = some (.inl y))
    (cases₃ : ∀ k ∈ [k₁,k₂,k₃], old k ∧ Section.Hole old visible (put k d) y ∧
      Sole rs k d y r)
    (control : old D) (off : ¬D y)
    (share : ∀ a, put k₁ d a → put k₂ d a → put k₃ d a → D a) :
    ∃ q, Sum.inr q ∈ r.needs ∧ H rs k₁ q ∧ H rs k₂ q ∧ H rs k₃ q ∧ ¬H rs D q := by
  have ready (k) (m : k ∈ [k₁,k₂,k₃]) := by
    obtain ⟨a,b,c⟩ := cases₃ k m
    exact c.active out e a b
  obtain ⟨mem,v₁,h₁⟩ := ready k₁ (by simp)
  obtain ⟨_,v₂,h₂⟩ := ready k₂ (by simp)
  obtain ⟨_,v₃,h₃⟩ := ready k₃ (by simp)
  have outside : ¬hid r (H rs D) := by
    intro hiddenD
    have front : vis r D := fun a m => share a (v₁ _ m) (v₂ _ m) (v₃ _ m)
    obtain ⟨z,hz,on⟩ := e.model control r mem (body.mpr ⟨front,hiddenD⟩)
    rw [Option.some.inj (hz.symm.trans out)] at on
    exact off on
  obtain ⟨q,m,no⟩ : ∃ q, Sum.inr q ∈ r.needs ∧ ¬H rs D q := by
    simpa only [hid,Classical.not_forall,exists_prop] using outside
  exact ⟨q,m,h₁ _ m,h₂ _ m,h₃ _ m,no⟩
end Closure

section Panel
variable {R B : Type} {p : Fin 5 → Group Int Int R} {g : Arcs}
    {b : Block Int Int} {rs : List (Clause Int B)}
    {old visible : Val Int → Prop} {hidden : Val B → Prop}

/-- 只记隐律的计费位置。共用弧按已选的行对，专属步按实际位置，
    其终点须位于本组邻域内。这里只要求弧型匹配，不要求弧型决定律。 -/
def Slot (g : Arcs) (p : Fin 5 → Group Int Int R) (a : Edge Int Int) :=
  a ∈ g.map Pairs.arc ∨ ∃ j, ∃ r ∈ (p j).internal,
    a = .rise ((p j).start r) ((p j).finish r) ∧ sub ((p j).finish r) (p j).area

/-- B、C、E 都有而 F 没有的隐后件，既不是共用弧的终点，
    也不可能是 25 条取等分配中某条专属弧的终点。 -/
theorem no_slot {s t : Val Int} (ok : Plan g p)
    (budget : g.length + sum (fun j => (p j).cost) ≤ 25)
    (Brow : t 33830) (Crow : t 33831) (Erow : t 34973) (Frow : ¬t 35028) :
    ¬Slot g p (.rise s t) := by
  rintro (shared|⟨j,r,mem,eq,inside⟩)
  · obtain ⟨pair,used,eq⟩ := List.mem_map.mp shared
    have distinct : ∀ a ∈ options,
        ¬((33830 = a.1 ∨ 33830 = a.2) ∧ (34973 = a.1 ∨ 34973 = a.2)) := by
      decide +kernel
    rw [← (Edge.rise.inj eq).2] at Brow Erow
    exact distinct pair (ok.allowed used) ⟨Brow,Erow⟩
  have finish := (Edge.rise.inj eq).2
  rw [← finish,(ok.shape j).1] at inside
  have owner : ∀ c, 33830 ∈ area c → 33831 ∈ area c → 34973 ∈ area c → c = 1 := by
    decide +kernel
  have one := owner j (inside _ Brow) (inside _ Crow) (inside _ Erow)
  subst j
  have tight := ((optimal ok).2 budget).2.2
  rw [finish,(tight.rise r mem).2.2.1,(ok.shape 1).1] at Frow
  exact Frow (by decide)

/-- 甲所用的三路原条件。K 不含额外输入 35979。 -/
def K (x : Int) : Val Int := (· ∈ [2503,33829,x])

structure Trials (old visible : Val Int → Prop) (b : Block Int Int) (D : Val Int) : Prop where
  base : ∀ i ∈ [33830,33831,34973], old (K i)
  gap : ∀ i ∈ [33830,33831,34973], Section.Hole old visible (put (K i) 35979) 33825
  rows : ∀ i ∈ [33830,33831,34973], sub (K i) (b.row i)
  valid : old D
  absent : ¬D 33825
  common : contains D [2503,33829,35979]
  fourth : sub (b.row 35028) D

/-- 三行均须有的这个隐前件可在 B 的原条件上产生。费用至多 25 时，
    给出一条确定在 B 上可启动、而不能被甲所选升弧支付的实际律。 -/
theorem extra {D : Val Int} {r : Clause Int B}
    (e : Exact rs old visible hidden) (test : Trials old visible b D)
    (only : ∀ i ∈ [33830,33831,34973], Sole rs (K i) 35979 33825 r)
    (out : r.gives = some (.inl 33825)) (ok : Plan g p)
    (budget : g.length + sum (fun j => (p j).cost) ≤ 25) :
    ∃ t ∈ rs, ∃ q, t.gives = some (.inr q) ∧ vis t (K 33830) ∧ hid t (H rs (K 33830)) ∧
      ¬H rs D q ∧ ¬Slot g p (b.edge rs t (.inr q)) := by
  have trials (i) (m : i ∈ ([33830,33831,34973] : List Int)) :=
    And.intro (test.base i m) (And.intro (test.gap i m) (only i m))
  have atThree : ∀ k ∈ [K 33830,K 33831,K 34973],
      old k ∧ Section.Hole old visible (put k 35979) 33825 ∧ Sole rs k 35979 33825 r := by
    intro k m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> apply trials <;> decide
  have share (a) (aB : put (K 33830) 35979 a) (aC : put (K 33831) 35979 a)
      (_ : put (K 34973) 35979 a) : D a := by
    apply test.common
    simp only [put,K,List.mem_cons,List.not_mem_nil,or_false] at aB aC ⊢
    rcases aB with (rfl|rfl|rfl)|rfl <;> simp_all
  obtain ⟨q,_,hb,hc,he,off⟩ := common e out atThree test.valid test.absent share
  have bv : b.support rs (.inr q) 33830 := h_mono rs (test.rows 33830 (by decide)) _ hb
  have cv : b.support rs (.inr q) 33831 := h_mono rs (test.rows 33831 (by decide)) _ hc
  have ev : b.support rs (.inr q) 34973 := h_mono rs (test.rows 34973 (by decide)) _ he
  have fv : ¬b.support rs (.inr q) 35028 := fun h => off (h_mono rs test.fourth _ h)
  cases hb with
  | step t q mem head v w =>
    exact ⟨t,mem,q,head,v,w,off,no_slot ok budget bv cv ev fv⟩

/-- 即使只要求 B 原条件上、后件缺于 D 的隐律都已由甲支付，直接分支仍须超过 25 条。 -/
theorem price {D : Val Int} {r : Clause Int B}
    (e : Exact rs old visible hidden) (test : Trials old visible b D)
    (only : ∀ i ∈ [33830,33831,34973], Sole rs (K i) 35979 33825 r)
    (out : r.gives = some (.inl 33825)) (ok : Plan g p)
    (assigned : ∀ t ∈ rs, ∀ q, t.gives = some (.inr q) → vis t (K 33830) →
      hid t (H rs (K 33830)) → ¬H rs D q → ∃ a, b.Uses rs t a ∧ Slot g p a) :
    26 ≤ g.length + sum (fun j => (p j).cost) := by
  apply Classical.byContradiction
  intro small
  obtain ⟨t,m,q,head,v,w,off,unpaid⟩ := extra e test only out ok (by omega)
  obtain ⟨a,⟨_,_,z,_,_,_,out',_,edge,_⟩,slot⟩ := assigned t m q head v w off
  rw [Option.some.inj (out'.symm.trans head)] at edge
  exact unpaid (edge.symm ▸ slot)

end Panel
end MedicalHarness.Unified.LayerCosts.SupportPath.Tight.Expanded.Direct

/-! 将甲的直接分支接到联合计数对实际律的收费范围。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath.Tight.Expanded.Direct
open Global Global.Joint Irredundance Irredundance.Factor Scope

variable {R B : Type} {p : Fin 5 → Group Int Int R} {g : Arcs}
    {b : Block Int Int} {rs : List (Clause Int B)} {r : Clause Int B}
    {old visible : Val Int → Prop} {hidden : Val B → Prop} {D : Val Int}

/-- 加上 35979 的缺项点。按补回 33825 后的模型确定可触发范围。 -/
def readRange (i : Int) : Scope.Range Int where
  model := put (put (K i) 35979) 33825
  allowed := put (K i) 35979
  gives := fun z => z = none ∨ z = some 33825
  reads := [(· = 35979)]

/-- 在 25192 的前件去 35979 后，首次产生缺于 D 的某个隐项。 -/
def riseRange (D : Val Int) : Scope.Range Int where
  model := K 33830
  allowed := K 33830
  gives := (· = none)
  absent := [D]

/-- 若这三条缺项路上只能由 r 支付直接读取，则有用的读者唯一。 -/
theorem sole_of_range (test : Trials old visible b D) {i : Int}
    (row : i ∈ [33830,33831,34973])
    (reserved : ∀ t, Pays old rs (readRange i) t → t = r) :
    Sole rs (K i) 35979 33825 r := by
  intro t mem v w read head
  apply reserved
  refine ⟨mem,(test.gap i row).2.2.1,?_,v,?_,?_,?_⟩
  · exact body.mpr ⟨fun x hx => .inl (v x hx),
      fun q hq => h_mono rs (fun _ h => .inl h) q (w q hq)⟩
  · rcases head with h|⟨z,h,_⟩
    · exact ⟨_,h,Or.inr rfl,by simp [readRange]⟩
    exact ⟨_,h,Or.inl rfl,by simp [readRange]⟩
  · intro q h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨35979,rfl,read⟩
  · simp [readRange]

/-- 有 25 条的分配时，或另有一律读 35979，或 B 路至少有一条所需隐律在甲之外。
    两种结果都给出实际律及其可与旧位置逐项比较的收费范围。 -/
theorem split (e : Exact rs old visible hidden) (test : Trials old visible b D)
    (out : r.gives = some (.inl 33825)) (ok : Plan g p)
    (budget : g.length + sum (fun j => (p j).cost) ≤ 25) :
    (∃ i ∈ [33830,33831,34973], ∃ t, Pays old rs (readRange i) t ∧ t ≠ r) ∨
    ∃ t, Pays old rs (riseRange D) t ∧ ¬∃ a, b.Uses rs t a ∧ Slot g p a := by
  apply Classical.or_iff_not_imp_left.mpr
  intro none
  have only (i : Int) (m : i ∈ [33830,33831,34973]) : Sole rs (K i) 35979 33825 r :=
    sole_of_range test m (fun t h => Classical.byContradiction fun ne => none ⟨i,m,t,h,ne⟩)
  obtain ⟨t,mem,q,head,v,w,off,unpaid⟩ := extra e test only out ok budget
  refine ⟨t,⟨mem,test.base 33830 (by decide),body.mpr ⟨v,w⟩,v,
            ⟨_,head,rfl,?_⟩,by simp [riseRange],by simp [riseRange]⟩,?_⟩
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact off
  · rintro ⟨a,⟨_,_,z,_,_,_,h,_,edge,_⟩,slot⟩
    rw [Option.some.inj (h.symm.trans head)] at edge
    exact unpaid (edge.symm ▸ slot)

end MedicalHarness.Unified.LayerCosts.SupportPath.Tight.Expanded.Direct

/-! 甲的 35979 读者若给隐项，E 路所需的显出口必须另找。
    在费用取等时，−33833 列会排除这个出口所需的一条实际产生律。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath.Tight.Expanded.Hidden
open Global Global.Joint Irredundance Irredundance.Factor

variable {R B : Type} {p : Fin 5 → Group Int Int R} {g : Arcs}
    {b : Block Int Int} {rs : List (Clause Int B)} {r t : Clause Int B} {q : B}
    {law : R → Clause Int B} {old visible : Val Int → Prop} {hidden : Val B → Prop}

/-- 第 25191 条的完整前件。甲的九行本身未加入额外条件 35979。 -/
def point : Val Int := put (· ∈ [2503,33829,34973]) 35979

structure Trials (old visible : Val Int → Prop) (b : Block Int Int) : Prop where
  gap : Section.Hole old visible point 33825
  inside : sub point (b.reject (-33833))
  valid : b.Valid old visible
  col : b.col 33825
  rows : b.near 33825 = (· ∈ area 0)

/-- 列的证明可以只用本组专属律的一部分，且每条所用隐律的后件都缺于该列反模型。 -/
def Negative (b : Block Int Int) (rs : List (Clause Int B)) (law : R → Clause Int B)
    (p : Fin 5 → Group Int Int R) :=
  ∃ l ⊆ (p 0).internal, (p 0).serves l (-33833) ∧
    ∀ a ∈ l, ∀ z, (law a).gives = some (.inr z) → ¬H rs (b.reject (-33833)) z

/-- 分离各计费范围后，E 路可用的显出口只能是额外读者或甲中本列的已付律。
    实际启动集与每个已付位置相符。 -/
structure Charges (b : Block Int Int) (rs : List (Clause Int B)) (law : R → Clause Int B)
    (p : Fin 5 → Group Int Int R) (r : Clause Int B) : Prop where
  outlet : ∀ t ∈ rs, t.gives = some (.inl 33825) → vis t point → hid t (H rs point) →
    t = r ∨ ∃ a ∈ (p 0).exits 33825, law a = t
  active : ∀ a ∈ (p 0).exits 33825, (p 0).start a = b.start rs (law a)
  minus : Negative b rs law p

/-- 共用弧只传递弧型。专属位置还须是产生该隐项的同一条实际律。 -/
def Slot (b : Block Int Int) (rs : List (Clause Int B)) (law : R → Clause Int B)
    (g : Arcs) (p : Fin 5 → Group Int Int R) (t : Clause Int B) (q : B) :=
  b.edge rs t (.inr q) ∈ g.map Pairs.arc ∨
    ∃ j, ∃ a ∈ (p j).internal, law a = t ∧
      b.edge rs t (.inr q) = .rise ((p j).start a) ((p j).finish a) ∧
      sub ((p j).finish a) (p j).area

/-- 行 A 排除共用弧和其余四组。第一组的每个专属位置都必须能用于 −33833，
    因而后件已在该列反模型中的实际律不能占用这些位置。 -/
theorem no_slot (ok : Plan g p) (budget : g.length + sum (fun j => (p j).cost) ≤ 25)
    (minus : Negative b rs law p) (head : t.gives = some (.inr q))
    (first : b.support rs (.inr q) 33827) (present : H rs (b.reject (-33833)) q) :
    ¬Slot b rs law g p t q := by
  rintro (shared|⟨j,a,mem,actual,arc,inside⟩)
  · obtain ⟨pair,used,eq⟩ := List.mem_map.mp shared
    have outside : ∀ x ∈ options, ¬(33827 = x.1 ∨ 33827 = x.2) := by decide +kernel
    rw [← (Edge.rise.inj eq).2] at first
    exact outside pair (ok.allowed used) first
  have finish := (Edge.rise.inj arc).2
  rw [← finish,(ok.shape j).1] at inside
  have owner : ∀ c, 33827 ∈ area c → c = 0 := by decide +kernel
  have zero := owner j (inside _ first)
  subst j
  have tight := ((optimal ok).2 budget).2.1
  have col : (-33833 : Int) ∈ (p 0).cols := by rw [(ok.shape 0).2.1]; decide
  have off := tight.transfer col (test := fun a =>
    ∀ z, (law a).gives = some (.inr z) → ¬H rs (b.reject (-33833)) z) minus
  exact off a mem q (actual.symm ▸ head) present

/-- 若 E 路的出口也在甲的 ABCD 四行启动，其可见前件由 A、B 两行相交得到。
    由 33825 反模型取得一个缺失的隐前件，且它的行支持恰为 ABCD。 -/
theorem prerequisite (e : Exact rs old visible hidden) (test : Trials old visible b)
    (mem : t ∈ rs) (out : t.gives = some (.inl 33825)) (fire : vis t point)
    (start : b.start rs t = (· ∈ area 0)) :
    ∃ z, Sum.inr z ∈ t.needs ∧ ¬H rs (b.reject 33825) z ∧
      b.support rs (.inr z) = (· ∈ area 0) := by
  have on (i) (hi : i ∈ area 0) : vis t (b.row i) ∧ hid t (H rs (b.row i)) :=
    body.mp (show b.start rs t i by rw [start]; exact hi)
  have front : vis t (b.reject 33825) := by
    intro x hx
    have left := (on 33827 (by decide)).1 x hx
    have right := (on 33830 (by decide)).1 x hx
    have ne : x ≠ 33825 := fun eq => test.gap.2.2.2 (eq ▸ fire x hx)
    exact test.valid.shared 33825 test.col 33827 33830 (by decide) x ⟨⟨left,ne⟩,right⟩
  obtain ⟨real,off⟩ := test.valid.counter 33825 test.col
  have missing : ¬hid t (H rs (b.reject 33825)) := by
    intro h
    obtain ⟨x,hx,yes⟩ := e.model real t mem (body.mpr ⟨front,h⟩)
    rw [Option.some.inj (hx.symm.trans out)] at yes
    exact off yes
  obtain ⟨z,hz,lost⟩ : ∃ z, Sum.inr z ∈ t.needs ∧ ¬H rs (b.reject 33825) z := by
    simpa only [hid,Classical.not_forall,exists_prop] using missing
  refine ⟨z,hz,lost,?_⟩
  funext i
  apply propext
  refine ⟨?_,fun hi => (on i hi).2 z hz⟩
  intro hi
  apply Classical.byContradiction
  intro no
  have outside : ¬b.near 33825 i := by rw [test.rows]; exact no
  exact lost (h_mono rs (test.valid.outside 33825 test.col i outside) z hi)

/-- E 路的显出口不能是只给隐项的读者。取等时它在 ABCD 四行均启动，
    而其隐前件又全部出现于 −33833 的反模型。取 A 行的一次实际产生步骤。 -/
theorem extra (e : Exact rs old visible hidden) (test : Trials old visible b)
    (paid : Charges b rs law p r) (out : r.gives = some (.inr q)) (ok : Plan g p)
    (budget : g.length + sum (fun j => (p j).cost) ≤ 25) :
    ∃ t ∈ rs, ∃ z, t.gives = some (.inr z) ∧ vis t (b.row 33827) ∧
      hid t (H rs (b.row 33827)) ∧ ¬H rs (b.reject 33825) z ∧
      b.support rs (.inr z) = (· ∈ area 0) ∧ ¬Slot b rs law g p t z := by
  obtain ⟨bad,leg,cap,_⟩ := test.gap
  obtain ⟨u,mem,head,v,w⟩ := e.fire bad leg cap
  rcases paid.outlet u mem head v w with eq|⟨a,m,actual⟩
  · rw [eq,out] at head
    cases Option.some.inj head
  have tight := ((optimal ok).2 budget).2.1
  have col : (33825 : Int) ∈ (p 0).cols := by rw [(ok.shape 0).2.1]; decide
  obtain ⟨x,one,full⟩ := tight.outlet 33825 col
  rw [one] at m
  obtain rfl := List.mem_singleton.mp m
  have start : b.start rs u = (· ∈ area 0) := by
    rw [← actual,← paid.active _ (by rw [one]; simp),full,(ok.shape 0).1]
  obtain ⟨z,hz,lost,support⟩ := prerequisite e test mem head v start
  have present := h_mono rs test.inside z (w z hz)
  have first : b.support rs (.inr z) 33827 := by rw [support]; decide
  cases (show H rs (b.row 33827) z from first) with
  | step t z mt ht fv fw =>
    exact ⟨t,mt,z,ht,fv,fw,lost,support,no_slot ok budget paid.minus ht first present⟩

/-- 若所有这类实际产生律已经由甲支付，35979 的唯一读者不能给隐项。 -/
theorem impossible (e : Exact rs old visible hidden) (test : Trials old visible b)
    (paid : Charges b rs law p r) (ok : Plan g p)
    (budget : g.length + sum (fun j => (p j).cost) ≤ 25)
    (accounted : ∀ t ∈ rs, ∀ z, t.gives = some (.inr z) → vis t (b.row 33827) →
      hid t (H rs (b.row 33827)) → ¬H rs (b.reject 33825) z →
      b.support rs (.inr z) = (· ∈ area 0) → Slot b rs law g p t z) :
    ¬∃ q, r.gives = some (.inr q) := by
  rintro ⟨q,out⟩
  obtain ⟨t,mem,z,head,v,w,lost,support,free⟩ := extra e test paid out ok budget
  exact free (accounted t mem z head v w lost support)

end MedicalHarness.Unified.LayerCosts.SupportPath.Tight.Expanded.Hidden

/-! 从 25193 的实际占位推出额外输入的两类后件，合并直接和隐项两种情况。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath.Tight.Expanded.Reader
open Global Global.Joint Irredundance Irredundance.Factor

variable {R B : Type} {p : Fin 5 → Group Int Int R} {g : Arcs}
    {b : Block Int Int} {rs : List (Clause Int B)} {r : Clause Int B}
    {law : R → Clause Int B} {old visible : Val Int → Prop} {hidden : Val B → Prop}
    {D : Val Int}

def probe : Probe Int where
  point := put (Direct.K 33831) 35979
  insert := some 33825
  remove := (· = 35979)

/-- 25193 撤去 35979 恰回到 C 的原条件。 -/
theorem good (test : Direct.Trials old visible b D) : probe.good old visible := by
  obtain ⟨bad,v,repair,_⟩ := test.gap 33831 (by decide)
  refine ⟨v,bad,⟨_,.inl ⟨33825,rfl,rfl⟩⟩,?_⟩
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · have eq : x = 33825 := (Option.some.inj hx).symm
    subst x
    exact repair
  · change x = 35979 at hx
    subst x
    have back : erase probe.point 35979 = Direct.K 33831 := by
      funext a
      apply propext
      refine ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,?_⟩⟩
      rintro rfl
      exact (by simp [Direct.K] : ¬ Direct.K 33831 35979) h
    rw [back]
    exact test.base 33831 (by decide)

/-- 从实际 25193 试验位置出发。拒绝律不可能在补回模型上触发。 -/
theorem alternatives (e : Exact rs old visible hidden) (test : Direct.Trials old visible b D)
    (mem : r ∈ rs) (paid : probe.pays rs r) :
    Sum.inl 35979 ∈ r.needs ∧
    (r.gives = some (.inl 33825) ∨ ∃ q, r.gives = some (.inr q)) := by
  obtain ⟨z,head,hz,_⟩ := (Scope.of_probe (good test) (a:=33825) rfl mem paid e).output
  have shape := paid.1.2
  rw [head] at shape
  cases z with
  | inl a =>
    have eq : 33825 = a := shape.2.1 33825 rfl
    exact ⟨shape.2.2 35979 rfl, .inl (eq.symm ▸ head)⟩
  | inr q =>
    obtain ⟨x,hx,read⟩ := shape
    change x = 35979 at hx
    exact ⟨hx ▸ read,.inr ⟨q,head⟩⟩

/-- 联合计数只需排除这两种尚可占用升弧的实际位置。 -/
def Need (b : Block Int Int) (rs : List (Clause Int B)) (D : Val Int)
    (t : Clause Int B) (z : B) :=
  (vis t (Direct.K 33830) ∧ hid t (H rs (Direct.K 33830)) ∧ ¬H rs D z) ∨
  (vis t (b.row 33827) ∧ hid t (H rs (b.row 33827)) ∧ ¬H rs (b.reject 33825) z ∧
    b.support rs (.inr z) = (· ∈ area 0))

/-- 若三处有用的读者都只能是 25193 的占位，而 E 路的出口受已选位置约束，
    则 25 条下必有一条实际隐律不能由甲所选的任何升弧支付。 -/
theorem extra (e : Exact rs old visible hidden) (base : Direct.Trials old visible b D)
    (side : Hidden.Trials old visible b) (mem : r ∈ rs) (paid : probe.pays rs r)
    (only : ∀ i ∈ [33830,33831,34973], Direct.Sole rs (Direct.K i) 35979 33825 r)
    (charge : Hidden.Charges b rs law p r) (ok : Plan g p)
    (budget : g.length + sum (fun j => (p j).cost) ≤ 25) :
    ∃ t ∈ rs, ∃ z, t.gives = some (.inr z) ∧ Need b rs D t z ∧ ¬Hidden.Slot b rs law g p t z := by
  rcases (alternatives e base mem paid).2 with out | ⟨q,out⟩
  · obtain ⟨t,ht,z,give,v,w,off,miss⟩ := Direct.extra e base only out ok budget
    refine ⟨t,ht,z,give,.inl ⟨v,w,off⟩,?_⟩
    rintro (common | ⟨j,a,m,_,eq,inc⟩)
    · exact miss (.inl common)
    exact miss (.inr ⟨j,a,m,eq,inc⟩)
  obtain ⟨t,ht,z,give,v,w,off,cover,miss⟩ := Hidden.extra e side charge out ok budget
  exact ⟨t,ht,z,give,.inr ⟨v,w,off,cover⟩,miss⟩

/-- 在原先已选的不同律中，核查读者与两类可能产生步的重合范围。
    由此给原表的同一实现再分配一个位置。 -/
theorem gain (e : Exact rs old visible hidden) (base : Direct.Trials old visible b D)
    (side : Hidden.Trials old visible b) (mem : r ∈ rs) (paid : probe.pays rs r)
    (ok : Plan g p) (budget : g.length + sum (fun j => (p j).cost) ≤ 25)
    (active : ∀ a ∈ (p 0).exits 33825, (p 0).start a = b.start rs (law a))
    (minus : Hidden.Negative b rs law p)
    (kept : List (Clause Int B)) (nd : kept.Nodup) (prior : ∀ t ∈ kept, t ∈ rs)
    (readers : ∀ i ∈ [33830,33831,34973], ∀ t ∈ kept,
      Scope.Pays old rs (Direct.readRange i) t → t = r)
    (outlet : ∀ t ∈ kept, t.gives = some (.inl 33825) → vis t Hidden.point →
      hid t (H rs Hidden.point) → t = r ∨ ∃ a ∈ (p 0).exits 33825, law a = t)
    (assigned : ∀ t ∈ kept, ∀ z, t.gives = some (.inr z) → Need b rs D t z →
      Hidden.Slot b rs law g p t z) :
    kept.length + 1 ≤ rs.length := by
  have inc (t : Clause Int B) (h : t ∈ rs) (new : t ∉ kept) :
      kept.length + 1 ≤ rs.length := by
    have c := count (List.nodup_cons.mpr ⟨new,nd⟩) (ys:=rs) Eq
      (fun x hx => ⟨x,(List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ h) (prior x),rfl⟩)
      (fun _ _ _ _ _ a b => a.trans b.symm)
    exact c
  apply Classical.byContradiction
  intro small
  have present (t) (ht : t ∈ rs) : t ∈ kept :=
    Classical.byContradiction fun n => small (inc t ht n)
  have charge : Hidden.Charges b rs law p r :=
    ⟨fun t ht => outlet t (present t ht),active,minus⟩
  have only (i) (hi : i ∈ [33830,33831,34973]) : Direct.Sole rs (Direct.K i) 35979 33825 r :=
    Direct.sole_of_range base hi fun t found =>
      readers i hi t (present t found.mem) found
  obtain ⟨t,ht,z,head,need,miss⟩ := extra e base side mem paid only charge ok budget
  exact small (inc t ht fun hk => miss (assigned t hk z head need))

end MedicalHarness.Unified.LayerCosts.SupportPath.Tight.Expanded.Reader
