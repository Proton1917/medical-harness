import MedicalHarness.Global.Solver.Provenance

/-! 同一开关域上的支持族证书。每个整数键控制一组规则，观察按零前件律给出。
    支持只表示键的集合。共享节点的存储序号不参与证明。 -/
namespace MedicalHarness.Global.Interpretation.FamilyCertificate
open MedicalHarness.Global.Joint
open MedicalHarness.Global.Solver

abbrev Keys := Int → Prop
abbrev Family := Keys → Prop
abbrev Table := Int → Family

variable {d : Provenance.Menu} {D C P Q : Family} {F G : Table} {s t : Keys}

/-- 所有节点共用一个域。撤项必须仍在域内，输入互斥与规则推出的冲突分开。 -/
structure Domain (d : Provenance.Menu) (D : Family) : Prop where
  allowed : ∀ s, D s → Provenance.Allowed d s
  down : ∀ s t, D s → Within t s → D t

theorem menu_domain (d : Provenance.Menu) : Domain d (Provenance.Allowed d) := by
  refine ⟨fun _ h => h,?_⟩
  exact fun _ _ h sub => ⟨fun k p => h.1 k (sub k p),
    fun i j x y => h.2 i j (sub i x) (sub j y)⟩

/-! 支持族运算。空族无法命中，含空集的单元族总能命中。相同键合取只用一次。 -/
def zero : Family := fun _ => False
def unit : Family := fun s => s = (fun _ => False)
def key (k : Int) : Family := fun s => s = (· = k)
def either (P Q : Family) : Family := fun s => P s ∨ Q s
def both (P Q : Family) : Family :=
  fun s => ∃ p q, P p ∧ Q q ∧ s = fun k => p k ∨ q k
def fork (k : Int) (lo hi : Family) : Family := either lo (both (key k) hi)

theorem zero_iff (s : Keys) : ¬Covered zero s :=
  fun ⟨_,h,_⟩ => h

theorem unit_iff (s : Keys) : Covered unit s :=
  ⟨_,rfl,fun _ h => h.elim⟩

theorem key_iff (k : Int) (s : Keys) : Covered (key k) s ↔ s k := by
  constructor
  · rintro ⟨_,rfl,h⟩
    exact h k rfl
  · exact fun h => ⟨_,rfl,by rintro _ rfl; exact h⟩

theorem either_iff (P Q : Family) (s : Keys) :
    Covered (either P Q) s ↔ Covered P s ∨ Covered Q s := by
  constructor
  · rintro ⟨u,h,k⟩
    exact h.imp (fun p => ⟨u,p,k⟩) (fun q => ⟨u,q,k⟩)
  · rintro (⟨u,h,k⟩|⟨u,h,k⟩)
    · exact ⟨u,.inl h,k⟩
    · exact ⟨u,.inr h,k⟩

theorem both_iff (P Q : Family) (s : Keys) :
    Covered (both P Q) s ↔ Covered P s ∧ Covered Q s := by
  constructor
  · rintro ⟨_,⟨p,q,h,k,rfl⟩,sub⟩
    exact ⟨⟨p,h,fun a t => sub a (.inl t)⟩,⟨q,k,fun a t => sub a (.inr t)⟩⟩
  · rintro ⟨⟨p,h,u⟩,⟨q,k,v⟩⟩
    exact ⟨_,⟨p,q,h,k,rfl⟩,fun a t => t.elim (u a) (v a)⟩

theorem fork_iff (k : Int) (lo hi : Family) (s : Keys) :
    Covered (fork k lo hi) s ↔ Covered lo s ∨ s k ∧ Covered hi s := by
  rw [fork,either_iff,both_iff,key_iff]

theorem covered_mono (sub : Within s t) (h : Covered P s) : Covered P t := by
  obtain ⟨u,k,i⟩ := h
  exact ⟨u,k,fun a ha => sub a (i a ha)⟩

/-- 只比较合法选择。若每个被消去的合法支持都有更小或相同的保留支持，
    则覆盖不减。取该支持本身作选择可得必要性。 -/
theorem inclusion_iff (legal : Domain d D) (P Q : Family) :
    (∀ s, D s → Covered P s → Covered Q s) ↔
    ∀ u, P u → D u → Covered Q u := by
  constructor
  · exact fun h u p k => h u k ⟨u,p,fun _ => id⟩
  · rintro h s k ⟨u,p,sub⟩
    exact covered_mono sub (h u p (legal.down s u k sub))

theorem absorb_iff (legal : Domain d D) (kept : ∀ u, Q u → P u)
    (smaller : ∀ u, P u → D u → Covered Q u) (ok : D s) :
    Covered P s ↔ Covered Q s := by
  refine ⟨(inclusion_iff legal P Q).mpr smaller s ok,?_⟩
  exact fun ⟨u,q,h⟩ => ⟨u,kept u q,h⟩

/-- 显式不兼容的键组不能同时包含在任何合法选择中。 -/
def filter (keep P : Family) : Family := fun u => P u ∧ keep u

theorem filter_iff (legal : Domain d D) (keep P : Family)
    (preserve : ∀ u, D u → keep u) (ok : D s) :
    Covered (filter keep P) s ↔ Covered P s := by
  constructor
  · exact fun ⟨u,h,k⟩ => ⟨u,h.1,k⟩
  · exact fun ⟨u,h,k⟩ => ⟨u,⟨h,preserve u (legal.down s u ok k)⟩,k⟩

/-- 已有反证可以截断后继，但只在未命中该反证的选择上保持逐原子语义。 -/
theorem cut_iff (prior P : Family) (s : Keys) :
    (Covered prior s ∨ Covered (filter (fun u => ¬Covered prior u) P) s) ↔
    (Covered prior s ∨ Covered P s) := by
  constructor
  · exact Or.imp_right fun ⟨u,h,k⟩ => ⟨u,h.1,k⟩
  · rintro (h|⟨u,h,k⟩)
    · exact .inl h
    · by_cases bad : Covered prior u
      · exact .inl (covered_mono k bad)
      · exact .inr ⟨u,⟨h,bad⟩,k⟩

def value (F : Table) (s : Keys) (a : Int) := Covered (F a) s

def body (F : Table) : List Int → Family
  | [] => unit
  | x :: xs => both (F x) (body F xs)

def trigger (F : Table) (k : Int) (r : Law Int) := both (key k) (body F r.needs)

theorem body_iff (F : Table) (s : Keys) (xs : List Int) :
    Covered (body F xs) s ↔ contains (value F s) xs := by
  induction xs with
  | nil => exact ⟨fun _ => by simp [contains],fun _ => unit_iff s⟩
  | cons x xs ih =>
    rw [body,both_iff,ih]
    simp [contains,value]

theorem trigger_iff (F : Table) (s : Keys) (k : Int) (r : Law Int) :
    Covered (trigger F k r) s ↔ s k ∧ contains (value F s) r.needs := by
  rw [trigger,both_iff,key_iff,body_iff]

/-- 所属开关的约束在零前件时仍保留。 -/
theorem empty_body (F : Table) (s : Keys) (k : Int) (h : Option Int) :
    Covered (trigger F k ⟨[],h⟩) s ↔ s k := by
  rw [trigger_iff]
  simp [contains]

def advance (d : Provenance.Menu) (F : Table) : Table :=
  fun a => either (F a) (fun u =>
    ∃ k, ∃ r ∈ d.laws k, r.gives = some a ∧ trigger F k r u)

def collisions (d : Provenance.Menu) (F : Table) : Family := fun u =>
  (∃ a, both (F a) (F (-a)) u) ∨
  ∃ k, ∃ r ∈ d.laws k, r.gives = none ∧ trigger F k r u

theorem advance_iff (d : Provenance.Menu) (F : Table) (s : Keys) (a : Int) :
    value (advance d F) s a ↔ value F s a ∨
    ∃ k, s k ∧ ∃ r ∈ d.laws k, r.gives = some a ∧ contains (value F s) r.needs := by
  unfold value advance
  rw [either_iff]
  refine or_congr_right ?_
  constructor
  · rintro ⟨u,⟨k,r,hr,e,h⟩,sub⟩
    obtain ⟨p,q⟩ := (trigger_iff _ _ _ _).mp ⟨u,h,sub⟩
    exact ⟨k,p,r,hr,e,q⟩
  · rintro ⟨k,p,r,hr,e,q⟩
    obtain ⟨u,h,sub⟩ := (trigger_iff _ _ _ _).mpr ⟨p,q⟩
    exact ⟨u,⟨k,r,hr,e,h⟩,sub⟩

theorem collisions_iff (d : Provenance.Menu) (F : Table) (s : Keys) :
    Covered (collisions d F) s ↔
    (∃ a, value F s a ∧ value F s (-a)) ∨
    ∃ k, s k ∧ ∃ r ∈ d.laws k, r.gives = none ∧ contains (value F s) r.needs := by
  constructor
  · rintro ⟨u,(⟨a,h⟩|⟨k,r,hr,e,h⟩),sub⟩
    · exact .inl ⟨a,(both_iff _ _ _).mp ⟨u,h,sub⟩⟩
    · obtain ⟨p,q⟩ := (trigger_iff _ _ _ _).mp ⟨u,h,sub⟩
      exact .inr ⟨k,p,r,hr,e,q⟩
  · rintro (⟨a,p,q⟩|⟨k,p,r,hr,e,q⟩)
    · obtain ⟨u,h,sub⟩ := (both_iff (F a) (F (-a)) s).mpr ⟨p,q⟩
      exact ⟨u,.inl ⟨a,h⟩,sub⟩
    · obtain ⟨u,h,sub⟩ := (trigger_iff _ _ _ _).mpr ⟨p,q⟩
      exact ⟨u,.inr ⟨k,r,hr,e,h⟩,sub⟩

def active (d : Provenance.Menu) (s : Keys) (r : Law Int) :=
  ∃ k, s k ∧ r ∈ d.laws k

/-- 观察也必须由相应开关的零前件律引入，没有一开始就已成立的额外事实。 -/
def provable (d : Provenance.Menu) (s : Keys) :=
  Derived (active d s) (fun _ => False)

def Based (d : Provenance.Menu) (D : Family) (F : Table) :=
  ∀ s, D s → Within (value F s) (provable d s)

def Closed (d : Provenance.Menu) (F : Table) (s : Keys) :=
  Within (value (advance d F) s) (value F s)

theorem step_based (h : Based d D F)
    (checked : ∀ s, D s → Within (value G s) (value (advance d F) s)) :
    Based d D G := by
  intro s hs a p
  rcases (advance_iff _ _ _ _).mp (checked s hs a p) with known|⟨k,on,r,hr,e,body⟩
  · exact h s hs a known
  · exact .step r a ⟨k,on,hr⟩ e (fun x hx => h s hs x (body x hx))

/-- 记录到第 n 轮即可。中间表可按同域等价压缩，也可只收录部分已有支持。
    最终是否漏项由独立的闭合条件检查。 -/
theorem rounds_based (d : Provenance.Menu) (D : Family) (T : Nat → Table) (n : Nat)
    (start : ∀ s, D s → ∀ a, ¬value (T 0) s a)
    (next : ∀ i, i < n → ∀ s, D s →
      Within (value (T (i+1)) s) (value (advance d (T i)) s)) :
    Based d D (T n) := by
  induction n with
  | zero => exact fun s hs a h => (start s hs a h).elim
  | succ i ih =>
    exact step_based (ih (fun j hj => next j (Nat.lt_succ_of_lt hj))) (next i (Nat.lt_succ_self i))

theorem closed_complete (h : Closed d F s) : Within (provable d s) (value F s) := by
  intro a p
  induction p with
  | input _ impossible => contradiction
  | step r a enabled e _ ih =>
    obtain ⟨k,on,hr⟩ := enabled
    exact h a ((advance_iff _ _ _ _).mpr (.inr ⟨k,on,r,hr,e,ih⟩))

theorem exact_atoms (based : Based d D F) (ok : D s) (closed : Closed d F s) :
    value F s = provable d s :=
  funext fun a => propext ⟨based s ok a,closed_complete closed a⟩

/-- 有环而无起点的部分不能自证。每条能进入该部分的律都还须其中一项时适用。 -/
theorem unseeded (part : Keys)
    (loop : ∀ r, active d s r → ∀ a, r.gives = some a → part a →
      ∃ b ∈ r.needs, part b) :
    ∀ a, provable d s a → ¬part a := by
  intro a p
  induction p with
  | input _ h => contradiction
  | step r a k e _ ih =>
    intro h
    obtain ⟨b,hb,t⟩ := loop r k a e h
    exact ih b hb t

theorem forced_in_model {m : Keys} (h : Provenance.Valid d s m) :
    Within (provable d s) m := by
  have valid : fits (active d s) (fun _ => False) m := by
    refine ⟨fun _ x => x.elim,?_⟩
    rintro r ⟨k,on,hr⟩
    exact h.2 k on r hr
  exact fun _ p => least valid p

theorem clash_sound (based : Based d D F) (ok : D s)
    (hit : Covered (collisions d F) s) : Provenance.Bad d s := by
  rintro ⟨m,h⟩
  have sub (x : Int) (p : value F s x) := forced_in_model h x (based s ok x p)
  rcases (collisions_iff _ _ _).mp hit with ⟨a,p,n⟩|⟨k,on,r,hr,e,ready⟩
  · exact h.1 a (sub a p) (sub _ n)
  · obtain ⟨_,eq,_⟩ := h.2 _ on _ hr (fun x hx => sub x (ready x hx))
    simp [e] at eq

theorem no_clash (closed : Closed d F s) (clear : ¬Covered (collisions d F) s) :
    Provenance.Valid d s (value F s) := by
  rw [collisions_iff] at clear
  refine ⟨fun a p n => clear (.inl ⟨a,p,n⟩),?_⟩
  intro k on r hr ready
  cases e : r.gives with
  | none => exact (clear (.inr ⟨k,on,r,hr,e,ready⟩)).elim
  | some a =>
    exact ⟨a,rfl,closed a ((advance_iff _ _ _ _).mpr (.inr ⟨k,on,r,hr,e,ready⟩))⟩

/-- 互不严格包含。重复路径到达同一组开关只算同一成员。 -/
def Antichain (C : Family) := ∀ x y, C x → C y → Within x y → Within y x

/-- 在合法域内比较覆盖，不要求压缩前后的路径顺序及结点个数一致。 -/
structure Cert (d : Provenance.Menu) (D : Family) (F : Table) (C : Family) : Prop where
  domain : Domain d D
  based : Based d D F
  closed : ∀ s, D s → Closed d F s
  clashes : ∀ s, D s → (Covered C s ↔ Covered (collisions d F) s)
  legal : ∀ c, C c → D c
  minimal : Antichain C

theorem bad_iff (cert : Cert d D F C) (ok : D s) :
    Provenance.Bad d s ↔ Covered C s := by
  rw [cert.clashes s ok]
  exact ⟨fun bad => Classical.byContradiction fun clear =>
    bad ⟨_,no_clash (cert.closed s ok) clear⟩,clash_sound cert.based ok⟩

theorem value_model (cert : Cert d D F C) (ok : D s) (absent : ¬Covered C s) :
    Provenance.Valid d s (value F s) :=
  no_clash (cert.closed s ok) fun hit => absent ((cert.clashes s ok).mpr hit)

/-- 不只是逐撤。冲突组内任意真子集，在本次选择上重读同一份支持族即可得到
    完整模型。仍有另一路支持的原子不能因删去前一路而被一并清空。 -/
theorem subset_model (cert : Cert d D F C) (listed : C s)
    (sub : Within t s) (proper : ¬Within s t) :
    Provenance.Valid d t (value F t) := by
  apply value_model cert (cert.domain.down s t (cert.legal s listed) sub)
  rintro ⟨c,h,inc⟩
  have back := cert.minimal c s h listed (fun a ha => sub a (inc a ha))
  exact proper fun a ha => inc a (back a ha)

theorem deletion_model (cert : Cert d D F C) (listed : C s) (k : Int) (hk : s k) :
    let remaining := fun a => s a ∧ a ≠ k
    Provenance.Valid d remaining (value F remaining) :=
  subset_model cert listed (fun _ h => h.1) (fun sub => (sub k hk).2 rfl)

theorem core_sound (cert : Cert d D F C) (listed : C s) :
    Provenance.Allowed d s ∧ MinimalBad (Provenance.Bad d) s := by
  have valid := cert.legal s listed
  exact ⟨cert.domain.allowed s valid,
    (bad_iff cert valid).mpr ⟨s,listed,fun _ => id⟩,
    fun k hk bad => bad ⟨_,deletion_model cert listed k hk⟩⟩

/-- 对任一合法选择同时核验冲突与按包含极小的精确性。 -/
theorem exact_cover (cert : Cert d D F C) (ok : D s) :
    (Provenance.Bad d s ↔ Covered C s) ∧
    (MinimalBad (Provenance.Bad d) s ↔ C s) :=
  Joint.cover_exact (Provenance.monotone d) D C (fun _ h => (core_sound cert h).2)
    (fun _ h => (bad_iff cert h).mp) s ok

/-- 成员本身须合法。不作这个限制，域外多列一个组也可能不改变合法选择上的覆盖。 -/
theorem members_iff (cert : Cert d D F C) (s : Keys) :
    C s ↔ D s ∧ MinimalBad (Provenance.Bad d) s :=
  ⟨fun h => ⟨cert.legal s h,(core_sound cert h).2⟩,
   fun h => (exact_cover cert h.1).2.mp h.2⟩

/-! 二叉集合族的同层运算。变量次序严格递增保证子族不再含本层键。
    低支和高支合并时，只能由低支消去含该键的超集。 -/

def insert (k : Int) (t : Keys) : Keys := fun a => a = k ∨ t a

def avoids (k : Int) (P : Family) := ∀ t, P t → ¬t k

def without (P Q : Family) : Family := fun t => P t ∧ ¬Covered Q t

def node (k : Int) (lo hi : Family) := fork k lo (without hi lo)

theorem fork_member (k : Int) (P Q : Family) (s : Keys) :
    fork k P Q s ↔ P s ∨ ∃ t, Q t ∧ s = insert k t := by
  refine or_congr_right ?_
  constructor
  · rintro ⟨_,t,rfl,h,e⟩
    exact ⟨t,h,e⟩
  · rintro ⟨t,h,e⟩
    exact ⟨_,t,rfl,h,e⟩

theorem skip_key {k : Int} (free : avoids k P) (s : Keys) :
    Covered P (insert k s) ↔ Covered P s := by
  constructor
  · rintro ⟨t,h,p⟩
    exact ⟨t,h,fun a q => (p a q).resolve_left (fun e => free t h (e ▸ q))⟩
  · exact covered_mono (fun _ h => .inr h)

/-- 同一键两侧同时递归。目标低支无需看另一高支，高支则须排除两侧。 -/
theorem without_step (k : Int) (P Q U V : Family)
    (p : avoids k P) (u : avoids k U) (v : avoids k V) :
    without (fork k P Q) (fork k U V) =
      fork k (without P U) (without (without Q V) U) := by
  funext s
  apply propext
  unfold without
  rw [fork_member,fork_member,fork_iff]
  constructor
  · rintro ⟨h|⟨t,h,rfl⟩,clear⟩
    · exact .inl ⟨h,fun x => clear (.inl x)⟩
    · exact .inr ⟨t,⟨⟨h,fun x => clear (.inr ⟨.inl rfl,(skip_key v t).mpr x⟩)⟩,
        fun x => clear (.inl ((skip_key u t).mpr x))⟩,rfl⟩
  · rintro (⟨h,n⟩|⟨t,⟨⟨h,b⟩,a⟩,rfl⟩)
    · exact ⟨.inl h,fun x => x.elim n (fun e => p s h e.1)⟩
    · exact ⟨.inr ⟨t,h,rfl⟩,fun x => x.elim
        (fun e => a ((skip_key u t).mp e)) (fun e => b ((skip_key v t).mp e.2))⟩

theorem node_iff (k : Int) (lo hi : Family) (s : Keys) :
    Covered (node k lo hi) s ↔ Covered lo s ∨ s k ∧ Covered hi s := by
  rw [node,fork_iff]
  constructor
  · rintro (p|⟨t,u,h,sub⟩)
    · exact .inl p
    · exact .inr ⟨t,u,h.1,sub⟩
  · rintro (p|⟨t,u,h,sub⟩)
    · exact .inl p
    · by_cases e : Covered lo u
      · exact .inl (covered_mono sub e)
      · exact .inr ⟨t,u,⟨h,e⟩,sub⟩

theorem union_step (k : Int) (P Q U V : Family) (s : Keys) :
    Covered (node k (either P U) (either Q V)) s ↔
    Covered (either (fork k P Q) (fork k U V)) s := by
  simp only [node_iff,either_iff,fork_iff]
  grind

theorem product_step (k : Int) (P Q U V : Family) (s : Keys) :
    Covered (node k (both P U) (either (both Q (either U V)) (both P V))) s ↔
    Covered (both (fork k P Q) (fork k U V)) s := by
  simp only [node_iff,both_iff,either_iff,fork_iff]
  grind

theorem node_antichain (k : Int) (lo hi : Family)
    (fl : avoids k lo) (fh : avoids k hi) (l : Antichain lo) (h : Antichain hi) :
    Antichain (node k lo hi) := by
  intro x y hx hy sub
  rw [node,fork_member] at hx hy
  rcases hx with p|⟨u,⟨p,_⟩,rfl⟩ <;> rcases hy with q|⟨v,⟨q,clear⟩,rfl⟩
  · exact l x y p q sub
  · exact (clear ((skip_key fl v).mp ⟨x,p,sub⟩)).elim
  · exact (fl y q (sub k (.inl rfl))).elim
  · have inc : Within u v := fun a k' => (sub a (.inr k')).resolve_left
      (fun e => fh u p (e ▸ k'))
    exact fun a r => r.imp_right (h u v p q inc a)

/-- 同步轮与按顺序更新只要都由已有依据生成、且都达到闭合，
    就在每个合法选择上得到相同的可推判断。无须两个图的结点号相同。 -/
theorem order_independent (left : Based d D F) (right : Based d D G) (ok : D s)
    (lf : Closed d F s) (rg : Closed d G s) : value F s = value G s :=
  (exact_atoms left ok lf).trans (exact_atoms right ok rg).symm

/-! 只为可能发生拒绝或正反相遇的部分存支持族。全表的逐撤赋值还须把其余
    可推项补回。这里的“规则”只指给定菜单内的有向律，析取选择另验。 -/

def source (d : Provenance.Menu) (s : Keys) (a : Int) :=
  ∃ r, active d s r ∧ r.gives = some a

/-- cone 对指向拒绝或相遇处的全部产生式逆向封闭。signed 只需每对取一个
    方向。仅由外给两面形成的相遇，须由合法输入的排斥条件排除。 -/
structure Cone (d : Provenance.Menu) (D : Family) (cone signed : Keys) : Prop where
  relevant : ∀ s, D s → Relevant (active d s) cone
  signs : ∀ a, signed a → cone a ∧ cone (-a)
  pairs : ∀ s, D s → ∀ a, source d s a → source d s (-a) → signed a ∨ signed (-a)

def Roots (d : Provenance.Menu) (F : Table) (signed s : Keys) :=
  (∃ a, signed a ∧ value F s a ∧ value F s (-a)) ∨
  ∃ k, s k ∧ ∃ r ∈ d.laws k, r.gives = none ∧ contains (value F s) r.needs

def ConeClosed (d : Provenance.Menu) (F : Table) (cone s : Keys) :=
  ∀ a, cone a → value (advance d F) s a → value F s a

theorem has_source {a : Int} (h : provable d s a) : source d s a := by
  cases h with
  | input _ h => contradiction
  | step r _ k e _ => exact ⟨r,k,e⟩

variable {cone signed : Keys}

theorem cone_iff (scope : Cone d D cone signed) (based : Based d D F)
    (ok : D s) (closed : ConeClosed d F cone s) (a : Int) (inside : cone a) :
    value F s a ↔ provable d s a := by
  refine ⟨based s ok a,fun h => ?_⟩
  apply support_bound (scope.relevant s ok) (fun _ _ p => p.elim) _ h inside
  rintro r x ⟨k,on,hr⟩ e needed ready
  exact closed x needed ((advance_iff _ _ _ _).mpr (.inr ⟨k,on,r,hr,e,ready⟩))

/-- 全表补全。这里按开关定义集合族，不要求实际存储域外的每条推导路径。 -/
def complete (d : Provenance.Menu) : Table := fun a t => provable d t a

theorem complete_value (d : Provenance.Menu) (s : Keys) :
    value (complete d) s = provable d s := by
  funext a
  apply propext
  constructor
  · rintro ⟨t,h,sub⟩
    change provable d t a at h
    induction h with
    | input _ p => contradiction
    | step r x active e _ ih =>
      obtain ⟨k,on,hr⟩ := active
      exact .step r x ⟨k,sub k on,hr⟩ e ih
  · exact fun h => ⟨s,h,fun _ => id⟩

/-- 逐撤时可先读同一支持图，再让原表从这些已证项开始继续正推。 -/
theorem replay_completion (based : Based d D F) (ok : D s) :
    Derived (active d s) (value F s) = value (complete d) s := by
  rw [complete_value]
  funext a
  apply propext
  constructor
  · intro h
    induction h with
    | input x h => exact based s ok x h
    | step r x hr e _ ih => exact .step r x hr e ih
  · exact fun h => forward_mono (fun _ k => k.elim) h

theorem cone_roots_iff (scope : Cone d D cone signed) (based : Based d D F)
    (ok : D s) (closed : ConeClosed d F cone s) :
    Covered (collisions d (complete d)) s ↔ Roots d F signed s := by
  rw [collisions_iff,complete_value]
  have inside := cone_iff scope based ok closed
  constructor
  · rintro (⟨a,p,n⟩|⟨k,on,r,hr,e,ready⟩)
    · have take (x : Int) (hx : signed x) (u : provable d s x) (v : provable d s (-x)) :
          Roots d F signed s := .inl ⟨x,hx,(inside _ (scope.signs _ hx).1).mpr u,
            (inside _ (scope.signs _ hx).2).mpr v⟩
      rcases scope.pairs s ok a (has_source p) (has_source n) with h|h
      · exact take a h p n
      · exact take (-a) h n (by simpa)
    · have body := (scope.relevant s ok).1 r ⟨k,on,hr⟩ e
      exact .inr ⟨k,on,r,hr,e,fun x hx => (inside x (body x hx)).mpr (ready x hx)⟩
  · rintro (⟨a,_,p,n⟩|⟨k,on,r,hr,e,ready⟩)
    · exact .inl ⟨a,based s ok a p,based s ok _ n⟩
    · exact .inr ⟨k,on,r,hr,e,fun x hx => based s ok x (ready x hx)⟩

/-- 只存反向依赖范围的根也能交付完整证书。逐撤模型由 deletion_model
    与 replay_completion 给出，域外尚未补回时不能直接用稀疏表作完整模型。 -/
theorem cone_certificate (domain : Domain d D) (scope : Cone d D cone signed)
    (based : Based d D F) (closed : ∀ s, D s → ConeClosed d F cone s)
    (roots : ∀ s, D s → (Covered C s ↔ Roots d F signed s))
    (legal : ∀ c, C c → D c) (minimal : Antichain C) :
    Cert d D (complete d) C := by
  refine ⟨domain,?_,?_,fun s hs =>
    (roots s hs).trans (cone_roots_iff scope based hs (closed s hs)).symm,legal,minimal⟩
  · intro s _
    rw [complete_value]
    exact fun _ => id
  · intro s _ a h
    rw [advance_iff,complete_value] at h
    rw [complete_value]
    rcases h with p|⟨k,on,r,hr,e,ready⟩
    · exact p
    · exact .step r a ⟨k,on,hr⟩ e ready

/-- 跳过本层键相当于空高支。可把不同起始变量的图统一到同层公式。 -/
theorem missing_high (k : Int) (P : Family) : fork k P zero = P := by
  funext s
  apply propext
  simp [fork_member,zero]

/-- 即使互斥需要三个或更多输入，也只要求禁组不包含于任何合法选择。 -/
theorem without_iff (forbidden P : Family) (s : Keys) (legal : ¬Covered forbidden s) :
    Covered (without P forbidden) s ↔ Covered P s := by
  constructor
  · exact fun ⟨u,h,k⟩ => ⟨u,h.1,k⟩
  · exact fun ⟨u,h,k⟩ => ⟨u,⟨h,fun p => legal (covered_mono k p)⟩,k⟩

/-- 一次只更新部分后件时，把每次原地写入视作一个子步。只要有依据且最终闭合，
    同步轮和顺序更新在锥内相同。 -/
theorem cone_order (scope : Cone d D cone signed) (ok : D s)
    (left : Based d D F) (right : Based d D G)
    (lf : ConeClosed d F cone s) (rg : ConeClosed d G cone s) (a : Int) (inside : cone a) :
    value F s a ↔ value G s a :=
  (cone_iff scope left ok lf a inside).trans (cone_iff scope right ok rg a inside).symm

/-- 各开关组可有重复来源。给定一条律，只要任一所属组仍被选中就要检查。 -/
def owners (d : Provenance.Menu) (r : Law Int) : Family :=
  fun u => ∃ k, r ∈ d.laws k ∧ key k u

theorem owners_iff (d : Provenance.Menu) (s : Keys) (r : Law Int) :
    Covered (owners d r) s ↔ active d s r := by
  constructor
  · rintro ⟨u,⟨k,hr,h⟩,sub⟩
    exact ⟨k,(key_iff _ _).mp ⟨u,h,sub⟩,hr⟩
  · rintro ⟨k,on,hr⟩
    exact ⟨_,⟨k,hr,rfl⟩,by rintro _ rfl; exact on⟩

theorem group_trigger (d : Provenance.Menu) (s : Keys) (r : Law Int) (F : Table) :
    Covered (both (owners d r) (body F r.needs)) s ↔
      active d s r ∧ contains (value F s) r.needs := by
  rw [both_iff,owners_iff,body_iff]

/-- 实际逐撤回放只取原表在剩余键上的可达闭包，不能沿用删除前的支持。 -/
theorem replay_deletion (cert : Cert d D (complete d) C) (based : Based d D F)
    (listed : C s) (k : Int) (hk : s k) :
    let t := fun a => s a ∧ a ≠ k
    Provenance.Valid d t (Derived (active d t) (value F t)) := by
  intro t
  have ok : D t := cert.domain.down s t (cert.legal s listed) (fun _ h => h.1)
  rw [replay_completion based ok]
  exact deletion_model cert listed k hk

end MedicalHarness.Global.Interpretation.FamilyCertificate
