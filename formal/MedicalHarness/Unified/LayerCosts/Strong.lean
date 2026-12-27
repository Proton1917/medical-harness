import MedicalHarness.Unified.LayerCosts.Path
import MedicalHarness.Unified.LayerCosts.Denial

/-! 单项入口共用两个结论时，哪些律不能和别的推导重复计费。
    背景、两个结论和计价的入口都先固定。允许有环，显、隐两种后件一同正推。 -/
namespace MedicalHarness.Unified.LayerCosts.Strong
open Global Global.Joint Irredundance Irredundance.Factor SupportPath
open scoped Classical

variable {A B : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
  {rs : List (Clause A B)} {d : List A} {a : A} {v : Val A}

/-- 一份可补的行。两个结论同由背景与入口强制，单独各有不含另一项的见证。 -/
structure Row (old : Val A → Prop) (d : List A) (a h k : A) (v : Val A) : Prop where
  model : old v
  base : contains v d
  input : v a
  force : ∀ u, old u → contains u d → u a → u h ∧ u k
  left : ∃ u, old u ∧ contains u d ∧ u h ∧ ¬u k
  right : ∃ u, old u ∧ contains u d ∧ u k ∧ ¬u h

/-- 判断一个文字是否足够。量化每份合格的隐扩充，不只看一份计算见证。 -/
def forces (rs : List (Clause A B)) (old : Val A → Prop) (hidden : Val B → Prop)
    (d : List A) (h k : A) (z : A ⊕ B) :=
  ∀ v w, old v → contains v d → hidden w → Models rs v w →
    Sum.elim v w z → v h ∧ v k

/-- 本行可计费的律。前件须有单个足够的文字，不把整个合取的充分性分给各项。 -/
def paid (rs : List (Clause A B)) (old : Val A → Prop) (hidden : Val B → Prop)
    (d : List A) (a h k : A) (r : Clause A B) :=
  r ∈ rs ∧ contains (Denial.closure rs (a :: d)) r.needs ∧
    ∃ z ∈ r.needs, forces rs old hidden d h k z

variable {h k : A}

/-- 在既有背景上另给一个有号项，此项可见或隐藏。 -/
def seed (d : List A) (x : A ⊕ B) : Val (A ⊕ B) :=
  fun y => y = x ∨ Sum.elim (· ∈ d) (fun _ => False) y

private theorem from_seed {x : A ⊕ B} {w : Val B} (base : contains v d)
    (m : Models rs v w) (present : Sum.elim v w x) :
    fits (· ∈ rs) (seed d x) (Sum.elim v w) := by
  refine ⟨?_,m⟩
  rintro y (rfl|p)
  · exact present
  · cases y with
    | inl y => exact base y p
    | inr _ => exact p.elim

/-- 同一背景下，单凭 x 就能正推出 z 时，z 的充分性可传给 x。
    若还需要背景外的其他项，这个推论不适用。 -/
theorem backward {x z : A ⊕ B}
    (proof : Derived (· ∈ rs) (seed d x) z) (out : forces rs old hidden d h k z) :
    forces rs old hidden d h k x := by
  intro u w ok base leg m present
  exact out u w ok base leg m (Joint.least (from_seed base m present) proof)

/-- 入口有实际模型时，强项恰是同一背景下能正向推出两个结论的项。
    无模型的入口不能据语义蕴涵推称已有两份正向证据。 -/
theorem forces_iff (e : Exact rs old visible hidden)
    (down : ∀ s t, visible t → sub s t → visible s) {x : A ⊕ B}
    {w : Val B} (ok : old v) (base : contains v d)
    (leg : hidden w) (m : Models rs v w) (present : Sum.elim v w x) :
    let c := Derived (· ∈ rs) (seed d x)
    forces rs old hidden d h k x ↔ c (.inl h) ∧ c (.inl k) := by
  let c := Derived (· ∈ rs) (seed d x)
  constructor
  · intro strong
    have valid := from_seed base m present
    have reached := Joint.canonical ((Joint.joint_iff _ _).mp ⟨_,valid⟩)
    have hiddenOk := e.down (fun y => c (.inr y)) w leg
      (fun _ p => Joint.least valid p)
    have split : Sum.elim (fun a => c (.inl a)) (fun b => c (.inr b)) = c := by
      funext z; cases z <;> rfl
    have model : Models rs (fun a => c (.inl a)) (fun b => c (.inr b)) := by
      unfold Models
      rw [split]
      exact reached.2
    have projected : old (fun a => c (.inl a)) :=
      (e.iff _).mpr ⟨down _ _ ((e.iff _).mp ok).1 (fun _ p => Joint.least valid p),
        _,hiddenOk,model⟩
    exact strong _ _ projected (fun _ p => reached.1 _ (.inr p)) hiddenOk model
      (by rw [split]; exact reached.1 _ (.inl rfl))
  · rintro ⟨l,r⟩ u w' _ bg _ rules on
    have valid := from_seed bg rules on
    exact ⟨Joint.least valid l, Joint.least valid r⟩

private theorem below (e : Exact rs old visible hidden) (r : Row old d a h k v) :
    sub (Denial.closure rs (a :: d)) (ext rs v) := by
  intro z hz
  apply Joint.least _ hz
  refine ⟨?_,e.model r.model⟩
  rintro (x|y) p
  · exact (List.mem_cons.mp p).elim (fun eq => eq.symm ▸ r.input) (r.base x)
  · exact p.elim

/-- 一次合格的正推已经包含两个可见结论，且其中每一步都能在给定行上触发。 -/
theorem closed (e : Exact rs old visible hidden) (r : Row old d a h k v)
    (down : ∀ s t, visible t → sub s t → visible s) :
    let c := Denial.closure rs (a :: d)
    c (.inl h) ∧ c (.inl k) ∧ sub c (ext rs v) := by
  obtain ⟨_,w,leg,m⟩ := (e.iff v).mp r.model
  have both := (forces_iff e down (h := h) (k := k) (x := .inl a)
    r.model r.base leg m r.input).mp (fun u _ ok base _ _ => r.force u ok base)
  have same : seed d (Sum.inl a : A ⊕ B) =
      Sum.elim (· ∈ a :: d) (fun _ => False) := by
    funext z
    cases z <;> simp [seed]
  rw [same] at both
  exact ⟨both.1,both.2,below e r⟩

/-- 把一类文字 S 暂时屏蔽。凡读取 S 而产生 S 外文字的步骤，只要能补回其后件，
    其余非 S 项就都可按原推导次序重放。S 可取全部强项，亦可只取原入口。 -/
theorem replay (S : Val (A ⊕ B)) (source : S (.inl a))
    {u : Val A} {w : Val B} (base : contains u d) (m : Models rs u w)
    (supply : ∀ t ∈ rs, contains (Denial.closure rs (a :: d)) t.needs →
      (∃ y ∈ t.needs, S y) → ∀ z, t.gives = some z → ¬S z → Sum.elim u w z)
    {z} (proof : Denial.closure rs (a :: d) z) (weak : ¬S z) :
    Sum.elim u w z := by
  induction proof with
  | input y p =>
    cases y with
    | inl x =>
      rcases List.mem_cons.mp p with rfl|hx
      · exact (weak source).elim
      · exact base x hx
    | inr _ => exact p.elim
  | step t y ht out use ih =>
    by_cases hit : ∃ x ∈ t.needs, S x
    · exact supply t ht use hit y out weak
    obtain ⟨z,hz,on⟩ := m t ht (fun x hx => ih x hx (fun s => hit ⟨x,hx,s⟩))
    exact Option.some.inj (hz.symm.trans out) ▸ on

private theorem crossing (S : Val (A ⊕ B)) (source : S (.inl a))
    (weak : ¬S (.inl h)) (proof : Denial.closure rs (a :: d) (.inl h))
    {u : Val A} {w : Val B} (base : contains u d) (m : Models rs u w) (miss : ¬u h) :
    ∃ t ∈ rs, contains (Denial.closure rs (a :: d)) t.needs ∧
      (∃ y ∈ t.needs, S y) ∧ ∃ z, t.gives = some z ∧ ¬S z ∧ ¬Sum.elim u w z := by
  apply Classical.byContradiction
  intro n
  exact miss (replay S source base m (fun t ht use hit z out nz =>
    Classical.byContradiction fun lost => n ⟨t,ht,use,hit,z,out,nz,lost⟩) proof weak)


variable (down : ∀ s t, visible t → sub s t → visible s)
  (e : Exact rs old visible hidden) (row : Row old d a h k v)
include down e row

/-- 在一份尚缺某结论的模型上，沿原行推导跨出 S，至少一次必取得该模型未取的非 S 项。 -/
private theorem escape (S : Val (A ⊕ B)) (src : S (.inl a))
    (strength : sub S (forces rs old hidden d h k))
    {u : Val A} {w : Val B} (base : contains u d) (m : Models rs u w)
    (miss : ¬(u h ∧ u k)) :
    ∃ t, paid rs old hidden d a h k t ∧ (∃ y ∈ t.needs, S y) ∧
      ∃ z, t.gives = some z ∧ ¬S z ∧ ¬Sum.elim u w z := by
  obtain ⟨left,right,_⟩ := closed e row down
  have weak {b c} (test : ∃ l, old l ∧ contains l d ∧ l b ∧ ¬l c)
      (absent : ∀ l : Val A, l h ∧ l k → l c) : ¬S (.inl b) := by
    obtain ⟨l,valid,ctx,on,off⟩ := test
    obtain ⟨_,z,leg,good⟩ := (e.iff l).mp valid
    exact fun s => off (absent l (strength _ s l z valid ctx leg good on))
  have obtainStep {b} (small : ¬S (.inl b))
      (reach : Denial.closure rs (a :: d) (.inl b)) (lost : ¬u b) :
      ∃ t, paid rs old hidden d a h k t ∧ (∃ y ∈ t.needs, S y) ∧
        ∃ z, t.gives = some z ∧ ¬S z ∧ ¬Sum.elim u w z := by
    obtain ⟨t,ht,body,read,out⟩ := crossing S src small reach base m lost
    obtain ⟨y,inBody,sy⟩ := read
    exact ⟨t,⟨ht,body,y,inBody,strength y sy⟩,⟨y,inBody,sy⟩,out⟩
  by_cases hit : u h
  · exact obtainStep (weak row.right (fun _ p => p.1)) right (fun z => miss ⟨hit,z⟩)
  · exact obtainStep (weak row.left (fun _ p => p.2)) left hit

/-- 若直接读输入的可用律只有一条，单给它的后件即可重放两结论。 -/
theorem one_entry {r : Clause A B} {z : A ⊕ B} (out : r.gives = some z)
    (sole : ∀ t, paid rs old hidden d a h k t → Sum.inl a ∈ t.needs → t = r) :
    forces rs old hidden d h k z := by
  intro u w _ base _ m on
  apply Classical.byContradiction
  intro miss
  obtain ⟨t,ht,⟨_,hy,rfl⟩,y,g,_,off⟩ := escape down e row (· = .inl a) rfl
    (by rintro _ rfl; exact fun u _ valid b _ _ => row.force u valid b) base m miss
  rw [sole t ht hy] at g
  exact off (Option.some.inj (out.symm.trans g) ▸ on)

/-- 至少两条不同的律读取强项而产生非强项。所取两步的后件也不同。 -/
theorem two_outputs :
    ∃ r s, paid rs old hidden d a h k r ∧ paid rs old hidden d a h k s ∧
      r.gives ≠ s.gives ∧ ∀ z, (r.gives = some z ∨ s.gives = some z) →
        ¬forces rs old hidden d h k z := by
  let S := forces rs old hidden d h k
  have src : S (.inl a) := fun u _ valid b _ _ => row.force u valid b
  obtain ⟨u,ok,base,on,off⟩ := row.left
  obtain ⟨_,w,_,m⟩ := (e.iff u).mp ok
  obtain ⟨r,hr,_,x,g,nx,_⟩ :=
    escape down e row S src (fun _ => id) base m (fun p => off p.2)
  unfold S forces at nx
  obtain ⟨u',miss⟩ := Classical.not_forall.mp nx
  obtain ⟨w',miss⟩ := Classical.not_forall.mp miss
  simp only [Classical.not_imp] at miss
  obtain ⟨_,base',_,m',yes,absent⟩ := miss
  obtain ⟨s,hs,_,y,f,ny,no⟩ := escape down e row S src (fun _ => id) base' m' absent
  refine ⟨r,s,hr,hs,fun same => no (Option.some.inj (g.symm.trans (same.trans f)) ▸ yes),?_⟩
  rintro z (p|p)
  · exact Option.some.inj (g.symm.trans p) ▸ nx
  · exact Option.some.inj (f.symm.trans p) ▸ ny

/-- 或两条不同的收费律直接读入口，或至少要三条，其中一条直接读入口。 -/
theorem alternatives :
    ∃ r, paid rs old hidden d a h k r ∧ Sum.inl a ∈ r.needs ∧
      ((∃ s, paid rs old hidden d a h k s ∧ Sum.inl a ∈ s.needs ∧ s ≠ r) ∨
       (∃ s t, paid rs old hidden d a h k s ∧ paid rs old hidden d a h k t ∧
         s ≠ r ∧ t ≠ r ∧ s ≠ t)) := by
  obtain ⟨u,valid,base,on,off⟩ := row.left
  obtain ⟨_,w,_,m⟩ := (e.iff u).mp valid
  obtain ⟨r,hr,⟨_,aIn,rfl⟩,x,g,_,_⟩ := escape down e row (· = .inl a) rfl
    (by rintro _ rfl; exact fun u _ ok b _ _ => row.force u ok b)
    base m (fun p => off p.2)
  refine ⟨r,hr,aIn,?_⟩
  by_cases one : ∃ s, paid rs old hidden d a h k s ∧ Sum.inl a ∈ s.needs ∧ s ≠ r
  · exact .inl one
  right
  have strong := one_entry down e row g (fun t ht inBody =>
    Classical.byContradiction fun ne => one ⟨t,ht,inBody,ne⟩)
  obtain ⟨s,t,hs,ht,ne,weak⟩ := two_outputs down e row
  exact ⟨s,t,hs,ht,fun eq => weak x (.inl (eq ▸ g)) strong,
    fun eq => weak x (.inr (eq ▸ g)) strong, fun eq => ne (congrArg Law.gives eq)⟩

/-- 若只能落到两个已占位置，就必须是两条不同的、均直接读取本行入口的律。
    两行互缺对方入口时，任何一个这样的位置不能同时供两行使用。 -/
theorem two_places (r s : Clause A B)
    (cover : ∀ t, paid rs old hidden d a h k t → t = r ∨ t = s) :
    r ≠ s ∧ Sum.inl a ∈ r.needs ∧ Sum.inl a ∈ s.needs := by
  obtain ⟨u,hu,read,alt⟩ := alternatives down e row
  have cu := cover _ hu
  rcases alt with ⟨x,hx,readX,ne⟩ | ⟨x,y,hx,hy,p,q,t⟩
  · have cx := cover _ hx
    grind
  · have cx := cover _ hx
    have cy := cover _ hy
    grind

omit row down

/-- 即使各个前件分别靠不同反模型覆盖，也足以排除本次计费。 -/
theorem excludes {r : Clause A B} (use : paid rs old hidden d a h k r)
    (cover : ∀ z ∈ r.needs, ∃ u, old u ∧ contains u d ∧ ¬(u h ∧ u k) ∧ ext rs u z) :
    False := by
  obtain ⟨z,mem,strong⟩ := use.2.2
  obtain ⟨u,valid,base,miss,on⟩ := cover z mem
  obtain ⟨_,w,leg,m⟩ := (e.iff u).mp valid
  exact miss (strong u (H rs u) valid base (e.down _ _ leg (h_sound m)) (e.model valid) on)

theorem not_shared {r : Clause A B} (use : paid rs old hidden d a h k r)
    {u w : Val A} (larger : sub u w) (ok : old w) (base : contains w d)
    (miss : ¬(w h ∧ w k)) : ¬Section.Outputs.On rs u r := by
  intro on
  exact excludes e use fun z mem => ⟨w,ok,base,miss,ext_mono rs larger z (body.mpr on z mem)⟩

omit e

private theorem double {I C : Type} (rows : List I) (pool : List C)
    (fee : I → C → Prop) (nd : rows.Nodup)
    (apart : ∀ i ∈ rows, ∀ j ∈ rows, ∀ r, fee i r → fee j r → i = j)
    (each : ∀ i ∈ rows, ∃ r ∈ pool, ∃ t ∈ pool, fee i r ∧ fee i t ∧ r ≠ t) :
    2 * rows.length ≤ pool.length := by
  induction rows generalizing pool with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨out,uniq⟩ := List.nodup_cons.mp nd
    obtain ⟨r,hr,t,ht,fr,ft,diff⟩ := each i (.head _)
    have next : t ∈ pool.erase r := (List.mem_erase_of_ne (Ne.symm diff)).mpr ht
    have keep (j) (hj : j ∈ rest) (s) (hs : s ∈ pool) (use : fee j s) :
        s ∈ (pool.erase r).erase t := by
      have miss (b) (f : fee i b) : s ≠ b :=
        fun eq => out ((apart j (.tail _ hj) i (.head _) s use (eq ▸ f)) ▸ hj)
      exact (List.mem_erase_of_ne (miss t ft)).mpr ((List.mem_erase_of_ne (miss r fr)).mpr hs)
    have result := ih ((pool.erase r).erase t) uniq
      (fun j hj k hk => apart j (.tail _ hj) k (.tail _ hk)) (by
        intro j hj
        obtain ⟨x,hx,y,hy,u,v,ne⟩ := each j (.tail _ hj)
        exact ⟨x,keep _ hj _ hx u,y,keep _ hj _ hy v,u,v,ne⟩)
    rw [List.length_erase_of_mem next,List.length_erase_of_mem hr] at result
    have := List.length_pos_of_mem next
    rw [List.length_erase_of_mem hr] at this
    simp only [List.length_cons]
    omega

include down e

/-- 同一对结论由多条入口产生。若每条入口都有两步直接读取，费用至少为两倍入口数。
    否则某一行有两步可从直接读取的分配中另行划出。pool 只须覆盖本组的收费律。 -/
theorem lower (roots : List A) (nd : roots.Nodup) (m : A → Val A)
    (check : ∀ x ∈ roots, Row old d x h k (m x))
    (apart : ∀ x ∈ roots, ∀ y ∈ roots, m x y → x = y)
    (pool : List (Clause A B))
    (inPool : ∀ x ∈ roots, ∀ r, paid rs old hidden d x h k r → r ∈ pool) :
    min (2 * roots.length) (roots.length + 2) ≤ pool.length := by
  let fee := fun (x : A) (r : Clause A B) =>
    paid rs old hidden d x h k r ∧ Sum.inl x ∈ r.needs
  have disjoint (x) (hx : x ∈ roots) (y) (hy : y ∈ roots) (r)
      (use : paid rs old hidden d x h k r) (other : fee y r) : x = y :=
    apart x hx y hy (below e (check x hx) (.inl y) (use.2.1 _ other.2))
  have once : ∀ x ∈ roots, ∀ y ∈ roots, ∀ r, fee x r → fee y r → x = y :=
    fun x hx y hy r h => disjoint x hx y hy r h.1
  by_cases many : ∀ x ∈ roots, ∃ r ∈ pool, ∃ t ∈ pool, fee x r ∧ fee x t ∧ r ≠ t
  · exact Nat.le_trans (Nat.min_le_left _ _) (double roots pool fee nd once many)
  obtain ⟨x,no⟩ := Classical.not_forall.mp many
  obtain ⟨hx,one⟩ := Classical.not_imp.mp no
  obtain ⟨r,hr,on,alt⟩ := alternatives down e (check x hx)
  rcases alt with ⟨s,hs,fromX,ne⟩|⟨s,t,hs,ht,sr,tr,st⟩
  · exact (one ⟨r,inPool _ hx _ hr,s,inPool _ hx _ hs,⟨hr,on⟩,⟨hs,fromX⟩,Ne.symm ne⟩).elim
  have ms := inPool _ hx _ hs
  have mt := (List.mem_erase_of_ne (Ne.symm st)).mpr (inPool _ hx _ ht)
  have result : roots.length ≤ ((pool.erase s).erase t).length := by
    apply count nd fee _ once
    intro y hy
    by_cases eq : x = y
    · subst y
      exact ⟨r,(List.mem_erase_of_ne (Ne.symm tr)).mpr
        ((List.mem_erase_of_ne (Ne.symm sr)).mpr (inPool _ hx _ hr)),hr,on⟩
    obtain ⟨u,hu,entry,_⟩ := alternatives down e (check y hy)
    have diff (z) (hz : paid rs old hidden d x h k z) : u ≠ z :=
      fun e' => eq (disjoint x hx y hy u (e' ▸ hz) ⟨hu,entry⟩)
    exact ⟨u,(List.mem_erase_of_ne (diff _ ht)).mpr
      ((List.mem_erase_of_ne (diff _ hs)).mpr (inPool _ hy _ hu)),hu,entry⟩
  have positive := List.length_pos_of_mem mt
  rw [List.length_erase_of_mem mt,List.length_erase_of_mem ms] at result
  rw [List.length_erase_of_mem ms] at positive
  omega

end MedicalHarness.Unified.LayerCosts.Strong

namespace MedicalHarness.Unified.LayerCosts.Strong
open Global Global.Joint Irredundance Irredundance.Factor SupportPath
open scoped Classical

variable {A B : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
  {rs : List (Clause A B)} {d : List A} {a h k : A} {v : Val A}

/-- 每个邻点都取最小隐扩充。由隐值交选出的同一条律，其隐前件
在每份邻点上都已取得，即使这些邻点不能合成一份模型。 -/
theorem joint_payment (e : Exact rs old visible hidden) {p : Probe A} (ok : p.good old visible) :
    ∃ r ∈ rs, p.pays rs r ∧ ∀ u, p.near u → hid r (H rs u) := by
  obtain ⟨leg,bad,⟨u,hu⟩,near⟩ := ok
  let w : Val B := fun y => ∀ v, p.near v → H rs v y
  obtain ⟨_,b,hb,m⟩ := (e.iff _).mp (near u hu)
  have allowed := e.down w b hb (fun y f => h_sound m _ (f u hu))
  have fail : ¬Models rs p.point w := fun sat => bad ((e.iff _).mpr ⟨leg,w,allowed,sat⟩)
  obtain ⟨r,hr,no⟩ : ∃ r ∈ rs, ¬obey (Sum.elim p.point w) r := by
    simpa only [Models,Classical.not_forall,exists_prop] using fail
  obtain ⟨base,off⟩ := miss no
  obtain ⟨read,back⟩ := body.mp base
  have every (v) (nv : p.near v) : hid r (H rs v) := fun y hy => back y hy v nv
  have force (v) (nv : p.near v) (use : vis r v) :=
    e.model (near v nv) r hr (body.mpr ⟨use,every v nv⟩)
  have eraseRead {x} (n : Sum.inl x ∉ r.needs) : vis r (erase p.point x) :=
    fun y k => ⟨read y k,fun eq => n (eq ▸ k)⟩
  have entry (none : ∀ x, r.gives ≠ some (.inl x)) :
      ∃ x, p.remove x ∧ Sum.inl x ∈ r.needs := by
    apply Classical.byContradiction
    intro avoid
    have fired (v) (nv : p.near v) := force v nv (by
      rcases nv with ⟨x,_,rfl⟩|⟨x,hx,rfl⟩
      · exact fun y k => .inl (read y k)
      · exact eraseRead (fun n => avoid ⟨x,hx,n⟩))
    obtain ⟨x,g,_⟩ := fired u hu
    cases x with
    | inl x => exact none x g
    | inr y =>
      apply off _ g
      change ∀ v, p.near v → H rs v y
      intro v nv
      obtain ⟨z,j,on⟩ := fired v nv
      rw [Option.some.inj (j.symm.trans g)] at on
      exact on
  refine ⟨r,hr,⟨⟨read,?_⟩,fun x hx => every _ (.inl ⟨x,hx,rfl⟩)⟩,every⟩
  cases g : r.gives with
  | none => exact entry (by simp [g])
  | some x =>
    cases x with
    | inr _ => exact entry (by simp [g])
    | inl x =>
      have out : ¬p.point x := off _ g
      refine ⟨out,?_,?_⟩
      · intro y mark
        obtain ⟨z,j,on⟩ := force _ (.inl ⟨y,mark,rfl⟩) (fun t k => .inl (read t k))
        rw [Option.some.inj (j.symm.trans g)] at on
        exact ((show put p.point y x from on).resolve_left out).symm
      · intro y hy
        apply Classical.byContradiction
        intro n
        obtain ⟨z,j,on⟩ := force _ (.inr ⟨y,hy,rfl⟩) (eraseRead n)
        rw [Option.some.inj (j.symm.trans g)] at on
        exact out (show erase p.point y x from on).1

/-- 不用把撤项模型和本行合并。只要在缺 y 的原模型 u 中能保留 w 除 x
以外的各项，就有一步直读 x，给出 y 或在 u 的隐闭包中没有的新项。 -/
theorem reader_gap (e : Exact rs old visible hidden)
    {w u : Val A} {x y : A} (bad : ¬old w) (leg : visible w) (fix : old (put w y))
    (good : old u) (lost : ¬u y) (rest : sub (erase w x) u) :
    ∃ r ∈ rs, vis r w ∧ hid r (H rs w) ∧ Sum.inl x ∈ r.needs ∧
      (r.gives = some (.inl y) ∨ ∃ z, r.gives = some (.inr z) ∧ ¬H rs u z) := by
  apply Classical.byContradiction
  intro no
  have pass {r : Clause A B} (read : vis r w) (none : Sum.inl x ∉ r.needs) : vis r u :=
    fun a ha => rest a ⟨read a ha,fun eq => none (eq ▸ ha)⟩
  have lift : sub (H rs w) (H rs u) := by
    intro z proof
    induction proof with
    | step r b m g f k ih =>
      by_cases use : Sum.inl x ∈ r.needs
      · exact Classical.byContradiction (fun miss =>
          no ⟨r,m,f,k,use,.inr ⟨b,g,miss⟩⟩)
      · exact h_closed r m b g (pass f use) ih
  obtain ⟨r,m,g,f,k⟩ := e.fire bad leg fix
  have avoid : Sum.inl x ∉ r.needs := fun hit => no ⟨r,m,f,k,hit,.inl g⟩
  obtain ⟨z,t,on⟩ := e.model good r m
    (body.mpr ⟨pass f avoid,fun b hb => lift b (k b hb)⟩)
  rw [Option.some.inj (t.symm.trans g)] at on
  exact lost on


/-- 两种结论之外，只为给隐项的步骤计费。 -/
def goal (h k : A) (r : Clause A B) :=
  r.gives = some (.inl h) ∨ r.gives = some (.inl k) ∨ ∃ z, r.gives = some (.inr z)

/-- 若本行正推只新增两个显项，可只对这两类显律和隐律用双位置判据。
在给定行上恢复全部正推后件即可，不要求删律后的表保持其他行。 -/
theorem two_goals (down : ∀ s t, visible t → sub s t → visible s)
    (e : Exact rs old visible hidden) (row : Row old d a h k v)
    (only : ∀ x, v x → x ∈ a :: d ∨ x = h ∨ x = k)
    (r s : Clause A B)
    (cover : ∀ t, paid rs old hidden d a h k t → goal h k t → t = r ∨ t = s) :
    r ≠ s ∧ Sum.inl a ∈ r.needs ∧ Sum.inl a ∈ s.needs := by
  let qs := rs.filter (fun t => decide (goal h k t))
  let allow (u : Val A) := visible u ∧ ∃ w, hidden w ∧ Models qs u w
  have small : Exact qs allow visible hidden := ⟨e.down,fun _ => Iff.rfl⟩
  have rule {t} (m : t ∈ qs) : t ∈ rs ∧ goal h k t := by simpa [qs] using m
  have left {u w} (sat : Models rs u w) : Models qs u w :=
    fun t ht => sat t (rule ht).1
  have keep {u} (good : old u) : allow u := by
    obtain ⟨leg,w,ok,sat⟩ := (e.iff _).mp good
    exact ⟨leg,w,ok,left sat⟩
  obtain ⟨l,q,bound⟩ := closed e row down
  have reach {u} (good : allow u) (base : contains u d) (src : u a) : u h ∧ u k := by
    obtain ⟨_,w,_,sat⟩ := good
    have start {x} (m : x ∈ a :: d) : u x :=
      (List.mem_cons.mp m).elim (fun eq => eq.symm ▸ src) (base x)
    have read : sub (Denial.closure rs (a :: d)) (Sum.elim u w) := by
      intro z proof
      induction proof with
      | input x p =>
        cases x with
        | inl y => exact start p
        | inr _ => exact p.elim
      | step t x ht out use ih =>
        by_cases pass : goal h k t
        · obtain ⟨y,hy,on⟩ := sat t (List.mem_filter.mpr ⟨ht,decide_eq_true pass⟩) ih
          exact Option.some.inj (hy.symm.trans out) ▸ on
        cases x with
        | inr y => exact (pass (.inr (.inr ⟨y,out⟩))).elim
        | inl x =>
          rcases only x (bound _ (.step t _ ht out use)) with p|rfl|rfl
          · exact start p
          · exact (pass (.inl out)).elim
          · exact (pass (.inr (.inl out))).elim
    exact ⟨read _ l,read _ q⟩
  have test : Row allow d a h k v := by
    obtain ⟨u,ok,b,c,f⟩ := row.left
    obtain ⟨w,good,d',g,m⟩ := row.right
    exact ⟨keep row.model,row.base,row.input,fun _ => reach,
      ⟨u,keep ok,b,c,f⟩,w,keep good,d',g,m⟩
  have larger : sub (Denial.closure qs (a :: d)) (Denial.closure rs (a :: d)) := by
    intro z p
    induction p with
    | input y h => exact .input y h
    | step t x ht out _ ih => exact .step t x (rule ht).1 out ih
  apply two_places down small test r s
  rintro t ⟨m,use,z,hz,f⟩
  exact cover t ⟨(rule m).1,fun y p => larger y (use y p),z,hz,
    fun u w good base ok sat => f u w (keep good) base ok (left sat)⟩ (rule m).2


/-- 旧位置取自某个试验点。它的隐前件须能在指定邻点得到，
它与本行同时能读的显项已经在背景内。 -/
def neighbor (rs : List (Clause A B)) (v : Val A) (d : List A)
    (side : Val A → Prop) (r : Clause A B) :=
  ∃ p : Probe A, p.uses r ∧ (∀ u, p.near u → hid r (H rs u)) ∧
    (∀ x, p.point x → v x → x ∈ d) ∧ ∃ u, side u ∧ p.near u

/-- 在撤项点产生一项本行也有的强隐项。 -/
def supplies (rs : List (Clause A B)) (v : Val A) (side : Val A → Prop)
    (strong : Val (A ⊕ B)) (r : Clause A B) :=
  ∃ u, side u ∧ vis r u ∧ hid r (H rs u) ∧
    ∃ z, r.gives = some (.inr z) ∧ strong (.inr z) ∧ H rs v z

/-- 对照点 w 中直接读 x 的隐步或最后给 y 的显出口。 -/
def direct (rs : List (Clause A B)) (w : Val A) (x y : A) (r : Clause A B) :=
  vis r w ∧ hid r (H rs w) ∧ Sum.inl x ∈ r.needs ∧
    (r.gives = some (.inl y) ∨ ∃ z, r.gives = some (.inr z))

/-- 撤项点可能与本行有相反记录。若旧位置要同时满足两处的隐前件，
就从撤项点回溯强隐项的产生律。若这一步只能借用同一个对照位置，
便在可以合并的另一份模型中重放对照点。两处都无新费用时，
本行能读强项的只余两个位置，其中一个不能读入口，与双位置判据相抵。 -/
theorem replay_extra (down : ∀ s t, visible t → sub s t → visible s)
    (e : Exact rs old visible hidden) (row : Row old d a h k v)
    (only : ∀ i, v i → i ∈ a :: d ∨ i = h ∨ i = k)
    (prior : Clause A B → Prop) (side : Val A → Prop)
    (first second control : Clause A B) (cannot : Sum.inl a ∉ second.needs)
    (w u : Val A) (x y : A) (bad : ¬old w) (leg : visible w) (fix : old (put w y))
    (good : old u) (lost : ¬u y) (rest : sub (erase w x) u) (carry : sub v u)
    (main : ∀ r, paid rs old hidden d a h k r → goal h k r → prior r →
      r = first ∨ r = second ∨ neighbor rs v d side r)
    (fromSide : ∀ r ∈ rs, supplies rs v side (forces rs old hidden d h k) r →
      prior r → r = control)
    (fromTest : ∀ r ∈ rs, direct rs w x y r → prior r → r = control) :
    ∃ r ∈ rs, ¬prior r ∧
      ((paid rs old hidden d a h k r ∧ goal h k r) ∨
       supplies rs v side (forces rs old hidden d h k) r ∨ direct rs w x y r) := by
  apply Classical.byContradiction
  intro none
  obtain ⟨t,ht,front,back,read,gap⟩ := reader_gap e bad leg fix good lost rest
  have dt : direct rs w x y t :=
    ⟨front,back,read,gap.imp_right (fun ⟨z,f,_⟩ => ⟨z,f⟩)⟩
  have same : t = control := fromTest t ht dt
    (Classical.byContradiction (fun no => none ⟨t,ht,no,.inr (.inr dt)⟩))
  have avoid {z} (head : control.gives = some (.inr z)) (known : H rs v z) : False := by
    rw [← same] at head
    rcases gap with out|⟨b,out,miss⟩
    · rw [head] at out
      cases out
    · have eq : z = b := Sum.inr.inj (Option.some.inj (head.symm.trans out))
      exact miss (h_mono rs carry _ (eq ▸ known))
  have bound := (closed e row down).2.2
  apply cannot
  apply (two_goals down e row only first second ?_).2.2
  intro r use out
  have taken : prior r := Classical.byContradiction
    (fun no => none ⟨r,use.1,no,.inl ⟨use,out⟩⟩)
  rcases main r use out taken with eq|eq|⟨p,uses,yes,common,b,here,near⟩
  · exact .inl eq
  · exact .inr eq
  obtain ⟨z,mem,strong⟩ := use.2.2
  have known := bound z (use.2.1 z mem)
  apply False.elim
  cases z with
  | inl i =>
    have occurs := common i (uses.1 i mem) known
    obtain ⟨l,ok,base,_,off⟩ := row.left
    obtain ⟨_,m,allowed,sat⟩ := (e.iff l).mp ok
    exact off (strong l m ok base allowed sat (base i occurs)).2
  | inr z =>
    have on : H rs v z := known
    cases yes b near z mem with
    | step q _ m g f k' =>
      have source : supplies rs v side (forces rs old hidden d h k) q :=
        ⟨b,here,f,k',z,g,strong,on⟩
      have eq := fromSide q m source (Classical.byContradiction
        (fun no => none ⟨q,m,no,.inr (.inl source)⟩))
      exact avoid (eq ▸ g) on

end MedicalHarness.Unified.LayerCosts.Strong
