import MedicalHarness.Unified.LayerCosts.Cases.LinkNine

/-! 三路比较在同一候选中使用的范围。强项只相对于背景 2503、26891。 -/
namespace MedicalHarness.Unified.LayerCosts.Triple
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Link

def ma : Terms := [3289,16562,35863]
def mb : Terms := [2503,3289,16562,26891,34667,35713,35863]
def mc : Terms := [2503,26891,33716,34667,35713]
def d : Terms := [2503,26891]

def showA : Arm := ⟨ma,ma,[some 16562,some 35863],[],[],[]⟩
def showB : Arm := ⟨mb,mb,[some 16562,some 26891,some 34667,some 35713,some 35863],[],[],[]⟩
def showC : Arm := ⟨mc,mc,[some 34667,some 35713],[],[],[]⟩
def hiddenArm (xs : Terms) : Arm := ⟨xs,xs,[none],[],[],[(d,[34667,35713])]⟩
def hideA := hiddenArm ma
def hideB := hiddenArm mb
def hideC := hiddenArm mc
def arms : List Arm := [showA,hideA,showB,hideB,showC,hideC]

variable {B : Type}
abbrev S (rs : List (Rule B)) (hidden : Val B → Prop) (z : Int ⊕ B) :=
  Strong.forces rs source hidden d 34667 35713 z

def On (rs : List (Rule B)) (xs : Terms) (t : Rule B) :=
  t ∈ rs ∧ contains (ext rs (val xs)) t.needs

def Reads (rs : List (Rule B)) (hidden : Val B → Prop) (t : Rule B) :=
  ∃ z ∈ t.needs, S rs hidden z

/-- 若三路所需的实际律均落在原有占位内，所能借用的位置受如下限制。
    乙、丙只在首次给 34667 前追查强隐项，所以不纳入读 34667 的位置。 -/
structure Cover (rs : List (Rule B)) (hidden : Val B → Prop) (m : M409.Assignment rs) : Prop where
  a : ∀ t, On rs ma t → Reads rs hidden t → Strong.goal 16562 35863 t →
    t=m.pick 38432 ∨ t=m.pick 25933
  c : ∀ t, On rs mc t → Reads rs hidden t → Strong.goal 34667 35713 t →
    t=m.pick 25168 ∨ t=m.pick 25169 ∨ t=m.pick 25170
  bc : ∀ t, On rs mb t → t.gives=some (.inl 34667) → Sum.inl 34667 ∉ t.needs → t=m.pick 25168
  bz : ∀ t, On rs mb t → Sum.inl 34667 ∉ t.needs → ∀ z,
    t.gives=some (.inr z) → S rs hidden (.inr z) → t=m.pick 38432 ∨ t=m.pick 25169
  cz : ∀ t, On rs mc t → Sum.inl 34667 ∉ t.needs → ∀ z,
    t.gives=some (.inr z) → S rs hidden (.inr z) → t=m.pick 25169 ∨ t=m.pick 25170

end MedicalHarness.Unified.LayerCosts.Triple

/-! 三路在同一份余表上的模型、入口的强制性和撤去入口后的反模型。 -/
namespace MedicalHarness.Unified.LayerCosts.Triple
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Link

local instance (xs : Terms) (x : Int) : Decidable (val xs x) :=
  inferInstanceAs (Decidable (x ∈ xs))

theorem down : ∀ s t, Replay.consistent t → sub s t → Replay.consistent s :=
  fun _ _ good le x h n => good x (le _ h) (le _ n)

theorem modelA : source (val ma) := fast_ok (by decide +kernel)
theorem modelB : source (val mb) := fast_ok (by decide +kernel)
theorem modelC : source (val mc) := fast_ok (by decide +kernel)
theorem singleton16562 : source (val [16562]) := fast_ok (by decide +kernel)
theorem singleton35863 : source (val [35863]) := fast_ok (by decide +kernel)

/-- 三次正推都只需原表中的直接律。对每个非输入成员实查后件和全部前件。 -/
private def covered (xs ys : Terms) : Bool :=
  ys.all fun y => xs.contains y || laws.any fun r => r.gives == some y && subset r.needs xs

private theorem covered_ok {xs ys : Terms} (h : covered xs ys)
    {v : Val Int} (ok : source v) (given : contains v xs) : contains v ys := by
  intro y hy
  have how := List.all_eq_true.mp h y hy
  simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,subset,List.all_eq_true] at how
  rcases how with old | ⟨r,hr,out,all⟩
  · exact given _ old
  obtain ⟨a,eq,hv⟩ := ok.2 r hr (fun x hx => given _ (all x hx))
  exact Option.some.inj (eq.symm.trans out) ▸ hv

theorem leastA {u : Val Int} (ok : source u) (a : u 3289) : contains u ma :=
  covered_ok (xs := [3289]) (by decide +kernel) ok (by simpa [contains] using a)

theorem leastB {u : Val Int} (ok : source u) (p : u 2503) (a : u 3289) : contains u mb :=
  covered_ok (xs := [2503,3289]) (by decide +kernel) ok (by simp [contains,p,a])

theorem leastC {u : Val Int} (ok : source u) (base : contains u d) (a : u 33716) :
    contains u mc :=
  covered_ok (xs := 33716 :: d) (by decide +kernel) ok
    (fun _ hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ a) (base _))

private theorem left : source (val (34667 :: d)) := fast_ok (by decide +kernel)
private theorem right : source (val (35713 :: d)) := fast_ok (by decide +kernel)

theorem rowA : Strong.Row source [] 3289 16562 35863 (val ma) := by
  refine ⟨modelA,by simp [contains],by decide,?_,?_,?_⟩
  · intro u ok _ h
    exact ⟨leastA ok h _ (by decide),leastA ok h _ (by decide)⟩
  · exact ⟨_,singleton16562,by simp [contains],by decide,by decide⟩
  · exact ⟨_,singleton35863,by simp [contains],by decide,by decide⟩

theorem rowB : Strong.Row source [2503] 3289 34667 35713 (val mb) := by
  refine ⟨modelB,by simp [contains,val,mb],by decide,?_,?_,?_⟩
  · intro u ok b h
    have all := leastB ok (b _ List.mem_cons_self) h
    exact ⟨all _ (by decide),all _ (by decide)⟩
  · exact ⟨_,left,by simp [contains,val,d],by decide,by decide⟩
  · exact ⟨_,right,by simp [contains,val,d],by decide,by decide⟩

theorem rowC : Strong.Row source d 33716 34667 35713 (val mc) := by
  refine ⟨modelC,by simp [contains,val,d,mc],by decide,?_,?_,?_⟩
  · intro u ok b h
    exact ⟨leastC ok b h _ (by decide),leastC ok b h _ (by decide)⟩
  · exact ⟨_,left,fun _ hx => List.mem_cons_of_mem _ hx,by decide,by decide⟩
  · exact ⟨_,right,fun _ hx => List.mem_cons_of_mem _ hx,by decide,by decide⟩

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}

theorem strong3289 : S rs hidden (.inl 3289) :=
  fun u _ ok base _ _ => rowB.force u ok (fun x hx => base x (List.mem_cons.mpr
    (.inl (List.mem_singleton.mp hx))))

theorem strong33716 : S rs hidden (.inl 33716) :=
  fun u _ ok base _ _ => rowC.force u ok base

private theorem counter (e : Exact rs source Replay.consistent hidden) {x : Int} {u : Val Int}
    (ok : source u) (base : contains u d) (present : u x) (miss : ¬(u 34667 ∧ u 35713)) :
    ¬ S rs hidden (.inl x) := by
  obtain ⟨_,w,leg,m⟩ := (e.iff u).mp ok
  exact fun strong => miss (strong u w ok base leg m present)

private theorem weak (e : Exact rs source Replay.consistent hidden) {x : Int}
    (present : x ∈ ([2503,26891,16562,35863,34667] : Terms)) : ¬ S rs hidden (.inl x) :=
  counter (u := val [2503,26891,16562,35863,34667]) e (fast_ok (by decide +kernel))
    (by simp [contains,val,d]) present (by decide)

theorem weak2503 (e : Exact rs source Replay.consistent hidden) : ¬ S rs hidden (.inl 2503) :=
  weak e (by decide)
theorem weak26891 (e : Exact rs source Replay.consistent hidden) : ¬ S rs hidden (.inl 26891) :=
  weak e (by decide)
theorem weak16562 (e : Exact rs source Replay.consistent hidden) : ¬ S rs hidden (.inl 16562) :=
  weak e (by decide)
theorem weak35863 (e : Exact rs source Replay.consistent hidden) : ¬ S rs hidden (.inl 35863) :=
  weak e (by decide)
theorem weak34667 (e : Exact rs source Replay.consistent hidden) : ¬ S rs hidden (.inl 34667) :=
  weak e (by decide)
theorem weak35713 (e : Exact rs source Replay.consistent hidden) : ¬ S rs hidden (.inl 35713) :=
  counter e right (fun _ hx => List.mem_cons_of_mem _ hx) (by decide) (by decide)

end MedicalHarness.Unified.LayerCosts.Triple

/-! 单个入口的正推只有两个新显项时，只比较产生这两个显项或隐项的律。
    已给定的背景不会因同一项再次被推出而计作新出口。 -/
namespace MedicalHarness.Unified.LayerCosts.Strong
open Global Global.Joint Irredundance Irredundance.Factor SupportPath
open scoped Classical

variable {A B : Type} {old visible : Val A → Prop} {hidden : Val B → Prop}
  {rs : List (Clause A B)} {d : List A} {a h k : A} {v : Val A}
  (down : ∀ s t, visible t → sub s t → visible s)
  (e : Exact rs old visible hidden) (row : Row old d a h k v)
  (only : ∀ x, v x → x ∈ a :: d ∨ x = h ∨ x = k)
include down e row only

/-- 在缺一结论的模型中，屏蔽含入口的一组强项后，至少有一步必须跨出这组项，
    且该步产生的后件在这份模型中缺失。 -/
private theorem new_exit (mask : Val (A ⊕ B)) (src : mask (.inl a))
    (strong : sub mask (forces rs old hidden d h k)) {u : Val A} {w : Val B}
    (base : contains u d) (sat : Models rs u w) (miss : ¬(u h ∧ u k)) :
    ∃ r ∈ rs, contains (ext rs v) r.needs ∧ goal h k r ∧
      (∃ y ∈ r.needs, mask y) ∧ ∃ z, r.gives = some z ∧ ¬mask z ∧ ¬Sum.elim u w z := by
  obtain ⟨l,r,le⟩ := closed e row down
  have weak {x y} (test : ∃ m, old m ∧ contains m d ∧ m x ∧ ¬m y)
      (yes : ∀ m : Val A, m h ∧ m k → m y) : ¬mask (.inl x) := by
    obtain ⟨m,ok,b,on,off⟩ := test
    obtain ⟨_,w',leg,sat'⟩ := (e.iff m).mp ok
    exact fun p => off (yes m (strong _ p m w' ok b leg sat' on))
  apply Classical.byContradiction
  intro none
  have supply : ∀ t ∈ rs, contains (Denial.closure rs (a :: d)) t.needs →
      (∃ y ∈ t.needs, mask y) → ∀ z, t.gives = some z → ¬mask z → Sum.elim u w z := by
    intro t m use read z out nz
    apply Classical.byContradiction
    intro lost
    refine none ⟨t,m,fun x hx => le _ (use x hx),?_,read,z,out,nz,lost⟩
    cases z with
    | inr b => exact .inr (.inr ⟨b,out⟩)
    | inl x =>
      rcases only x (le _ (.step t _ m out use)) with bg|rfl|rfl
      · rcases List.mem_cons.mp bg with rfl|p
        · exact (nz src).elim
        · exact (lost (base x p)).elim
      · exact .inl out
      · exact .inr (.inl out)
  exact miss ⟨replay mask src base sat supply l (weak row.left (fun _ p => p.2)),
    replay mask src base sat supply r (weak row.right (fun _ p => p.1))⟩

/-- 只有一个可用位置能直接读入口并给出新项，则其后件单独足以强制两个结论。 -/
theorem unique_goal {r : Clause A B} {z : A ⊕ B} (out : r.gives = some z)
    (sole : ∀ t ∈ rs, contains (ext rs v) t.needs → goal h k t →
      Sum.inl a ∈ t.needs → t = r) : forces rs old hidden d h k z := by
  intro u w _ base _ sat on
  apply Classical.byContradiction
  intro miss
  obtain ⟨t,m,use,g,⟨_,hit,rfl⟩,y,f,_,lost⟩ :=
    new_exit down e row only (· = .inl a) rfl
      (by rintro _ rfl; exact fun u _ ok b _ _ => row.force u ok b) base sat miss
  rw [sole t m use g hit] at f
  exact lost (Option.some.inj (out.symm.trans f) ▸ on)

/-- 读强项而产生非强项的出口。 -/
def WeakExit (rs : List (Clause A B)) (old : Val A → Prop) (hidden : Val B → Prop)
    (d : List A) (h k : A) (v : Val A) (r : Clause A B) :=
  r ∈ rs ∧ contains (ext rs v) r.needs ∧ goal h k r ∧
    (∃ y ∈ r.needs, forces rs old hidden d h k y) ∧
    ∃ z, r.gives = some z ∧ ¬forces rs old hidden d h k z

/-- 先取缺一个结论的模型，再取第一步的非强后件成立但仍缺结论的模型。
    两份模型分别迫使一次出口，第二步的后件必与第一步不同。 -/
theorem two_weak_exits :
    ∃ r s, WeakExit rs old hidden d h k v r ∧ WeakExit rs old hidden d h k v s ∧
      r.gives ≠ s.gives := by
  let strong := forces rs old hidden d h k
  have src : strong (.inl a) := fun u _ ok b _ _ => row.force u ok b
  obtain ⟨u,ok,base,_,off⟩ := row.left
  obtain ⟨_,w,_,sat⟩ := (e.iff u).mp ok
  obtain ⟨r,m,use,g,read,x,out,nx,_⟩ :=
    new_exit down e row only strong src (fun _ => id) base sat (fun p => off p.2)
  have first : WeakExit rs old hidden d h k v r := ⟨m,use,g,read,x,out,nx⟩
  unfold strong forces at nx
  obtain ⟨u',miss⟩ := Classical.not_forall.mp nx
  obtain ⟨w',miss⟩ := Classical.not_forall.mp miss
  simp only [Classical.not_imp] at miss
  obtain ⟨_,base',_,sat',on,lost⟩ := miss
  obtain ⟨s,n,fire,goal,hit,y,f,ny,gap⟩ :=
    new_exit down e row only strong src (fun _ => id) base' sat' lost
  exact ⟨r,s,first,⟨n,fire,goal,hit,y,f,ny⟩,
    fun eq => gap (Option.some.inj (out.symm.trans (eq.trans f)) ▸ on)⟩

end MedicalHarness.Unified.LayerCosts.Strong

/-! 甲路从 3289 出发，分别得到 16562、35863。若 38432 给强项，
    每个读强项而给非强项的步骤都只给 35863。沿推导重放其余步骤，
    会在单项 35863 的模型上得到缺失的 16562。 -/
namespace MedicalHarness.Unified.LayerCosts.Triple
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite Link

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}

/-- 25933 的试验仅补显出口，未指定撤项，故不能选择给隐项的律。 -/
private theorem exit25933 (m : M409.Assignment rs) {x : Int ⊕ B}
    (g : (m.pick 25933).gives = some x) : x = .inl 35863 := by
  have h := (m.paid 25933 (by decide +kernel)).pays.1.2
  rw [g] at h
  cases x with
  | inl y => exact congrArg Sum.inl (h.2.1 35863 rfl).symm
  | inr y =>
    obtain ⟨_,⟨ne,_⟩,_⟩ := h
    exact (ne rfl).elim

/-- 用甲路实际模型核对显后件，排除重复给出 3289 的步骤。 -/
private theorem replayGoal (e : Exact rs source Replay.consistent hidden)
    {t : Rule B} (on : On rs ma t) {x : Int ⊕ B}
    (g : t.gives = some x) (weak : ¬S rs hidden x) : Strong.goal 16562 35863 t := by
  cases x with
  | inr z => exact .inr (.inr ⟨z,g⟩)
  | inl i =>
    obtain ⟨a,out,v⟩ := e.model modelA t on.1 on.2
    rw [Option.some.inj (out.symm.trans g)] at v
    change i ∈ ma at v
    simp only [ma,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl
    · exact (weak strong3289).elim
    · exact .inl g
    · exact .inr (.inl g)

/-- 在单项的任意合格扩充中重放甲路的所有非强项。
    闭包的前件按实际推导给出，不要求隐项有唯一产生律。 -/
private theorem replay35863 (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) (c : Cover rs hidden m)
    (bound : sub (Denial.closure rs [3289]) (ext rs (val ma)))
    {z : Int ⊕ B} (out : (m.pick 38432).gives = some z) (strong : S rs hidden z)
    {w : Val B} (sat : Models rs (val [35863]) w)
    {x : Int ⊕ B} (reach : Denial.closure rs [3289] x) (weak : ¬S rs hidden x) :
    Sum.elim (val [35863]) w x := by
  apply Strong.replay (d:=[]) (S rs hidden) strong3289 (by simp [contains]) sat _ reach weak
  intro t mt body reads y gy no
  have on : On rs ma t := ⟨mt,fun b h => bound b (body b h)⟩
  rcases c.a t on reads (replayGoal e on gy no) with rfl|rfl
  · exact (no (Option.some.inj (out.symm.trans gy) ▸ strong)).elim
  · rw [exit25933 m gy]
    exact List.mem_singleton_self _


/-- 若三路均在旧位置内付费，38432 的后件无论显隐均非强。 -/
theorem weak38432 (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) (c : Cover rs hidden m)
    {z : Int ⊕ B} (g : (m.pick 38432).gives = some z) : ¬S rs hidden z := by
  intro strong
  obtain ⟨_,w,_,sat⟩ := (e.iff _).mp singleton35863
  obtain ⟨reach,_,bound⟩ := Strong.closed e rowA down
  have bad : val [35863] 16562 :=
    replay35863 e m c bound g strong sat reach (weak16562 e)
  exact (by decide : (16562 : Int) ∉ [35863]) bad

theorem noA (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) (c : Cover rs hidden m) :
    ∀ z : B, (m.pick 38432).gives = some (.inr z) → ¬ S rs hidden (.inr z) :=
  fun _ g => weak38432 e m c g

end MedicalHarness.Unified.LayerCosts.Triple

/-! 丙路。只有 25170 可以直接读 33716 来产生新项。
    两个非强出口因此只能由 25168 和 25169 分担。 -/
namespace MedicalHarness.Unified.LayerCosts.Triple
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Link
open scoped Classical

private theorem cShape : ∀ x, val mc x → x ∈ 33716 :: d ∨ x = 34667 ∨ x = 35713 := by
  change ∀ x ∈ mc, _
  decide

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}
  (e : Exact rs source Replay.consistent hidden)
  (m : M409.Assignment rs) (c : Cover rs hidden m)

private theorem excluded (i : Nat) (mem : i ∈ M409.ids) (no : 33716 ∉ (M409.row i).w) :
    Sum.inl 33716 ∉ (m.pick i).needs :=
  fun hit => no ((m.paid i mem).pays.1.1 33716 hit)

include e c

/-- 25170 本身可在补回点启动。若给出显后件，只能是 34667，
    但单给 34667 的反模型排除了这个可能。 -/
theorem strong_entry :
    ∃ z : B, (m.pick 25170).gives = some (.inr z) ∧ S rs hidden (.inr z) := by
  have p := m.paid 25170 (by decide +kernel)
  have fix : (M409.row 25170).probe.insert = some 34667 := by rfl
  obtain ⟨y,out,_,_⟩ := (Scope.of_probe p.good fix p.mem p.pays e).output
  have force : S rs hidden y := by
    apply Strong.unique_goal down e rowC cShape out
    intro t mt body goal hit
    rcases c.c t ⟨mt,body⟩ ⟨_,hit,strong33716⟩ goal with rfl|rfl|eq
    · exact (excluded m 25168 (by decide +kernel) (by decide) hit).elim
    · exact (excluded m 25169 (by decide +kernel) (by decide) hit).elim
    · exact eq
  cases y with
  | inr z => exact ⟨z,out,force⟩
  | inl x =>
    have shape := p.pays.1.2
    rw [out] at shape
    obtain rfl := shape.2.1 34667 fix
    exact (weak34667 e force).elim

private abbrev Exit (rs : List (Rule B)) (hidden : Val B → Prop) (r : Rule B) :=
  Strong.WeakExit rs source hidden d 34667 35713 (val mc) r

private theorem exits : Exit rs hidden (m.pick 25168) ∧ Exit rs hidden (m.pick 25169) := by
  obtain ⟨z,out,force⟩ := strong_entry e m c
  have pair {t : Rule B} (p : Exit rs hidden t) : t = m.pick 25168 ∨ t = m.pick 25169 := by
    obtain ⟨mt,body,goal,read,y,f,weak⟩ := p
    rcases c.c t ⟨mt,body⟩ read goal with a|b|q
    · exact .inl a
    · exact .inr b
    · rw [q] at f
      exact (weak (Option.some.inj (out.symm.trans f) ▸ force)).elim
  obtain ⟨r,s,a,b,diff⟩ := Strong.two_weak_exits down e rowC cShape
  rcases pair a with x|x <;> rcases pair b with y|y <;> subst r s
  · exact (diff rfl).elim
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩
  · exact (diff rfl).elim

/-- 25168 必读一个强隐项。25169 的后件若为隐项，它也不是强项。 -/
theorem start :
    (∃ z : B, S rs hidden (.inr z) ∧ Sum.inr z ∈ (m.pick 25168).needs) ∧
    (∀ z : B, (m.pick 25169).gives = some (.inr z) → ¬ S rs hidden (.inr z)) := by
  obtain ⟨first,second⟩ := exits e m c
  obtain ⟨_,on,_,⟨z,read,force⟩,_⟩ := first
  obtain ⟨_,_,_,_,y,out,weak⟩ := second
  refine ⟨?_,fun _ h => Option.some.inj (out.symm.trans h) ▸ weak⟩
  cases z with
  | inr z => exact ⟨z,force,read⟩
  | inl x =>
    have hit : x ∈ mc := on _ read
    simp only [mc,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl
    · exact (weak2503 e force).elim
    · exact (weak26891 e force).elim
    · exact (excluded m 25168 (by decide +kernel) (by decide) read).elim
    · exact (weak34667 e force).elim
    · exact (weak35713 e force).elim

end MedicalHarness.Unified.LayerCosts.Triple

/-! 在乙路第一次取得 34667 前，甲、丙两路已分别限制了两个可能的隐项来源。
    只在缺项点计算最小隐闭包，避免把补回 34667 后才会启动的律当作它的前提。 -/
namespace MedicalHarness.Unified.LayerCosts.Triple
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Link

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}

/-- 乙路给定 2503 和 3289。由原表强制性可知，完整行去掉 34667 恰成可补缺项点。 -/
theorem middle_gap (row : Strong.Row source [2503] 3289 34667 35713 (val mb)) :
    Section.Hole source Replay.consistent (erase (val mb) 34667) 34667 := by
  have back : put (erase (val mb) 34667) 34667 = val mb := by
    funext i
    apply propext
    constructor
    · rintro (h | rfl)
      · exact h.1
      · exact (by decide : (34667:Int) ∈ mb)
    intro h
    exact (Classical.em (i=34667)).elim Or.inr (fun ne => .inl ⟨h,ne⟩)
  refine ⟨?_,fun a on off => row.model.1 a on.1 off.1,back.symm ▸ row.model,
    fun h => h.2 rfl⟩
  intro ok
  have bg : contains (erase (val mb) 34667) [2503] := by
    intro a m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨by simp [val,mb],by decide⟩
  have left := (row.force _ ok bg ⟨by simp [val,mb],by decide⟩).1
  exact left.2 rfl

private theorem before {t : Rule B} (mem : t ∈ rs)
    (front : vis t (erase (val mb) 34667))
    (back : hid t (H rs (erase (val mb) 34667))) :
    On rs mb t ∧ Sum.inl 34667 ∉ t.needs := by
  have subrow : sub (erase (val mb) 34667) (val mb) := fun _ h => h.1
  exact ⟨⟨mem,body.mpr ⟨fun x m => subrow x (front x m),
    fun z m => h_mono rs subrow z (back z m)⟩⟩,fun hit => (front _ hit).2 rfl⟩

/-- 同一份候选的 25168 显出口若必须读强隐项，乙的缺项点须先取得那一项。
    展开其有限推导的末步，得到候选中的实际律，不能先读 34667。 -/
theorem middle (e : Exact rs source Replay.consistent hidden)
    (row : Strong.Row source [2503] 3289 34667 35713 (val mb))
    (m : M409.Assignment rs) (c : Cover rs hidden m) {z : B}
    (strong : S rs hidden (.inr z)) (read : Sum.inr z ∈ (m.pick 25168).needs) :
    (m.pick 38432).gives = some (.inr z) ∨ (m.pick 25169).gives = some (.inr z) := by
  obtain ⟨bad,legal,good,_⟩ := middle_gap row
  obtain ⟨t,mem,out,v,w⟩ := e.fire bad legal good
  obtain ⟨on,absent⟩ := before mem v w
  have eq := c.bc t on out absent
  subst t
  cases w z read with
  | step u b hu head front back =>
    obtain ⟨use,free⟩ := before hu front back
    rcases c.bz u use free _ head strong with rfl|rfl
    · exact .inl head
    exact .inr head

theorem conflict (e : Exact rs source Replay.consistent hidden)
    (row : Strong.Row source [2503] 3289 34667 35713 (val mb))
    (m : M409.Assignment rs) (c : Cover rs hidden m)
    (first : ∀ z : B, (m.pick 38432).gives = some (.inr z) → ¬S rs hidden (.inr z))
    (last : (∃ z : B, S rs hidden (.inr z) ∧ Sum.inr z ∈ (m.pick 25168).needs) ∧
      ∀ z : B, (m.pick 25169).gives = some (.inr z) → ¬S rs hidden (.inr z)) :
    False := by
  obtain ⟨⟨z,strength,need⟩,weak⟩ := last
  exact (middle e row m c strength need).elim
    (fun h => first z h strength) (fun h => weak z h strength)

/-- 用实表的三份原模型把各路合在一起。允许不同路选同一实际律，
    这里恰是利用其后件和全部前件在三路中保持相同。 -/
theorem impossible (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) : ¬Cover rs hidden m :=
  fun c => conflict e rowB m c (noA e m c) (start e m c)

/-- 若没有新位置便得到五项覆盖限制，则可从同一候选中抽出一条未计律，
    并保留它的实际付费范围，供后续计数排除重用。 -/
theorem outside (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) (kept : List (Rule B))
    (packed : (∀ t, ∀ a ∈ arms, Pays source rs a.range t → t ∈ kept) → Cover rs hidden m) :
    ∃ t ∈ rs, t ∉ kept ∧ ∃ a ∈ arms, Pays source rs a.range t := by
  apply Classical.byContradiction
  intro no
  apply impossible e m
  apply packed
  intro t a member claim
  exact Classical.byContradiction fun fresh => no ⟨t,claim.mem,fresh,a,member,claim⟩

end MedicalHarness.Unified.LayerCosts.Triple
