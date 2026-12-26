import MedicalHarness.Global.Interpretation.Columns
import MedicalHarness.Global.Solver.Provenance

/-! 在给定规则表内归约分类推论。新增方向可以依赖基础规则的后件，也可以相互
    依赖。只收录有有限推导的分类判断，不从规则环本身取得事实。 -/
namespace MedicalHarness.Global.Interpretation.LabelClosure
open MedicalHarness.Global.Joint

variable {A : Type}

def joined (R L : Law A → Prop) (r : Law A) := R r ∨ L r

/-- 新规则可以有带符号的结论，但不另加空后件。 -/
def productive (L : Law A → Prop) := ∀ r, L r → r.gives ≠ none

def expanded (R L : Law A → Prop) (s : A → Prop) (a : A) :=
  s a ∨ ∃ r, L r ∧ r.gives = some a ∧ contains (Derived (joined R L) s) r.needs

variable {R L : Law A → Prop} {s t m : A → Prop} {a : A}

theorem expand_sound (h : expanded R L s a) : Derived (joined R L) s a := by
  rcases h with h|⟨r,k,e,p⟩
  · exact .input a h
  · exact .step r a (.inr k) e p

theorem to_base (h : Derived (joined R L) s a) : Derived R (expanded R L s) a := by
  induction h with
  | input x h => exact .input x (.inl h)
  | step r x active e p ih =>
    rcases active with k|k
    · exact .step r x k e ih
    · exact .input x (.inr ⟨r,k,e,p⟩)

theorem from_base (h : Derived R (expanded R L s) a) : Derived (joined R L) s a := by
  induction h with
  | input _ h => exact expand_sound h
  | step r x k e _ ih => exact .step r x (.inl k) e ih

theorem closure (R L : Law A → Prop) (s : A → Prop) :
    Derived (joined R L) s = Derived R (expanded R L s) :=
  funext fun _ => propext ⟨to_base,from_base⟩

/-- 反推拒绝条件时，新增规则本身必须不含拒绝项。 -/
theorem safe_iff (R : Law A → Prop) (ok : productive L) (s : A → Prop) :
    Safe (joined R L) s ↔ Safe R (expanded R L s) := by
  unfold Safe
  rw [closure]
  exact ⟨fun h r k => h r (.inl k),
    fun h r k e => k.elim (fun p => h r p e) (fun p => (ok r p e).elim)⟩

/-- 任意模型可能比最小闭包多出判断，故须对新规则另做回代。 -/
theorem fits_iff (R L : Law A → Prop) (s m : A → Prop) :
    fits (joined R L) s m ↔ fits R (expanded R L s) m ∧ ∀ r, L r → obey m r := by
  constructor
  · intro h
    exact ⟨⟨fun _ k => least h (expand_sound k),fun _ k => h.2 _ (.inl k)⟩,
      fun _ k => h.2 _ (.inr k)⟩
  · rintro ⟨⟨g,h⟩,k⟩
    exact ⟨fun a p => g a (.inl p),fun r t => t.elim (h r) (k r)⟩

theorem possible_iff (R : Law A → Prop) (ok : productive L) (s : A → Prop) :
    Possible (fits (joined R L) s) ↔ Possible (fits R (expanded R L s)) := by
  rw [joint_iff,joint_iff,safe_iff R ok]

/-- 基础模型给出可满足性后，可取其内含的最小闭包作为整表见证。
    不能把任意给出的那份模型直接当成已满足所有新规则。 -/
theorem lift_witness (ok : productive L) (w : fits R (expanded R L s) m) :
    fits (joined R L) s (Derived R (expanded R L s)) ∧
      Within (Derived R (expanded R L s)) m := by
  have safe := (safe_iff R ok s).mpr ((joint_iff _ _).mp ⟨m,w⟩)
  exact ⟨closure R L s ▸ canonical safe,fun _ h => least w h⟩

/-- 仅对单个有符号判断的必然性作归约。两边都要求存在模型。 -/
theorem forced_iff (R : Law A → Prop) (ok : productive L) (s : A → Prop) (a : A) :
    Forced (fits (joined R L) s) (fun v => v a) ↔
    Forced (fits R (expanded R L s)) (fun v => v a) := by
  by_cases live : Safe (joined R L) s
  · rw [forced_iff_derived live,forced_iff_derived ((safe_iff R ok s).mp live),closure]
  · exact ⟨fun h => (live ((joint_iff _ _).mp h.1)).elim,
           fun h => (live ((joint_iff _ _).mp ((possible_iff R ok s).mpr h.1))).elim⟩

def Bad (rules : Law A → Prop) (given : A → Prop) := ¬Possible (fits rules given)

/-- 只用基础核的反证，无需假设新增项全有后件。 -/
theorem lift_conflict (h : Bad R (expanded R L s)) : Bad (joined R L) s :=
  fun ⟨m,k⟩ => h ⟨m,((fits_iff _ _ _ _).mp k).1⟩

theorem conflict_iff (R : Law A → Prop) (ok : productive L) (s : A → Prop) :
    Bad (joined R L) s ↔ Bad R (expanded R L s) :=
  not_congr (possible_iff R ok s)

/-- 正负一致性作为基础核的显式拒绝律。扩展输入即使越出原合法域，
    原输入中的明否和分类推导也足以给出整表冲突。 -/
theorem opposite {R L : Law Int → Prop} {s : Int → Prop} {a : Int}
    (given : s (-a)) (derived : Derived (joined (augment R) L) s a) :
    Bad (joined (augment R) L) s := by
  rintro ⟨v,h⟩
  have base : fits (augment R) s v := ⟨h.1,fun r k => h.2 r (.inl k)⟩
  exact ((signed_iff _ _ _).mp base).2 a (least h derived) (h.1 _ given)

theorem expanded_opposite {R L : Law Int → Prop} {s : Int → Prop} {a : Int}
    (negative : s (-a)) (label : expanded (augment R) L s a) :
    Bad (joined (augment R) L) s :=
  opposite negative (expand_sound label)

/-- 已核冲突族须先证明在其声明域内准确。新增标签均可作外给项、且扩展输入
    不越域时，直接用原冲突族检查扩展输入。 -/
theorem covered_iff {cores : (A → Prop) → Prop} (ok : productive L)
    {domain : (A → Prop) → Prop}
    (exactly : ∀ u, domain u → (Bad R u ↔ Covered cores u))
    (legal : domain (expanded R L s)) :
    Bad (joined R L) s ↔ Covered cores (expanded R L s) :=
  (conflict_iff R ok s).trans (exactly _ legal)

/-- 若扩展后唯一可能的越域原因是新增判断与原输入明否相撞，则这类反证
    与合法扩展上的原核反证合起来恰好覆盖全部冲突。 -/
theorem signed_cover_iff {R L : Law Int → Prop} {s : Int → Prop}
    {domain cores : (Int → Prop) → Prop} (ok : productive L)
    (exactly : ∀ u, domain u → (Bad (augment R) u ↔ Covered cores u))
    (range : domain (expanded (augment R) L s) ∨
      ∃ a, s (-a) ∧ expanded (augment R) L s a) :
    Bad (joined (augment R) L) s ↔
      (∃ a, s (-a) ∧ expanded (augment R) L s a) ∨
      (domain (expanded (augment R) L s) ∧ Covered cores (expanded (augment R) L s)) := by
  constructor
  · intro h
    rcases range with legal|clash
    · exact .inr ⟨legal,(covered_iff ok exactly legal).mp h⟩
    · exact .inl clash
  · rintro (⟨_,n,p⟩|⟨legal,h⟩)
    · exact expanded_opposite n p
    · exact (covered_iff ok exactly legal).mpr h

/-- 每次撤去一个原始输入，重新计算分类。若某个标签还有其他支持，仍可出现。 -/
def erase (s : A → Prop) (a : A) (x : A) := s x ∧ x ≠ a

theorem minimal_iff (R : Law A → Prop) (ok : productive L) (s : A → Prop) :
    MinimalBad (Bad (joined R L)) s ↔
      Bad R (expanded R L s) ∧
      ∀ a, s a → Possible (fits R (expanded R L (erase s a))) := by
  change (Bad (joined R L) s ∧ ∀ a, s a → ¬Bad (joined R L) (erase s a)) ↔ _
  simp only [Bad,possible_iff R ok,Classical.not_not]

theorem monotone (rules : Law A → Prop) (s t : A → Prop) (incl : Within s t) :
    Bad rules s → Bad rules t :=
  fun h ⟨v,k⟩ => h ⟨v,fun a p => k.1 a (incl a p),k.2⟩

/-- 一条有限前件的推导只需各个前件的有穷支持之并。 -/
theorem finite_needs (xs : List A)
    (h : ∀ a ∈ xs, ∃ ys : List A, Within (· ∈ ys) s ∧ Derived R (· ∈ ys) a) :
    ∃ ys : List A, Within (· ∈ ys) s ∧ contains (Derived R (· ∈ ys)) xs := by
  induction xs with
  | nil => exact ⟨[],by simp [Within],by simp [contains]⟩
  | cons x xs ih =>
    obtain ⟨u,hu,px⟩ := h x (by simp)
    obtain ⟨v,hv,rest⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨u ++ v,fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a),?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|k
    · exact forward_mono (fun _ p => List.mem_append.mpr (.inl p)) px
    · exact forward_mono (fun _ p => List.mem_append.mpr (.inr p)) (rest a k)

theorem finite_support (h : Derived R s a) :
    ∃ xs : List A, Within (· ∈ xs) s ∧ Derived R (· ∈ xs) a := by
  induction h with
  | input x k => exact ⟨[x],by simpa [Within] using k,.input x (by simp)⟩
  | step r x hr e _ ih =>
    obtain ⟨ys,h,p⟩ := finite_needs r.needs ih
    exact ⟨ys,h,.step r x hr e p⟩

/-- 有限表中反复删去一个仍保持失败的输入，所得支持按包含极小。 -/
theorem shrink (bad : (A → Prop) → Prop) (xs : List A) (h : bad (· ∈ xs)) :
    ∃ ys : List A, Within (· ∈ ys) (· ∈ xs) ∧ MinimalBad bad (· ∈ ys) := by
  classical
  by_cases done : MinimalBad bad (· ∈ xs)
  · exact ⟨xs,fun _ k => k,done⟩
  have ex : ∃ a ∈ xs, bad (erase (· ∈ xs) a) :=
    Classical.byContradiction fun no => done ⟨h,fun a ha k => no ⟨a,ha,k⟩⟩
  obtain ⟨a,ha,k⟩ := ex
  let ys := xs.filter fun b => decide (b ≠ a)
  have eq : (· ∈ ys) = erase (· ∈ xs) a := by
    funext b
    simp [ys,erase]
  have shorter : ys.length < xs.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a,ha,by simp⟩
  obtain ⟨zs,hz,mz⟩ := shrink bad ys (eq.symm ▸ k)
  exact ⟨zs,fun b hb => (List.mem_filter.mp (hz b hb)).1,mz⟩
termination_by xs.length

/-- 即使原输入域无限，联合表里每个拒绝也有一个有限极小输入组。 -/
theorem finite_core_iff (R : Law A → Prop) (s : A → Prop) :
    Bad R s ↔ ∃ xs : List A, Within (· ∈ xs) s ∧ MinimalBad (Bad R) (· ∈ xs) := by
  constructor
  · intro h
    have ex : ∃ r, R r ∧ r.gives = none ∧ contains (Derived R s) r.needs :=
      Classical.byContradiction fun no => h ((joint_iff _ _).mpr
        fun r k e p => no ⟨r,k,e,p⟩)
    obtain ⟨r,hr,e,p⟩ := ex
    obtain ⟨xs,sub,k⟩ := finite_needs r.needs (fun a ha => finite_support (p a ha))
    have bad : Bad R (· ∈ xs) := fun w => (joint_iff _ _).mp w r hr e k
    obtain ⟨ys,i,mn⟩ := shrink (Bad R) xs bad
    exact ⟨ys,fun a ha => sub a (i a ha),mn⟩
  · exact fun ⟨xs,sub,k⟩ => monotone _ _ _ sub k.1

/-- 在对删项封闭的域内，核验过的冲突族覆盖所有输入，当且仅当它包含
    每个有限极小冲突。只验证列出的冲突本身还不足以推出覆盖。 -/
theorem all_inputs_iff (R : Law A → Prop) (domain cores : (A → Prop) → Prop)
    (down : ∀ u v, domain v → Within u v → domain u)
    (sound : ∀ c, cores c → Bad R c) :
    (∀ s, domain s → (Bad R s ↔ Covered cores s)) ↔
    (∀ xs : List A, domain (· ∈ xs) → MinimalBad (Bad R) (· ∈ xs) → cores (· ∈ xs)) := by
  constructor
  · intro cover xs legal h
    obtain ⟨c,k,sub⟩ := (cover _ legal).mp h.1
    have rev := ((Joint.minimal_iff (monotone R) _).mp h).2 c sub (sound c k)
    have eq : c = (· ∈ xs) := funext fun a => propext ⟨sub a,rev a⟩
    exact eq ▸ k
  · intro all u ok
    constructor
    · intro bad
      obtain ⟨xs,h,k⟩ := (finite_core_iff _ _).mp bad
      exact ⟨_,all xs (down _ _ ok h) k,h⟩
    · exact fun ⟨c,k,sub⟩ => monotone _ _ _ sub (sound _ k)

/-- 对所有允许输入直接复用原表，恰好要求每个扩展后命中原核的输入
    在原始坐标上已被候选族覆盖。反向只需核实候选族中的每一项都确实冲突。 -/
theorem extensions_iff (R : Law A → Prop) (ok : productive L)
    (domain old kept : (A → Prop) → Prop)
    (certified : ∀ u, domain u → (Bad R (expanded R L u) ↔ Covered old (expanded R L u)))
    (sound : ∀ c, kept c → Bad (joined R L) c) :
    (∀ u, domain u → (Bad (joined R L) u ↔ Covered kept u)) ↔
      ∀ u, domain u → Covered old (expanded R L u) → Covered kept u := by
  constructor
  · intro all u legal hit
    exact (all u legal).mp (lift_conflict ((certified u legal).mpr hit))
  · intro all u legal
    exact ⟨fun bad => all u legal ((certified u legal).mp ((conflict_iff R ok u).mp bad)),
      fun ⟨c,k,sub⟩ => monotone _ _ _ sub (sound c k)⟩

/-! 接到已验的来源开关表。每个开关可控制多条基础律、分类律或零前件观察。
    删项只撤去该开关提供的依据，不删其他开关也提供的同一规则。 -/

open MedicalHarness.Global.Solver

abbrev Selection := Int → Prop

def presents (d : Provenance.Menu) (g : Selection) (R L : Law Int → Prop) (s : Selection) :=
  ∀ r, (∃ k, g k ∧ r ∈ d.laws k) ↔ joined R L r ∨ ∃ a, s a ∧ r = ⟨[],some a⟩

theorem selected_iff {d : Provenance.Menu} {g s m : Selection} {R L : Law Int → Prop}
    (receipt : presents d g R L s) :
    Provenance.Valid d g m ↔ fits (joined (augment R) L) s m := by
  have eq : joined (augment R) L = augment (joined R L) := by
    funext r
    simp only [joined,augment,or_assoc,or_left_comm,or_comm]
  rw [eq,signed_iff,Provenance.grouped_iff d g m s (joined R L) receipt,and_comm]

theorem selected_bad_iff {d : Provenance.Menu} {g s : Selection} {R L : Law Int → Prop}
    (receipt : presents d g R L s) (ok : productive L) :
    Provenance.Bad d g ↔ Bad (augment R) (expanded (augment R) L s) := by
  rw [← conflict_iff (augment R) ok s]
  simp only [Provenance.Bad,Bad,Possible,selected_iff receipt]

/-- 不要求事先枚举真子集。只需核验本组以及逐一撤去来源开关或观察开关后的
    规则分解。单调性来自实际开关表，不要求分解算法本身按包含关系单调。 -/
theorem switch_minimal_iff (d : Provenance.Menu) (g : Selection)
    (R L : Selection → Law Int → Prop) (s : Selection → Selection)
    (checked : ∀ w, w = g ∨ (∃ k, g k ∧ w = erase g k) →
      presents d w (R w) (L w) (s w) ∧ productive (L w)) :
    let core := fun w => fits (augment (R w)) (expanded (augment (R w)) (L w) (s w))
    (Provenance.Bad d g ∧ ∀ w, Within w g → Provenance.Bad d w → Within g w) ↔
      ¬Possible (core g) ∧ ∀ k, g k → Possible (core (erase g k)) := by
  intro core
  rw [← Joint.minimal_iff (Provenance.monotone d)]
  have test (w : Selection) (h : w = g ∨ (∃ k, g k ∧ w = erase g k)) :
      Provenance.Bad d w ↔ ¬Possible (core w) :=
    selected_bad_iff (checked w h).1 (checked w h).2
  refine and_congr (test g (.inl rfl)) (forall_congr' fun k => forall_congr' fun hk => ?_)
  exact (not_congr (test (erase g k) (.inr ⟨k,hk,rfl⟩))).trans Classical.not_not

/-- 惰性撤项回放只要得到了原开关表的冲突和每次撤项后的完整模型，
    即可判按包含极小。此式也给出必要性，模型可逐项求得，不要求共用撤项赋值。 -/
theorem deletion_iff (d : Provenance.Menu) (g : Selection) :
    (Provenance.Bad d g ∧ ∀ w, Within w g → Provenance.Bad d w → Within g w) ↔
      Provenance.Bad d g ∧ ∀ k, g k → Possible (Provenance.Valid d (erase g k)) := by
  rw [← Joint.minimal_iff (Provenance.monotone d)]
  unfold erase
  simp only [MinimalBad,Provenance.Bad,Possible,Classical.not_not]

end MedicalHarness.Global.Interpretation.LabelClosure
