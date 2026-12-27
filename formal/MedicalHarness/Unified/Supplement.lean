import MedicalHarness.Unified.Elimination

/-! 保留本家整行，只添可见键。每个键已带原有肯否，未取不等于明否。
    本家和附加表的空后件都作拒绝。真析取保留为投影子句。 -/
namespace MedicalHarness.Unified.Supplement
open Global Global.Joint Projection

variable {A : Type}

structure Table (A : Type) where
  home : Law A → Prop
  added : Law A → Prop
  choices : System A

def Table.laws (t : Table A) (r : Law A) := t.home r ∨ t.added r

def Table.original (t : Table A) (v : A → Prop) :=
  (∀ r, t.home r → sat v (rule r)) ∧ models t.choices v

def Table.combined (t : Table A) (m : A → Prop) :=
  (∀ r, t.laws r → sat m (rule r)) ∧ models t.choices m

/-- 从新增单后件出发，沿本家任一前件传到后件。上界允许过大，
    但须避开所有真析取的前件。本家单位事实已在原行内。 -/
structure Bound (t : Table A) (reach : A → Prop) : Prop where
  seed : ∀ r a, t.added r → r.gives = some a → reach a
  step : ∀ r a, t.home r → r.gives = some a → ∀ x ∈ r.needs, reach x → reach a
  avoids : ∀ c, t.choices c → ∀ x, c x false → ¬reach x

variable {t : Table A} {v reach : A → Prop}

theorem origin (old : t.original v) (b : Bound t reach) {x : A}
    (h : Derived t.laws v x) : v x ∨ reach x := by
  induction h with
  | input _ y => exact .inl y
  | step r a hr head _ ih =>
    rcases hr with home | added
    · by_cases y : reach a
      · exact .inr y
      have prior : contains v r.needs := fun x hx =>
        (ih x hx).resolve_right (fun u => y (b.step r a home head x hx u))
      obtain ⟨z,hz,hv⟩ := (rule_iff v r).mp (old.1 r home) prior
      exact .inl (Option.some.inj (hz.symm.trans head) ▸ hv)
    · exact .inr (b.seed r a added head)

/-- 原来已有的正成员依然在。若原来靠某个前件未取而满足，闭包也不会补入此前件。
    成员和对应排除项的相斥另由拒绝律约束，须与其他拒绝一同检查。 -/
theorem preserve_choices (old : t.original v) (b : Bound t reach) :
    models t.choices (Derived t.laws v) := by
  intro c hc
  obtain ⟨x,k,hx,ok⟩ := old.2 c hc
  refine ⟨x,k,hx,?_,fun y => .input _ (ok.mpr y)⟩
  intro h
  cases k with
  | true => rfl
  | false => exact ok.mp ((origin old b h).resolve_right (b.avoids c hc x hx))

/-- 只计新增项，不重复抄录原行。 -/
def delta (v m : A → Prop) (x : A) := m x ∧ ¬v x

def feasible (target : Theory (A → Prop)) (v d : A → Prop) :=
  ∃ m, Within v m ∧ target m ∧ delta v m = d

def Least (f : Theory (A → Prop)) (d : A → Prop) :=
  f d ∧ ∀ e, f e → Within d e

def Minimal (f : Theory (A → Prop)) (d : A → Prop) :=
  f d ∧ ∀ e, f e → Within e d → Within d e

theorem unique_minimal {f : Theory (A → Prop)} {d : A → Prop}
    (h : Least f d) (e : A → Prop) : Minimal f e ↔ e = d := by
  constructor
  · intro m
    have sub := h.2 _ m.1
    exact funext fun x => propext ⟨m.2 _ h.1 sub x,sub x⟩
  · rintro rfl
    exact ⟨h.1,fun _ ok _ => h.2 _ ok⟩

/-- 只在保留原行的赋值上要求两表等价。固定身份等正向要求应先纳入原行或规则，
    不能把它们混入向下封闭的背景。 -/
theorem decision {side target : Theory (A → Prop)}
    (old : t.original v) (b : Bound t reach)
    (down : ∀ u w, Within u w → side w → side u)
    (spec : ∀ m, Within v m → (target m ↔ t.combined m ∧ side m)) :
    (Possible (feasible target v) ↔ Safe t.laws v ∧ side (Derived t.laws v)) ∧
    (Possible (feasible target v) → Least (feasible target v) (delta v (Derived t.laws v))) := by
  have fitsAll (m) (sub : Within v m) (ok : target m) : fits t.laws v m :=
    ⟨sub,fun r hr => (rule_iff m r).mp (((spec m sub).mp ok).1.1 r hr)⟩
  have necessary : Possible (feasible target v) → Safe t.laws v ∧ side (Derived t.laws v) := by
    rintro ⟨_,m,sub,ok,_⟩
    have fit := fitsAll m sub ok
    exact ⟨(joint_iff _ _).mp ⟨m,fit⟩,
      down _ m (fun _ => least fit) ((spec m sub).mp ok).2⟩
  have enough (h : Safe t.laws v ∧ side (Derived t.laws v)) :
      feasible target v (delta v (Derived t.laws v)) := by
    refine ⟨_,Derived.input,(spec _ Derived.input).mpr ⟨⟨?_,preserve_choices old b⟩,h.2⟩,rfl⟩
    exact fun r hr => (rule_iff _ r).mpr ((canonical h.1).2 r hr)
  refine ⟨⟨necessary,fun h => ⟨_,enough h⟩⟩,fun h => ⟨enough (necessary h),?_⟩⟩
  rintro _ ⟨m,sub,ok,rfl⟩ x ⟨got,new⟩
  exact ⟨least (fitsAll m sub ok) got,new⟩

/-- 直接接消元证书。可见行须限在分书词表内，方本和日次沿已有的相容性定理下传。
    只对可见补集给出唯一性，逆填整表所用的隐藏见证可以不同。 -/
def background (p : Elimination.Input) (m : Nat → Prop) :=
  Within m (fun x => x ∈ p.visible) ∧ Elimination.compatible p.groups (Elimination.visibleOnly p m)

def extendible (p : Elimination.Input) (m : Nat → Prop) :=
  Within m (fun x => x ∈ p.visible) ∧ Elimination.realizes p m

theorem projected {p : Elimination.Input} {c : Elimination.Certificate}
    {s : Table Nat} {u cone : Nat → Prop} (ok : Elimination.check p c = true)
    (old : s.original u) (b : Bound s cone)
    (split : ∀ m, Within u m →
      (models (Elimination.theory (Elimination.basis c)) m ↔ s.combined m)) :
    (Possible (feasible (extendible p) u) ↔ Safe s.laws u ∧ background p (Derived s.laws u)) ∧
    (Possible (feasible (extendible p) u) →
      Least (feasible (extendible p) u) (delta u (Derived s.laws u))) := by
  apply decision old b
  · rintro a w sub ⟨scope,h⟩
    exact ⟨fun x y => scope x (sub x y),
      Elimination.compatible_mono h (fun x _ y => ⟨y.1,sub x y.2⟩)⟩
  · intro m sub
    unfold extendible background
    rw [Elimination.certificate_iff ok,split m sub,and_left_comm]

private theorem count {xs ys : List A} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  have low := Elimination.cost_bound (xs := xs) (ys := ys) Eq (fun _ => 1) (fun _ => 1)
    (nd.imp (fun ne _ _ xy zy => ne (xy.trans zy.symm)))
    (fun x hx => ⟨x,sub hx,rfl⟩) (fun _ _ _ _ _ => Nat.le_refl _)
  simpa only [Elimination.count_ones] using low

/-- 闭包差集用无重复的有限表列出时，任何另一补集的项数都严格更大。 -/
theorem shortest {f : Theory (A → Prop)} {xs ys : List A} (nd : xs.Nodup)
    (h : Least f (· ∈ xs)) (other : f (· ∈ ys)) :
    xs.length ≤ ys.length ∧ (ys.length ≤ xs.length → (· ∈ ys) = (· ∈ xs)) := by
  have sub : xs ⊆ ys := fun {_} hx => h.2 _ other _ hx
  refine ⟨count nd sub,fun small => funext fun x => propext ⟨?_,fun hx => sub hx⟩⟩
  intro y
  apply Classical.byContradiction
  intro n
  have lt : (x :: xs).length ≤ ys.length :=
    count (List.nodup_cons.mpr ⟨n,nd⟩) (List.cons_subset.mpr ⟨y,sub⟩)
  exact Nat.not_succ_le_self _ (Nat.le_trans lt small)

end MedicalHarness.Unified.Supplement

/-! 保留同一原行时，是否有不同的包含极小补集。先验有解，再看所有解共同取有
    的可见行。无须枚举全部极小补集，也不要求所有模型两两取交后仍是模型。 -/
namespace MedicalHarness.Unified.Supplement
open Global Global.Joint Projection

variable {A : Type} {f target : Theory (A → Prop)} {v : A → Prop}

def Multiple (f : Theory (A → Prop)) :=
  ∃ d e, Minimal f d ∧ Minimal f e ∧ d ≠ e

def One (f : Theory (A → Prop)) :=
  ∃ d, Minimal f d ∧ ∀ e, Minimal f e → e = d

/-- 依次试能否避开某键。允许同时删多项，不能只检验删去一项后的原样赋值。 -/
private theorem reduce_on (xs : List A) {d : A → Prop} (ok : f d) :
    ∃ m, f m ∧ Within m d ∧ ∀ e, f e → Within e m → ∀ x ∈ xs, m x → e x := by
  induction xs generalizing d with
  | nil => exact ⟨d,ok,fun _ => id,by simp⟩
  | cons x xs ih =>
    obtain ⟨z,hz,sub,locked⟩ : ∃ z, f z ∧ Within z d ∧
        ∀ e, f e → Within e z → z x → e x := by
      by_cases drop : ∃ e, f e ∧ Within e d ∧ ¬e x
      · obtain ⟨e,h,s,n⟩ := drop
        exact ⟨e,h,s,fun _ _ _ y => False.elim (n y)⟩
      · exact ⟨d,ok,fun _ => id,fun e h s _ =>
          Classical.byContradiction fun n => drop ⟨e,h,s,n⟩⟩
    obtain ⟨m,h,mz,rest⟩ := ih hz
    refine ⟨m,h,fun a y => sub a (mz a y),?_⟩
    intro e he em a ha y
    rcases List.mem_cons.mp ha with rfl | k
    · exact locked e he (fun i u => mz i (em i u)) (mz _ y)
    · exact rest e he em a k y

theorem minimal_below {xs : List A} {d : A → Prop}
    (ok : f d) (scope : Within d (· ∈ xs)) : ∃ m, Minimal f m ∧ Within m d := by
  obtain ⟨m,h,sub,k⟩ := reduce_on xs ok
  exact ⟨m,⟨h,fun e he em x y => k e he em x (scope x (sub x y)) y⟩,sub⟩

/-- 在每份可行补集自身有限的条件下，唯一极小者必被每份可行补集包含。 -/
theorem least_of_no_pair (fin : ∀ d, f d → ∃ xs : List A, Within d (· ∈ xs))
    (live : Possible f) (no : ¬Multiple f) : ∃ d, Least f d := by
  obtain ⟨a,ha⟩ := live
  obtain ⟨_,sa⟩ := fin _ ha
  obtain ⟨d,hd,_⟩ := minimal_below ha sa
  refine ⟨d,hd.1,?_⟩
  intro e he
  obtain ⟨_,se⟩ := fin _ he
  obtain ⟨k,hk,sub⟩ := minimal_below he se
  have eq : k = d := Classical.byContradiction fun n => no ⟨k,d,hk,hd,n⟩
  exact eq ▸ sub

def common (target : Theory (A → Prop)) (v : A → Prop) (x : A) :=
  ∀ m, Within v m → target m → m x

def omissible (target : Theory (A → Prop)) (v : A → Prop) (x : A) :=
  ∃ m, Within v m ∧ target m ∧ ¬m x

theorem retained (target : Theory (A → Prop)) (v : A → Prop) :
    Within v (common target v) := fun x y _ sub _ => sub x y

/-- 从任一可行行 m 出发，只需对其新增键逐一问可否另找一份避开该键的解。 -/
theorem probe {m : A → Prop} (sub : Within v m) (ok : target m) (x : A) :
    common target v x ↔ v x ∨ (delta v m x ∧ ¬omissible target v x) := by
  constructor
  · intro h
    by_cases old : v x
    · exact .inl old
    · exact .inr ⟨⟨h m sub ok,old⟩,fun ⟨e,s,t,n⟩ => n (h e s t)⟩
  · rintro (old | ⟨_,never⟩)
    · exact retained _ _ _ old
    · exact fun e s t => Classical.byContradiction fun n => never ⟨e,s,t,n⟩

theorem common_least (ok : target (common target v)) :
    Least (feasible target v) (delta v (common target v)) := by
  refine ⟨⟨_,retained _ _,ok,rfl⟩,?_⟩
  rintro _ ⟨e,sub,h,rfl⟩ _ ⟨all,new⟩
  exact ⟨all e sub h,new⟩

theorem common_of_least {d : A → Prop} (h : Least (feasible target v) d) :
    target (common target v) := by
  obtain ⟨m,sub,ok,eq⟩ := h.1
  have same : m = common target v := by
    funext x
    apply propext
    refine ⟨?_,fun must => must m sub ok⟩
    intro y e se he
    by_cases old : v x
    · exact se x old
    · exact (h.2 _ ⟨e,se,he,rfl⟩ x (eq ▸ (show delta v m x from ⟨y,old⟩))).1
  exact same ▸ ok

theorem multiple_iff
    (fin : ∀ d, feasible target v d → ∃ xs : List A, Within d (· ∈ xs)) :
    Multiple (feasible target v) ↔ Possible (feasible target v) ∧ ¬target (common target v) := by
  constructor
  · rintro ⟨d,e,h,k,n⟩
    refine ⟨⟨d,h.1⟩,fun ok => ?_⟩
    have eq := unique_minimal (common_least ok)
    exact n (((eq _).mp h).trans ((eq _).mp k).symm)
  · rintro ⟨live,fail⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨_,h⟩ := least_of_no_pair fin live no
    exact fail (common_of_least h)

theorem one_iff
    (fin : ∀ d, feasible target v d → ∃ xs : List A, Within d (· ∈ xs)) :
    One (feasible target v) ↔ target (common target v) := by
  constructor
  · rintro ⟨d,h,only⟩
    obtain ⟨_,k⟩ := least_of_no_pair fin ⟨d,h.1⟩ (by
      rintro ⟨a,b,ha,hb,n⟩
      exact n ((only _ ha).trans (only _ hb).symm))
    exact common_of_least k
  · intro ok
    have eq := unique_minimal (common_least ok)
    exact ⟨_,(eq _).mpr rfl,fun e => (eq e).mp⟩

private theorem hit {m : A → Prop} {c : Clause A} (ok : sat m c)
    (on : ∀ x, c x false → m x) : ∃ x, c x true ∧ m x := by
  obtain ⟨x,k,h,t⟩ := ok
  cases k with
  | false => exact False.elim (Bool.noConfusion (t.mp (on x h)))
  | true => exact ⟨x,h,t.mpr rfl⟩

/-- 恰好是全部前件都必取，但每个正成员都各有一份可行行能避开它。
    这些见证可以是不同的行。 -/
def Divides (target : Theory (A → Prop)) (v : A → Prop) (c : Clause A) :=
  (∀ x, c x false → common target v x) ∧ (∀ x, c x true → omissible target v x)

theorem divides_iff (target : Theory (A → Prop)) (v : A → Prop) (c : Clause A) :
    Divides target v c ↔ ¬sat (common target v) c := by
  constructor
  · rintro ⟨on,skip⟩ ok
    obtain ⟨x,h,must⟩ := hit ok on
    obtain ⟨e,s,t,n⟩ := skip x h
    exact n (must e s t)
  · intro fail
    constructor
    · exact fun x h => Classical.byContradiction fun n => fail ⟨x,false,h,by simp [n]⟩
    · intro x h
      apply Classical.byContradiction
      intro no
      have must : common target v x := fun e s t =>
        Classical.byContradiction fun n => no ⟨e,s,t,n⟩
      exact fail ⟨x,true,h,by simp [must]⟩

/-- 原行已经服从这条析取时，若它能区分补法，至少一个前件是新补的。 -/
theorem new_premise {c : Clause A} (old : sat v c) (bad : Divides target v c) :
    ∃ x, c x false ∧ delta v (common target v) x := by
  obtain ⟨x,k,h,t⟩ := old
  cases k with
  | false => exact ⟨x,h,bad.1 _ h,fun y => Bool.noConfusion (t.mp y)⟩
  | true =>
    obtain ⟨_,sub,_,n⟩ := bad.2 _ h
    exact False.elim (n (sub _ (t.mpr rfl)))

theorem two_heads {c : Clause A} (live : Possible (feasible target v))
    (law : ∀ m, Within v m → target m → sat m c) (bad : Divides target v c) :
    ∃ x y, c x true ∧ c y true ∧ x ≠ y := by
  obtain ⟨_,m,s,t,_⟩ := live
  obtain ⟨x,h,_⟩ := hit (law m s t) (fun a ha => bad.1 a ha m s t)
  obtain ⟨e,sub,ok,n⟩ := bad.2 _ h
  obtain ⟨y,k,p⟩ := hit (law e sub ok) (fun a ha => bad.1 a ha e sub ok)
  exact ⟨x,y,h,k,fun eq => n (eq.symm ▸ p)⟩

/-- 拒绝律、单后件和向下背景对非空模型族取交后都保留。
    新触发的析取只要有一个成员在所有解中都取有，仍可得到唯一最小补集。 -/
theorem choice_criterion {t : Table A} {side : Theory (A → Prop)}
    (live : Possible (feasible target v))
    (down : ∀ a b, Within a b → side b → side a)
    (spec : ∀ m, Within v m → (target m ↔ t.combined m ∧ side m)) :
    target (common target v) ↔
      ∀ c, t.choices c → (∀ x, c x false → common target v x) →
        ∃ y, c y true ∧ common target v y := by
  rw [spec _ (retained _ _)]
  constructor
  · exact fun ok c hc => hit (ok.1.2 c hc)
  · intro heads
    obtain ⟨_,w,sw,tw,_⟩ := live
    have ok := (spec w sw).mp tw
    refine ⟨⟨?_,?_⟩,down _ w (fun _ h => h w sw tw) ok.2⟩
    · intro r hr
      apply (rule_iff _ _).mpr
      intro ready
      have step (m) (s : Within v m) (h : target m) :=
        (rule_iff m r).mp (((spec m s).mp h).1.1 r hr) (fun x hx => ready x hx m s h)
      obtain ⟨x,g,_⟩ := step w sw tw
      refine ⟨x,g,?_⟩
      intro m s h
      obtain ⟨y,k,p⟩ := step m s h
      exact Option.some.inj (k.symm.trans g) ▸ p
    · intro c hc
      apply Classical.byContradiction
      intro miss
      have bad := (divides_iff _ _ c).mpr miss
      obtain ⟨x,h,must⟩ := heads c hc bad.1
      exact miss ⟨x,true,h,by simp [must]⟩

theorem visible_finite (p : Elimination.Input) (u : Nat → Prop) :
    ∀ d, feasible (extendible p) u d → ∃ xs : List Nat, Within d (· ∈ xs) := by
  rintro _ ⟨m,_,ok,rfl⟩
  exact ⟨p.visible.toList,fun x h => Std.HashSet.mem_toList.mpr (ok.1 x h.1)⟩

/-- 在精确消元证书上直接判定。无需再假定分书表和附加表已经拆成哪几类律。
    空后件、单后件和日次方本不能单独造成多种极小补法。 -/
theorem projected_multiple {p : Elimination.Input} {c : Elimination.Certificate}
    (ok : Elimination.check p c = true) (u : Nat → Prop) :
    Multiple (feasible (extendible p) u) ↔ Possible (feasible (extendible p) u) ∧
      ∃ r ∈ Elimination.basis c, Divides (extendible p) u (Elimination.clause r) ∧
        ∃ x y, (x,true) ∈ r ∧ (y,true) ∈ r ∧ x ≠ y := by
  rw [multiple_iff (visible_finite p u)]
  apply and_congr_right
  intro live
  have law (r) (hr : r ∈ Elimination.basis c) (m) (_ : Within u m) (h : extendible p m) :
      sat m (Elimination.clause r) :=
    (Elimination.models_iff _ _).mp ((Elimination.certificate_iff ok m).mp h.2).1 r hr
  constructor
  · intro fail
    apply Classical.byContradiction
    intro no
    obtain ⟨_,m,sub,h,_⟩ := live
    have small : Within (common (extendible p) u) m := fun _ y => y m sub h
    refine fail ⟨fun x y => h.1 _ (small x y),(Elimination.certificate_iff ok _).mpr
      ⟨(Elimination.models_iff _ _).mpr ?_,Elimination.compatible_mono
        ((Elimination.certificate_iff ok _).mp h.2).2 (fun x _ y => ⟨y.1,small x y.2⟩)⟩⟩
    intro r hr
    apply Classical.byContradiction
    intro miss
    have bad := (divides_iff _ _ _).mpr miss
    exact no ⟨r,hr,bad,two_heads ⟨_,m,sub,h,rfl⟩ (law r hr) bad⟩
  · rintro ⟨r,hr,bad,_⟩ h
    exact (divides_iff _ _ _).mp bad (law r hr _ (retained _ _) h)

/-- 即使新触发，若选任一支都能由全表推出同一个候选成员，这条析取仍不造成分歧。
    例如二支中第二支蕴涵第一支。是否有别的析取造成分歧，须另查。 -/
theorem redundant {c : Clause A} {x : A} (member : c x true)
    (law : ∀ m, Within v m → target m → sat m c)
    (same : ∀ m, Within v m → target m → ∀ y, c y true → m y → m x) :
    ¬Divides target v c := by
  intro bad
  obtain ⟨m,s,h,n⟩ := bad.2 x member
  obtain ⟨y,k,p⟩ := hit (law m s h) (fun a ha => bad.1 a ha m s h)
  exact n (same m s h y k p)

theorem two_minima {d e : A → Prop} (left : f d) (right : f e)
    (apart : ¬Within d e) (back : ¬Within e d)
    (cover : ∀ s, f s → Within d s ∨ Within e s) :
    Multiple f ∧ ∀ s, Minimal f s ↔ s = d ∨ s = e := by
  have first : Minimal f d := ⟨left,fun s ok sub =>
    (cover s ok).resolve_right fun h => back fun x y => sub x (h x y)⟩
  have second : Minimal f e := ⟨right,fun s ok sub =>
    (cover s ok).resolve_left fun h => apart fun x y => sub x (h x y)⟩
  refine ⟨⟨d,e,first,second,fun eq => apart (eq ▸ (show Within d d from fun _ => id))⟩,?_⟩
  intro s
  constructor
  · intro h
    rcases cover s h.1 with a | b
    · exact .inl (funext fun x => propext ⟨h.2 d left a x,a x⟩)
    · exact .inr (funext fun x => propext ⟨h.2 e right b x,b x⟩)
  · rintro (rfl | rfl)
    · exact first
    · exact second

/-- 若一份补集恰由共同必取项和另一项组成，预给该项后，只补上述共同项就够。 -/
theorem preselected {d : A → Prop} {z : A} (must : Within d (common target v))
    (apart : ¬d z) (witness : feasible target v (fun x => x = z ∨ d x)) :
    Least (feasible target (fun x => v x ∨ x = z)) d := by
  obtain ⟨m,sub,ok,eq⟩ := witness
  have parts (x) : delta v m x ↔ x = z ∨ d x := by rw [eq]
  have fresh (x) (hx : d x) : ¬(v x ∨ x = z) :=
    fun h => ((parts x).mpr (.inr hx)).2 (h.resolve_right fun e => apart (e ▸ hx))
  constructor
  · refine ⟨m,?_,ok,?_⟩
    · rintro x (y | rfl)
      · exact sub x y
      · exact ((parts _).mpr (.inl rfl)).1
    · funext x
      apply propext
      exact ⟨fun h => ((parts x).mp ⟨h.1,fun y => h.2 (.inl y)⟩).resolve_left
        (fun e => h.2 (.inr e)),fun y => ⟨((parts x).mpr (.inr y)).1,fresh x y⟩⟩
  · rintro _ ⟨e,s,t,rfl⟩ x hx
    exact ⟨must x hx e (fun i y => s i (.inl y)) t,fresh x hx⟩

/-- 《金匮要略·痉湿暍病脉证并治》〔2.21〕JG02B.11。肯定键 n 编为 2*n。 -/
def jinguiStart (x : Nat) := x ∈ [2*33957,2*34120,2*34988,2*36412,2*41039]

def jinguiCore (x : Nat) := ∃ k ∈ [2503,41038,41040,41043], x = 2 * k

def jingui (branch : Nat) (x : Nat) := x = 2 * branch ∨ jinguiCore x

/-- 未预给受诊者。四项必取、原析取及两份可扩行是分列的实表前提。
    只给出两份可扩行本身，不能证明仅有这两种极小补法。 -/
theorem jingui_41040 {p : Elimination.Input} {u : Nat → Prop}
    (forced : ∀ k ∈ [2503,41038,41040,41043], common (extendible p) u (2 * k))
    (choice : ∀ m, Within u m → extendible p m →
      m (2 * 41040) → m (2 * 41041) ∨ m (2 * 41042))
    (left : feasible (extendible p) u (jingui 41041))
    (right : feasible (extendible p) u (jingui 41042)) :
    Multiple (feasible (extendible p) u) ∧
      ∀ s, Minimal (feasible (extendible p) u) s ↔ s = jingui 41041 ∨ s = jingui 41042 := by
  apply two_minima left right
  · intro sub
    have := sub (2 * 41041) (.inl rfl)
    simp [jingui,jinguiCore] at this
  · intro sub
    have := sub (2 * 41042) (.inl rfl)
    simp [jingui,jinguiCore] at this
  · rintro _ ⟨m,sub,h,rfl⟩
    have covers (b : Nat) (ok : feasible (extendible p) u (jingui b)) (y : m (2 * b)) :
        Within (jingui b) (delta u m) := by
      obtain ⟨_,_,_,eq⟩ := ok
      intro x hx
      refine ⟨?_,(show delta _ _ x from eq.symm ▸ hx).2⟩
      rcases hx with rfl | ⟨k,hk,rfl⟩
      · exact y
      · exact forced k hk _ sub h
    exact (choice _ sub h (forced 41040 (by simp) _ sub h)).imp
      (covers _ left) (covers _ right)

/-- 由精确投影中五行和两份可扩见证得到两种情形。原行恰有两种极小补法，
    预给 41041 后，41040 仍是新补的触发项，但补法唯一。 -/
theorem jingui_projected {p : Elimination.Input} {c : Elimination.Certificate}
    (ok : Elimination.check p c = true)
    (person : Elimination.theory (Elimination.basis c)
      (rule ⟨[2*36412],some (2*2503)⟩))
    (consequences : ∀ k ∈ [41038,41040,41043], Elimination.theory (Elimination.basis c)
      (rule ⟨[2*2503,2*34120,2*34988,2*41039],some (2*k)⟩))
    (cause : Elimination.theory (Elimination.basis c)
      (Elimination.clause [(2*41040,false),(2*41041,true),(2*41042,true)]))
    (left : feasible (extendible p) jinguiStart (jingui 41041))
    (right : feasible (extendible p) jinguiStart (jingui 41042)) :
    (Multiple (feasible (extendible p) jinguiStart) ∧
      ∀ s, Minimal (feasible (extendible p) jinguiStart) s ↔ s = jingui 41041 ∨ s = jingui 41042) ∧
    Least (feasible (extendible p) (fun x => jinguiStart x ∨ x = 2*41041)) jinguiCore := by
  have step {m : Nat → Prop} (h : extendible p m) {body : List Nat} {x : Nat}
      (r : Elimination.theory (Elimination.basis c) (rule ⟨body,some x⟩))
      (ready : contains m body) : m x := by
    obtain ⟨y,e,t⟩ := (rule_iff m _).mp (((Elimination.certificate_iff ok m).mp h.2).1 _ r) ready
    exact Option.some.inj e ▸ t
  have forced : ∀ k ∈ [2503,41038,41040,41043], common (extendible p) jinguiStart (2*k) := by
    intro k hk m sub h
    have patient := step h person (by
      intro x hx
      exact sub x (by simp at hx; simp [jinguiStart,hx]))
    rcases List.mem_cons.mp hk with rfl | rest
    · exact patient
    · apply step h (consequences _ rest)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact patient
      · apply sub
        simp only [List.mem_cons,List.not_mem_nil,or_false,jinguiStart] at mem ⊢
        exact .inr (mem.imp_right (fun k => k.imp_right Or.inr))
  refine ⟨jingui_41040 forced ?_ left right,preselected ?_ ?_ left⟩
  · intro m _ h on
    have row := ((Elimination.certificate_iff ok m).mp h.2).1 _ cause
    obtain ⟨x,hx,y⟩ := hit row (by
      intro x hx
      simp [Elimination.clause] at hx
      exact hx.symm ▸ on)
    simp [Elimination.clause] at hx
    rcases hx with rfl | rfl
    · exact .inl y
    · exact .inr y
  · rintro _ ⟨k,hk,rfl⟩
    exact forced k hk
  · simp [jinguiCore]

end MedicalHarness.Unified.Supplement

/-! 逐答追问的深度下界。允许询问表外的其他可见位置，回答也不限于二值。
    在选定的合法解释族上，每个问题只能依赖一个自由位或恒定。 -/
namespace MedicalHarness.Unified.Supplement.Adaptive

variable {I X Q Y : Type}

inductive Decides (read : Q → X → Y) : Nat → (X → Bool) → Prop
  | done (n : Nat) (b : Bool) : Decides read n (fun _ => b)
  | ask {n : Nat} (q : Q) (next : Y → X → Bool) :
    (∀ y, Decides read n (next y)) → Decides read (n + 1) (fun x => next (read q x) x)

abbrev Bits (I : Type) := I → Bool

variable [DecidableEq I]

def put (v : Bits I) (i : I) (b : Bool) : Bits I := fun j => if j = i then b else v j

/-- 在指定的一组位上求异或，值为真表示有奇数个肯定解释。 -/
def odd (f : Bits I → Bool) : List I → Bits I → Bool
  | [], v => f v
  | i :: is, v => odd f is (put v i false) ^^ odd f is (put v i true)

private theorem swap (v : Bits I) (i j : I) (ne : i ≠ j) (a b : Bool) :
    put (put v i a) j b = put (put v j b) i a := by
  funext x
  by_cases e : x = i
  · simp [put,e,ne]
  · simp [put,e]

private theorem exchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  rw [Bool.xor_assoc,← Bool.xor_assoc b, Bool.xor_comm b c,Bool.xor_assoc c, Bool.xor_assoc a]

theorem order {xs ys : List I} (p : xs.Perm ys) (f : Bits I → Bool) :
    odd f xs = odd f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => funext v; simp only [odd,ih]
  | trans _ _ ih jk => exact ih.trans jk
  | swap a b xs =>
    by_cases e : b = a
    · rw [e]
    · funext v
      simp only [odd,swap v b a e]
      exact exchange _ _ _ _

private theorem fixed {f g : Bits I → Bool} {i : I} (xs : List I) (v : Bits I)
    (skip : i ∉ xs) (agree : ∀ u, u i = v i → f u = g u) : odd f xs v = odd g xs v := by
  induction xs generalizing v with
  | nil => exact agree _ rfl
  | cons j xs ih =>
    simp only [List.mem_cons,not_or] at skip
    simp only [odd]
    exact congr
      (congrArg Bool.xor (ih _ skip.2 (fun u h => agree u (by simpa [put,skip.1] using h))))
      (ih _ skip.2 (fun u h => agree u (by simpa [put,skip.1] using h)))

private theorem constant (b : Bool) (xs : List I) (u v : Bits I) :
    odd (fun _ => b) xs u = odd (fun _ => b) xs v := by
  induction xs generalizing u v with
  | nil => rfl
  | cons i xs ih =>
    simp only [odd]
    exact congr (congrArg Bool.xor (ih _ _)) (ih _ _)

/-- 若 k 个位置任意翻转都在许可范围且肯定行数为奇数，则深度至少 k。
    空闲的常量问题也可取任一位再忽略它的值。 -/
theorem lower {read : Q → X → Y} {n : Nat} {f : X → Bool}
    (tree : Decides read n f) (frame : Bits I → X)
    (one : ∀ q, ∃ i : I, ∃ view : Bool → Y, ∀ u, read q (frame u) = view (u i))
    (xs : List I) (v : Bits I) (nd : xs.Nodup)
    (count : odd (f ∘ frame) xs v = true) : xs.length ≤ n := by
  induction tree generalizing xs v with
  | done n b =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons i xs =>
      change (odd (fun _ => b) xs (put v i false) ^^ odd (fun _ => b) xs (put v i true)) = true at count
      rw [constant b xs _ (put v i true),Bool.xor_self] at count
      contradiction
  | @ask n q next _ ih =>
    obtain ⟨i,view,r⟩ := one q
    let g := fun u => next (read q (frame u)) (frame u)
    have branch (l : List I) (w : Bits I) (skip : i ∉ l) (distinct : l.Nodup) (on : odd g l w = true) :
        l.length ≤ n := by
      apply ih (view (w i)) l w
      · exact distinct
      · rw [← on]
        exact fixed (i := i) l w skip (fun u h => by simp [g,r,h])
    by_cases mem : i ∈ xs
    · obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp mem
      have p : xs.Perm (i :: (a ++ b)) := eq ▸ List.perm_middle
      obtain ⟨skip,rest⟩ := List.nodup_cons.mp ((p.nodup_iff).mp nd)
      rw [p.length_eq,List.length_cons]
      apply Nat.succ_le_succ
      change odd g xs v = true at count
      rw [order p g,odd] at count
      cases e : odd g (a ++ b) (put v i false) with
      | true => exact branch _ _ skip rest e
      | false => exact branch _ (put v i true) skip rest (by simpa [e] using count)
    · exact Nat.le.step (branch _ _ mem nd count)

/-- 只要求问答树在本家合法解释上答对。可扩性可取消元后在该域上等价的判据。 -/
theorem on_domain {read : Q → X → Y} {n : Nat} {f goal : X → Bool} {legal : X → Prop}
    (tree : Decides read n f) (correct : ∀ x, legal x → f x = goal x)
    (frame : Bits I → X) (valid : ∀ u, legal (frame u))
    (one : ∀ q, ∃ i : I, ∃ view : Bool → Y, ∀ u, read q (frame u) = view (u i))
    (xs : List I) (v : Bits I) (nd : xs.Nodup)
    (count : odd (goal ∘ frame) xs v = true) : xs.length ≤ n := by
  have eq : f ∘ frame = goal ∘ frame := funext fun u => correct _ (valid u)
  exact lower tree frame one xs v nd (eq.symm ▸ count)

end MedicalHarness.Unified.Supplement.Adaptive

/-! 逐答追问的局部递推与独立部分的下界相加。每一部分须保留一个肯定解。
    询问的先后次序完全由策略决定，允许在两部分之间来回切换。 -/
namespace MedicalHarness.Unified.Supplement.Adaptive

variable {X Y Z W Q R S : Type}

def Solves (read : Q → X → Y) (legal : X → Prop) (goal : X → Bool) (n : Nat) :=
  ∃ out, Decides read n out ∧ ∀ x, legal x → out x = goal x

def restrict (read : Q → X → Y) (legal : X → Prop) (q : Q) (y : Y) :=
  fun x => legal x ∧ read q x = y

/-- 可以立即回答，或存在一个问题使得每种回答后的剩余深度都够。 -/
theorem step_iff (read : Q → X → Y) (legal : X → Prop) (goal : X → Bool) (n : Nat) :
    Solves read legal goal (n+1) ↔
    (∃ b, ∀ x, legal x → b = goal x) ∨
      ∃ q, ∀ y, Solves read (restrict read legal q y) goal n := by
  constructor
  · rintro ⟨out,tree,ok⟩
    cases tree with
    | done _ b => exact .inl ⟨b,ok⟩
    | ask q next children =>
      refine .inr ⟨q,fun y => ⟨next y,children y,?_⟩⟩
      rintro x ⟨h,rfl⟩
      exact ok x h
  · rintro (⟨b,h⟩|⟨q,m⟩)
    · exact ⟨_,.done _ b,h⟩
    · exact ⟨_,.ask q (fun y => Classical.choose (m y))
        (fun y => (Classical.choose_spec (m y)).1),
        fun x hx => (Classical.choose_spec (m (read q x))).2 x ⟨hx,rfl⟩⟩

/-- 在该域上保有肯定解，并排除少一问的整棵问答树。 -/
structure Challenge (read : Q → X → Y) (legal : X → Prop) (goal : X → Bool) (k : Nat) : Prop where
  yes : ∃ x, legal x ∧ goal x = true
  short : ∀ n, k = n+1 → ¬Solves read legal goal n

variable {read : Q → X → Y} {legal : X → Prop} {goal : X → Bool} {k : Nat}

theorem Challenge.constant (h : Challenge read legal goal k) {b : Bool}
    (all : ∀ x, legal x → b = goal x) : k = 0 := by
  cases k with
  | zero => rfl
  | succ n => exact False.elim (h.short n rfl ⟨_,.done n b,all⟩)

/-- 任取下一问，都能保留一个肯定解，并让剩余下界至多降低一。 -/
theorem Challenge.answer (h : Challenge read legal goal k) (q : Q) :
    ∃ y, Challenge read (restrict read legal q y) goal (k-1) := by
  by_cases small : k ≤ 1
  · obtain ⟨x,hx,t⟩ := h.yes
    exact ⟨read q x,⟨x,⟨hx,rfl⟩,t⟩,fun _ eq => by omega⟩
  apply Classical.byContradiction
  intro no
  apply h.short (k-1) (by omega)
  rw [show k-1 = k-2+1 by omega,step_iff]
  refine .inr ⟨q,?_⟩
  intro y
  by_cases pos : ∃ x, restrict read legal q y x ∧ goal x = true
  · apply Classical.byContradiction
    intro bad
    refine no ⟨y,pos,?_⟩
    intro n eq
    rw [show n = k-2 by omega]
    exact bad
  · refine ⟨_,.done _ false,?_⟩
    intro x hx
    cases e : goal x with
    | true => exact False.elim (pos ⟨x,hx,e⟩)
    | false => rfl

/-- 合起来的解释由两部分自由配成。每问只能读其中一部分，最终要两边都肯定。
    外部固定位置可列为常量问题。隐藏解释本身无须分解。 -/
theorem sum_lower {readB : R → Z → Y} {both : S → W → Y}
    {legalB : Z → Prop} {goalB : Z → Bool} {l n : Nat} {out : W → Bool}
    (tree : Decides both n out) (join : X → Z → W)
    (locality : ∀ s, (∃ q, ∀ x z, both s (join x z) = read q x) ∨
                     (∃ r, ∀ x z, both s (join x z) = readB r z))
    (a : Challenge read legal goal k) (b : Challenge readB legalB goalB l)
    (ok : ∀ x z, legal x → legalB z → out (join x z) = (goal x && goalB z)) :
    k + l ≤ n := by
  induction tree generalizing legal legalB k l with
  | done n v =>
    obtain ⟨x,hx,yes⟩ := a.yes
    obtain ⟨z,hz,yesB⟩ := b.yes
    have p := a.constant (b := v) (fun u hu => by simpa [yesB] using ok u z hu hz)
    have q := b.constant (b := v) (fun u hu => by simpa [yes] using ok x u hx hu)
    omega
  | @ask n s next _ ih =>
    rcases locality s with ⟨q,hq⟩ | ⟨r,hr⟩
    · obtain ⟨y,hard⟩ := a.answer q
      have bound := ih y hard b (by
        rintro x z ⟨hx,t⟩ hz
        exact (hq x z).trans t ▸ ok x z hx hz)
      omega
    · obtain ⟨y,hard⟩ := b.answer r
      have bound := ih y a hard (by
        rintro x z hx ⟨hz,t⟩
        exact (hr x z).trans t ▸ ok x z hx hz)
      omega

end MedicalHarness.Unified.Supplement.Adaptive
