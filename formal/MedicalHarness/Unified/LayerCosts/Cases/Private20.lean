import MedicalHarness.Unified.LayerCosts.ScopeCases
import MedicalHarness.Unified.LayerCosts.Three

/-! 余表中的两组单项入口和一个三路入口块。每一组都选实际候选律，
    再利用触发模型与外部模型分开，故可以和其他组联合计数。 -/
namespace MedicalHarness.Unified.LayerCosts.Private20
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite Three
open scoped Classical
variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}
  {r : Clause Int B} {u : Val Int}

def permitted : Terms :=
  [2503,33957,36412,36414,16562,39936,39942,37284,37285,37780,37283,37286,36563,
   37281,37287,37288,37289,37290,37291,34973,37292,37293]

private def base : Terms := [37284,37285,37780]
private def starts : Terms := [37283,37286,36563]
private def ends : Terms := [37281,37287,37288]
private def extra : Terms := [37289,37290,37291]
private def avoid : Terms := starts ++ ends ++ extra ++ (base ++ ends).map (-·)
private def Free (u : Val Int) := ∀ a ∈ avoid, ¬u a

def Far (u : Val Int) := ¬(u 2503 ∧ u 33957) ∧ ¬(u 16562 ∧ u 33957) ∧ Free u
def far (xs : Terms) : Bool :=
  !(xs.contains 2503 && xs.contains 33957) &&
  !(xs.contains 16562 && xs.contains 33957) && avoid.all (fun a => !xs.contains a)

theorem far_ok {xs : Terms} (h : far xs = true) : Far (val xs) := by
  simp [far,List.all_eq_true] at h
  unfold Far Free val
  grind

structure Own (rs : List (Clause Int B)) (r : Clause Int B) : Prop where
  mem : r ∈ rs
  inputs : vis r (val permitted)
  exclude : ∀ {u}, source u → Far u → ¬contains (ext rs u) r.needs

theorem Own.exclude_range {s : Scope.Range Int} (h : Own rs r)
    (q : Scope.Pays source rs s r) (f : Far s.model) : False :=
  h.exclude q.valid f q.on

private def down : ∀ s t, Replay.consistent t → sub s t → Replay.consistent s :=
  fun _ _ ok le x hx hn => ok x (le _ hx) (le _ hn)

private theorem within {xs ys : Terms} (h : subset xs ys = true) :
    sub (val xs) (val ys) := by
  simp only [subset,List.all_eq_true,List.contains_iff_mem] at h
  exact h

/-- 对每个目标，原表中至少有一条前件已给足的律，或该目标本来就在给定项中。 -/
private def direct (xs ys : Terms) :=
  ys.all fun a => xs.contains a || laws.any fun c => c.gives == some a && subset c.needs xs

private theorem direct_ok {xs ys : Terms} (h : direct xs ys = true) (ok : source u)
    (s : contains u xs) : sub (val ys) u := by
  intro a ha
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h a ha) with given|fired
  · exact s _ (List.contains_iff_mem.mp given)
  obtain ⟨c,mc,p⟩ := List.any_eq_true.mp fired
  obtain ⟨eq,sub⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨b,t,yes⟩ := ok.2 c mc fun x hx => s _ (within sub x hx)
  exact Option.some.inj (t.symm.trans (eq_of_beq eq)) ▸ yes

private def roots (b : Bool) : Terms := if b then [36412,36414] else [39936,39942]
private def goal (b : Bool) : Int := if b then 2503 else 16562
private def pair (b : Bool) (a : Int) := [a,goal b,33957]

set_option maxHeartbeats 3000000 in
private theorem pairs (b : Bool) : ∀ a ∈ roots b,
    Strong.Row source [] a (goal b) 33957 (val (pair b a)) := by
  intro a ha
  have cert : ∀ x ∈ roots b, model laws (pair b x) = true ∧
      direct [x] [goal b,33957] = true := by cases b <;> decide +kernel
  have single : model laws [goal b] = true := by cases b <;> decide +kernel
  have diff : goal b ≠ 33957 := by cases b <;> decide
  refine ⟨model_ok (cert _ ha).1,by simp [contains],by simp [pair,val],?_,
    ⟨val [goal b],model_ok single,by simp [contains],by simp [val],by simp [val,Ne.symm diff]⟩,
    ⟨val [33957],model_ok (by decide +kernel : model laws [33957] = true),
     by simp [contains],by simp [val],by simp [val,diff]⟩⟩
  intro v ok _ x
  have force := direct_ok (cert a ha).2 ok (by simpa [contains] using x)
  exact ⟨force _ (by simp [val]),force _ (by simp [val])⟩


private def lift (u w : Val Int) : Val Int := fun a => u a ∨ w a

/-- 每条读取背景或私有终点的原律都还要读取一个入口。 -/
private theorem guarded : laws.all (fun c =>
    c.needs.all (fun a => !(base ++ ends).contains a) ||
    c.needs.any starts.contains) = true := by decide +kernel

private theorem extend {w : Val Int} (ok : source u)
    (quiet : ∀ a ∈ starts, ¬u a)
    (allowed : sub w (val (base ++ ends))) (sign : ∀ a, w a → ¬u (-a)) :
    source (lift u w) := by
  have dis : ∀ x ∈ base ++ ends, x ∉ starts ∧ -x ∉ base ++ ends := by decide
  constructor
  · intro a ha hn
    rcases ha with a₁|a₁ <;> rcases hn with a₂|a₂
    · exact ok.1 a a₁ a₂
    · exact sign _ a₂ (by simpa using a₁)
    · exact sign _ a₁ a₂
    · exact (dis a (allowed _ a₁)).2 (allowed _ a₂)
  · intro c mc fire
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp guarded c mc) with no|some
    · have use : contains u c.needs := by
        intro x hx
        rcases fire x hx with old|added
        · exact old
        · have nox := List.all_eq_true.mp no x hx
          simp at nox
          exact ((List.mem_append.mp (allowed _ added)).elim nox.1 nox.2).elim
      obtain ⟨a,g,yes⟩ := ok.2 c mc use
      exact ⟨a,g,.inl yes⟩
    · obtain ⟨x,hx,p⟩ := List.any_eq_true.mp some
      have m := List.contains_iff_mem.mp p
      exact ((fire x hx).elim (quiet x m) (fun a => (dis x (allowed _ a)).1 m)).elim

private def outer (v : Val Int) := source v ∧ contains v base ∧ (∀ a ∈ starts, ¬v a) ∧
  (∀ a ∈ ends, ¬v a ∧ ¬v (-a))

private theorem external (ok : source u) (free : Free u) : outer (lift u (val base)) := by
  have roots : ∀ a ∈ starts, ¬u a := fun a h => free a (by simp [avoid,h])
  have lim : ∀ x ∈ starts, x ∉ base := by decide
  have out : ∀ x ∈ ends, x ∉ base ∧ -x ∉ base := by decide
  refine ⟨extend ok roots (within (by decide : subset base (base ++ ends) = true))
    (fun a ha => free (-a) ?_),fun _ h => .inr h,fun a h p => p.elim (roots _ h) (lim _ h),?_⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_append_left _ ha,rfl⟩)
  intro a ha
  exact ⟨fun p => p.elim (free a (by simp [avoid,ha])) (out _ ha).1,
    fun p => p.elim (free (-a) (List.mem_append_right _
      (List.mem_map.mpr ⟨a,List.mem_append_right _ ha,rfl⟩))) (out _ ha).2⟩

private def start : Lane → Int
  | .x => 37283
  | .y => 37286
  | .z => 36563

private def row (i : Lane) : Terms :=
  start i :: base ++ (if i = .z then [37287,37288,16562] else ends ++ [33957])

private def panel : Panel Int :=
  ⟨base,start,fun i => val (row i),37281,37287,37288,33957,16562,outer⟩

private theorem complete (i : Lane) : model laws (row i) = true ∧
    direct (start i :: base) (row i) = true := by cases i <;> decide +kernel

private theorem openSide (a : Int) (single : model laws (a :: base) = true)
    (no : ∀ x ∈ starts, x ∉ a :: base)
    (off : ∀ x ∈ ends, x ∉ a :: base ∧ -x ∉ a :: base) :
    ∃ u, outer u ∧ u a :=
  ⟨val (a :: base),⟨model_ok single,fun _ m => List.mem_cons_of_mem _ m,no,off⟩,
   List.mem_cons_self⟩


set_option maxHeartbeats 3000000 in
private theorem valid : panel.Valid source := by
  refine ⟨by decide,?_,?_,?_,?_,?_,by decide,?_,?_,?_,?_,?_⟩
  · intro i j
    change start j ∈ row i → i = j
    cases i <;> cases j <;> decide
  · intro i v ok facts beginAt
    exact direct_ok (complete i).2 ok (fun a h =>
      (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ beginAt) (facts a))
  · intro i
    refine ⟨model_ok (complete i).1,?_,?_⟩
    · change ∀ a ∈ base, a ∈ row i
      cases i <;> decide
    · change start i ∈ row i
      cases i <;> decide
  · intro i
    change 37287 ∈ row i ∧ 37288 ∈ row i ∧ (i ≠ .z → 37281 ∈ row i) ∧
      panel.output i ∈ row i
    cases i <;> decide
  · intro i j
    change panel.output i ≠ panel.output j → panel.output j ∉ row i
    cases i <;> cases j <;> decide
  · intro i
    change ∀ a ∈ row i, a ∈ base ∨ a = start i ∨ a ∈ ends ∨ a = panel.output i
    cases i <;> decide
  · intro v out
    exact ⟨out.1,out.2.1,fun i => out.2.2.1 (start i) (by cases i <;> decide),
      fun a h => (out.2.2.2 a h).1⟩
  · intro i
    exact openSide (panel.output i) (by cases i <;> decide +kernel)
      (by cases i <;> decide) (by cases i <;> decide)
  · intro a ha
    have t : ∀ y ∈ ends, model laws (y :: base) = true ∧
        33957 ∉ y :: base ∧ 16562 ∉ y :: base := by decide +kernel
    obtain ⟨m,l,r⟩ := t _ ha
    refine ⟨val (a :: base),model_ok m,fun _ p => List.mem_cons_of_mem _ p,
      List.mem_cons_self,?_⟩
    rintro (_|_|_)
    · exact l
    · exact l
    · exact r
  · intro v out a ha
    let w : Val Int := fun b => b ∈ ends ∧ b ≠ a
    have m := extend (w := w) out.1 out.2.2.1
      (fun _ h => List.mem_append_right _ h.1) (fun _ h => (out.2.2.2 _ h.1).2)
    exact ⟨lift v w,m,fun _ h => .inl h,
      fun p => p.elim (out.2.2.2 _ ha).1 (fun q => q.2 rfl),
      fun _ h ne => .inr ⟨h,ne⟩⟩

private def support : Terms := row .x ++ [34973,37292,37293]
private def full : Terms := support ++ extra

private theorem holes : ∀ a ∈ extra,
    val full a ∧ ¬source (erase (val full) a) ∧ ∀ i, ¬panel.row i a := by
  have need : direct support extra = true := by decide +kernel
  have separate : ∀ a ∈ extra, a ∉ support := by decide
  intro a ha
  refine ⟨List.mem_append_right _ ha,?_,?_⟩
  · intro bad
    have ready : contains (erase (val full) a) support := fun x hx =>
      ⟨List.mem_append_left _ hx,fun eq => separate a ha (eq ▸ hx)⟩
    exact (direct_ok need bad ready a ha).2 rfl
  · intro i
    have sep : ∀ x ∈ extra, x ∉ row i := by cases i <;> decide
    exact sep _ ha


private def First (rs : List (Clause Int B)) (hidden : Val B → Prop) (b : Bool)
    (r : Clause Int B) :=
  ∃ a ∈ roots b, Strong.paid rs source hidden [] a (goal b) 33957 r

private def Third (rs : List (Clause Int B)) (r : Clause Int B) :=
  (∃ i, panel.paid rs i r) ∨ (r ∈ rs ∧ contains (ext rs (val full)) r.needs ∧
    ∃ a ∈ extra, r.gives = some (.inl a))

private theorem takeAll {C : Type} (xs : List C) (p : C → Prop) :
    ∃ ys : List C, ys.Nodup ∧ ∀ r, r ∈ ys ↔ r ∈ xs ∧ p r := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,iff⟩ := ih
    by_cases add : p x ∧ x ∉ ys
    · refine ⟨x :: ys,List.nodup_cons.mpr ⟨add.2,nd⟩,?_⟩
      intro r
      rw [List.mem_cons,List.mem_cons,iff]
      grind
    · refine ⟨ys,nd,?_⟩
      intro r
      rw [List.mem_cons]
      grind

variable (e : Exact rs source Replay.consistent hidden) {b : Bool}
include e

private theorem first_fire (p : First rs hidden b r) :
    ∃ a ∈ roots b, contains (ext rs (val (pair b a))) r.needs := by
  obtain ⟨a,ha,paid⟩ := p
  exact ⟨a,ha,fun z hz => (Strong.closed e (pairs b _ ha) down).2.2 z (paid.2.1 z hz)⟩

private theorem first_exclude (p : First rs hidden b r) (ok : source u)
    (miss : ¬(u (goal b) ∧ u 33957)) : ¬contains (ext rs u) r.needs := by
  obtain ⟨_,_,paid⟩ := p
  exact fun on => Strong.not_shared e paid (fun _ => id) ok (by simp [contains]) miss (body.mp on)

private theorem first_own (p : First rs hidden b r) : Own rs r := by
  obtain ⟨a,ha,on⟩ := first_fire e p
  obtain ⟨_,_,m⟩ := show First rs hidden b r from p
  have allowed : ∀ x ∈ roots b, subset (pair b x) permitted = true := by cases b <;> decide
  refine ⟨m.1,fun x hx => within (allowed a ha) x ((body.mp on).1 x hx),?_⟩
  intro v ok far
  exact first_exclude e p ok (by cases b; exact far.2.1; exact far.1)

private theorem third_exclude (p : Third rs r) (ok : source u)
    (free : Free u) : ¬contains (ext rs u) r.needs := by
  intro on
  rcases p with ⟨i,p⟩|⟨m,_,a,ha,h⟩
  · exact Panel.not_shared p (fun _ h => .inl h) (external ok free) (body.mp on)
  obtain ⟨z,t,yes⟩ := e.model ok r m on
  rw [Option.some.inj (t.symm.trans h)] at yes
  exact free a (by simp [avoid,ha]) yes

private theorem third_own (p : Third rs r) : Own rs r := by
  have no : ∀ {v}, source v → Far v → ¬contains (ext rs v) r.needs :=
    fun ok far => third_exclude e p ok far.2.2
  rcases p with ⟨i,p⟩|⟨m,on,_⟩
  · obtain ⟨ok,facts,startOn⟩ := valid.basics i
    have inside : sub (panel.trace rs i) (ext rs (panel.row i)) := by
      intro z hz
      apply Joint.least _ hz
      refine ⟨?_,e.model ok⟩
      rintro (x|y) h
      · exact (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ startOn) (facts x)
      · exact h.elim
    have lim : subset (row i) permitted = true := by cases i <;> decide
    exact ⟨p.1,fun a h => within lim a (inside (.inl a) (p.2.1 _ h)),no⟩
  exact ⟨m,fun a h => within (by decide : subset full permitted = true) a
    ((body.mp on).1 _ h),no⟩

private theorem first_two (p : First rs hidden true r) (q : First rs hidden false r) : False := by
  obtain ⟨a,h,on⟩ := first_fire e p
  have miss : ∀ x ∈ roots true, goal false ∉ pair true x := by decide
  exact first_exclude e q (pairs true a h).model (fun both => miss _ h both.1) on

private theorem first_three (p : First rs hidden b r) (q : Third rs r) : False := by
  obtain ⟨a,h,on⟩ := first_fire e p
  have free : ∀ x ∈ roots b, ∀ y ∈ avoid, y ∉ pair b x := by cases b <;> decide
  exact third_exclude e q (pairs b a h).model (free _ h) on

private theorem four (b : Bool) : ∃ xs : List (Clause Int B), xs.Nodup ∧ 4 ≤ xs.length ∧
    ∀ r ∈ xs, First rs hidden b r := by
  obtain ⟨xs,nd,iff⟩ := takeAll rs (First rs hidden b)
  refine ⟨xs,nd,?_,fun _ h => ((iff _).mp h).2⟩
  have apart : ∀ x ∈ roots b, ∀ y ∈ roots b, y ∈ pair b x → x = y := by cases b <;> decide
  have ok := Strong.lower down e (roots b) (by cases b <;> decide)
    (fun a => val (pair b a)) (pairs b) apart xs
    (fun x hx r p => (iff _).mpr ⟨p.1,x,hx,p⟩)
  cases b <;> exact ok

private theorem twelve : ∃ xs : List (Clause Int B), xs.Nodup ∧ 12 ≤ xs.length ∧
    ∀ r ∈ xs, Third rs r := by
  obtain ⟨xs,nd,iff⟩ := takeAll rs (Third rs)
  refine ⟨xs,nd,?_,fun _ h => ((iff _).mp h).2⟩
  exact Panel.lower (pool := xs) valid down e (fun i r p => (iff r).mpr ⟨p.1,.inl ⟨i,p⟩⟩)
    extra (by decide) (val full) (model_ok (by decide +kernel : model laws full = true))
    holes (fun r m on g => (iff r).mpr ⟨m,.inr ⟨m,on,g⟩⟩)




/-- 选出二十条互异的候选律。与其他清单合并时，逐个触发模型核实 Far 即可。 -/
theorem choose : ∃ xs : List (Clause Int B),
    xs.Nodup ∧ xs.length = 20 ∧ ∀ r ∈ xs, Own rs r := by
  obtain ⟨xs,nx,lx,x⟩ := four e true
  obtain ⟨ys,ny,ly,y⟩ := four e false
  obtain ⟨zs,nz,lz,z⟩ := twelve e
  have both : (xs ++ ys).Nodup :=
    List.nodup_append.mpr ⟨nx,ny,fun a m b h eq => first_two e (x a m) (eq ▸ y b h)⟩
  have nd : (xs ++ ys ++ zs).Nodup := by
    refine List.nodup_append.mpr ⟨both,nz,?_⟩
    rintro a ha b hb rfl
    exact (List.mem_append.mp ha).elim
      (fun m => first_three e (x _ m) (z _ hb)) (fun m => first_three e (y _ m) (z _ hb))
  refine ⟨(xs ++ ys ++ zs).take 20,nd.sublist (List.take_sublist _ _),?_,?_⟩
  · rw [List.length_take,List.length_append,List.length_append]
    omega
  intro r hr
  rcases List.mem_append.mp (List.mem_of_mem_take hr) with h|h
  · exact (List.mem_append.mp h).elim (fun m => first_own e (x _ m))
      (fun m => first_own e (y _ m))
  · exact third_own e (z _ h)

end MedicalHarness.Unified.LayerCosts.Private20
