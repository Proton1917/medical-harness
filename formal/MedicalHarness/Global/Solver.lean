import MedicalHarness.Global.Semantics.Formula

namespace MedicalHarness.Global.Solver

abbrev CNF (α : Type) := List (List (α × Bool))

def checkCNF {α : Type} (v : α → Bool) (cs : CNF α) : Bool :=
  cs.all fun c => c.any fun l => v l.1 == l.2

/-- 用分配律处理析取，不引入辅助变量。 -/
def distribute {α : Type} (p q : CNF α) : CNF α :=
  p.flatMap fun a => q.map fun b => a ++ b

theorem distribute_correct {α : Type} (v : α → Bool) (p q : CNF α) :
    checkCNF v (distribute p q) = (checkCNF v p || checkCNF v q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCNF, List.all_eq_true, distribute, List.mem_flatMap, List.mem_map,
    Bool.or_eq_true]
  constructor
  · intro h
    by_cases hp : ∀ c ∈ p, c.any (fun l => v l.1 == l.2) = true
    · exact Or.inl hp
    right
    intro b hb
    apply Classical.byContradiction
    intro hn
    apply hp
    intro a ha
    have ab := h (a ++ b) ⟨a, ha, b, hb, rfl⟩
    rw [List.any_append, Bool.or_eq_true] at ab
    exact ab.resolve_right hn
  · rintro h _ ⟨a, ha, b, hb, rfl⟩
    rw [List.any_append, Bool.or_eq_true]
    exact h.imp (· a ha) (· b hb)

/-- 符号表示要求当前子式为真或为假。 -/
def compile {α : Type} (g : Gate α) (sign : Bool := true) : CNF α :=
  match g with
  | .atom a => [[(a, sign)]]
  | .top => if sign then [] else [[]]
  | .bot => if sign then [[]] else []
  | .neg p => compile p (!sign)
  | .conj p q => if sign then compile p true ++ compile q true
                 else distribute (compile p false) (compile q false)
  | .disj p q => if sign then distribute (compile p true) (compile q true)
                 else compile p false ++ compile q false

theorem append_correct {α : Type} (v : α → Bool) (p q : CNF α) :
    checkCNF v (p ++ q) = (checkCNF v p && checkCNF v q) :=
  List.all_append

theorem compile_correct {α : Type} (v : α → Bool) (g : Gate α) (sign : Bool) :
    checkCNF v (compile g sign) = (g.eval v == sign) := by
  induction g generalizing sign with
  | atom a => cases sign <;> simp [compile, checkCNF, Gate.eval]
  | top | bot => cases sign <;> rfl
  | neg p ih => cases sign <;> simp [compile, ih, Gate.eval]
  | conj p q ih jh | disj p q ih jh =>
    cases sign <;> simp [compile, distribute_correct, append_correct, ih, jh, Gate.eval]

theorem models_preserved {α : Type} (v : α → Bool) (g : Gate α) :
    checkCNF v (compile g) = g.eval v := by
  simp [compile_correct]

theorem formula_models {α : Type} (v : α → Bool) (p : Formula α) :
    checkCNF v (compile p.compile) = true ↔ p.Holds (reflectVal v) := by
  rw [models_preserved, Formula.compile_iff]

theorem formula_projection {α : Type} (p : Formula α) :
    ExactProjection (fun w => p.Holds w)
      (fun v => checkCNF v (compile p.compile) = true) reflectVal := by
  simp only [models_preserved]
  exact p.exact_projection

def Satisfiable (cs : CNF Nat) : Prop := ∃ v, checkCNF v cs = true

theorem witness (cs : CNF Nat) (bits : Nat) (ok : checkCNF (Nat.testBit bits) cs = true) :
    Satisfiable cs :=
  ⟨Nat.testBit bits, ok⟩

/-- 叶指向原表中被当前路径否定的子句。先假后真，两个分支均需验证。
长链中允许跳过已不再引用的前缀，此后索引相对剩余表。 -/
inductive Tree where
  | leaf (index : Nat)
  | skip (count : Nat) (rest : Tree)
  | split (key : Nat) (low high : Tree)
  deriving Repr

def replay (cs : CNF Nat) (path : List (Nat × Bool)) : Tree → Bool
  | .skip n t => replay (cs.drop n) path t
  | .leaf i =>
    match cs[i]? with
    | none => false
    | some c => c.all fun l => path.contains (l.1, !l.2)
  | .split k l r =>
    replay cs ((k, false) :: path) l && replay cs ((k, true) :: path) r

theorem replay_sound (cs : CNF Nat) (path : List (Nat × Bool)) (t : Tree)
    (ok : replay cs path t = true) (v : Nat → Bool)
    (agree : ∀ l ∈ path, v l.1 = l.2) : checkCNF v cs ≠ true := by
  induction t generalizing path cs with
  | skip n t ih =>
    intro h
    exact ih _ _ ok agree (List.all_eq_true.mpr fun c hc =>
      List.all_eq_true.mp h c (List.mem_of_mem_drop hc))
  | leaf i =>
    rw [replay] at ok
    split at ok
    · contradiction
    · rename_i c h
      intro hv
      have pos := List.all_eq_true.mp hv c (List.mem_of_getElem? h)
      obtain ⟨l, hl, he⟩ := List.any_eq_true.mp pos
      have neg := agree (l.1, !l.2) (List.contains_iff_mem.mp (List.all_eq_true.mp ok l hl))
      change v l.1 = !l.2 at neg
      rw [neg] at he
      cases l.2 <;> simp_all
  | split k l r il ir =>
    rw [replay, Bool.and_eq_true] at ok
    cases hk : v k with
    | false =>
      apply il _ _ ok.1
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hk
      · exact agree x h
    | true =>
      apply ir _ _ ok.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hk
      · exact agree x h

theorem refute (cs : CNF Nat) (t : Tree) (ok : replay cs [] t = true) :
    ¬ Satisfiable cs := by
  rintro ⟨v, hv⟩
  exact replay_sound cs [] t ok v (by simp) hv

/-- 固定组永远启用，可选组共享选择函数。 -/
abbrev Family := List (Option Nat × CNF Nat)

def select (gs : Family) (e : Nat → Bool) : CNF Nat :=
  gs.flatMap fun (k, cs) => if k.all e then cs else []

theorem select_mono {gs : Family} {e f : Nat → Bool}
    (sub : ∀ k, e k = true → f k = true) : select gs e ⊆ select gs f := by
  intro c h
  obtain ⟨⟨k, cs⟩, hg, hc⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨(k, cs), hg, ?_⟩
  cases k with
  | none => exact hc
  | some k =>
    cases h : e k with
    | false => simp [h] at hc
    | true => simpa [h, sub k h] using hc

theorem sat_subset {xs ys : CNF Nat} (sub : xs ⊆ ys) :
    Satisfiable ys → Satisfiable xs := by
  rintro ⟨v, hv⟩
  exact ⟨v, List.all_eq_true.mpr fun c hc => List.all_eq_true.mp hv c (sub hc)⟩

/-- 上界有完整见证即可覆盖子集。下界已反证即可覆盖超集。 -/
inductive Cover where
  | fits (bits : Nat)
  | impossible (t : Tree)
  | branch (key : Nat) (low high : Cover)
  deriving Repr

def Cover.answer (e : Nat → Bool) : Cover → Bool
  | .fits _ => true
  | .impossible _ => false
  | .branch k l r => if e k then r.answer e else l.answer e

def validate (gs : Family) (yes no : List Nat) : Cover → Bool
  | .fits bits => checkCNF (Nat.testBit bits) (select gs fun k => !no.contains k)
  | .impossible t => replay (select gs yes.contains) [] t
  | .branch k l r => validate gs yes (k :: no) l && validate gs (k :: yes) no r

theorem validate_exact (gs : Family) (yes no : List Nat) (t : Cover)
    (ok : validate gs yes no t = true) (e : Nat → Bool)
    (pos : ∀ k ∈ yes, e k = true) (neg : ∀ k ∈ no, e k = false) :
    Satisfiable (select gs e) ↔ t.answer e = true := by
  induction t generalizing yes no with
  | fits bits =>
    refine ⟨fun _ => rfl, fun _ => sat_subset (select_mono ?_) (witness _ bits ok)⟩
    intro k hk
    have absent : k ∉ no := fun h => Bool.noConfusion (hk.symm.trans (neg k h))
    simp [absent]
  | impossible t =>
    suffices h : ¬ Satisfiable (select gs e) by simp [Cover.answer, h]
    intro hs
    exact refute _ t ok (sat_subset
      (select_mono fun k hk => pos k (List.contains_iff_mem.mp hk)) hs)
  | branch k l r il ir =>
    rw [validate, Bool.and_eq_true] at ok
    cases hk : e k
    · simp only [Cover.answer, hk, Bool.false_eq_true, if_false]
      apply il yes (k :: no) ok.1 pos
      simpa using And.intro hk neg
    · simp only [Cover.answer, hk, if_true]
      apply ir (k :: yes) no ok.2 _ neg
      simpa using And.intro hk pos

theorem cover_exact (gs : Family) (t : Cover) (ok : validate gs [] [] t = true)
    (e : Nat → Bool) : Satisfiable (select gs e) ↔ t.answer e = true :=
  validate_exact gs [] [] t ok e (by simp) (by simp)

def mask : List Nat → Nat
  | [] => 0
  | k :: ks => 2 ^ k ||| mask ks

theorem mask_member {k : Nat} {ks : List Nat} (h : k ∈ ks) :
    (mask ks).testBit k = true := by
  induction ks with
  | nil => contradiction
  | cons j js ih =>
    rw [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (ih hm)

def support (cs : CNF Nat) : Nat := mask (cs.flatMap fun c => c.map Prod.fst)

theorem support_mem {cs : CNF Nat} {c : List (Nat × Bool)} {l : Nat × Bool}
    (hc : c ∈ cs) (hl : l ∈ c) : (support cs).testBit l.1 = true :=
  mask_member (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)

theorem same_on_support {cs : CNF Nat} {v w : Nat → Bool}
    (eq : ∀ k, (support cs).testBit k = true → v k = w k)
    (h : checkCNF v cs = true) : checkCNF w cs = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
  rw [eq l.1 (support_mem hc hl)] at hit
  exact List.any_eq_true.mpr ⟨l, hl, hit⟩

/-- 只要两侧对共享原子的赋值一致，就能合成同一赋值。 -/
theorem combine {xs ys : CNF Nat} {v w : Nat → Bool}
    (hx : checkCNF v xs = true) (hy : checkCNF w ys = true)
    (agree : ∀ k, (support xs).testBit k = true → (support ys).testBit k = true → v k = w k) :
    Satisfiable (xs ++ ys) := by
  let u := fun k => if (support xs).testBit k then v k else w k
  refine ⟨u, ?_⟩
  rw [append_correct, Bool.and_eq_true]
  refine ⟨same_on_support (fun k hk => by simp [u,hk]) hx, same_on_support ?_ hy⟩
  intro k hk
  by_cases h : (support xs).testBit k = true
  · simp [u, h, agree k h hk]
  · simp [u, h]

theorem independent_iff (xs ys : CNF Nat)
    (sep : support xs &&& support ys = 0) :
    Satisfiable (xs ++ ys) ↔ Satisfiable xs ∧ Satisfiable ys := by
  constructor
  · rintro ⟨v, hv⟩
    rw [append_correct, Bool.and_eq_true] at hv
    exact ⟨⟨v, hv.1⟩, ⟨v, hv.2⟩⟩
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    apply combine hv hw
    intro k hk hl
    have bad := Nat.testBit_and (support xs) (support ys) k
    simp [sep, hk, hl] at bad

theorem mask_only {k : Nat} {ks : List Nat} (h : (mask ks).testBit k = true) :
    k ∈ ks := by
  induction ks with
  | nil => simp [mask] at h
  | cons j js ih =>
    rw [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h
    rcases h with hd | ht
    · exact List.mem_cons.mpr (Or.inl (of_decide_eq_true hd).symm)
    · exact List.mem_cons.mpr (Or.inr (ih ht))

theorem support_subset {xs ys : CNF Nat} (sub : xs ⊆ ys) (k : Nat)
    (h : (support xs).testBit k = true) : (support ys).testBit k = true := by
  obtain ⟨c, hc, hk⟩ := List.mem_flatMap.mp (mask_only h)
  exact mask_member (List.mem_flatMap.mpr ⟨c, sub hc, hk⟩)

abbrev Blocks := List (Family × Cover)

def joint (bs : Blocks) (e : Nat → Bool) : CNF Nat :=
  bs.flatMap fun b => select b.1 e

def allOn : Nat → Bool := fun _ => true

def validateAll : Blocks → Bool
  | [] => true
  | (gs, t) :: rest =>
    validate gs [] [] t && validateAll rest &&
    ((support (select gs allOn) &&& support (joint rest allOn)) == 0)

/-- 检查全部开关打开时仍不共享原子，再对任意一份开关赋值重建单一模型。 -/
theorem joint_exact (bs : Blocks) (ok : validateAll bs = true) (e : Nat → Bool) :
    Satisfiable (joint bs e) ↔ bs.all (fun b => b.2.answer e) = true := by
  induction bs with
  | nil => exact ⟨fun _ => rfl, fun _ => ⟨allOn, rfl⟩⟩
  | cons b rest ih =>
    obtain ⟨gs, t⟩ := b
    rw [validateAll, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    change Satisfiable (select gs e ++ joint rest e) ↔
      (t.answer e && rest.all (fun b => b.2.answer e)) = true
    rw [Bool.and_eq_true, ← cover_exact gs t ok.1.1, ← ih ok.1.2]
    constructor
    · rintro ⟨v, hv⟩
      rw [append_correct, Bool.and_eq_true] at hv
      exact ⟨⟨v, hv.1⟩, ⟨v, hv.2⟩⟩
    · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
      apply combine hv hw
      intro k hk hl
      have sub : ∀ f : Family, select f e ⊆ select f allOn :=
        fun _ => select_mono fun _ _ => rfl
      have ext : joint rest e ⊆ joint rest allOn := by
        intro c hc
        obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hc
        exact List.mem_flatMap.mpr ⟨b, hb, sub _ hm⟩
      have bad := Nat.testBit_and (support (select gs allOn)) (support (joint rest allOn)) k
      simp [ok.2, support_subset (sub gs) k hk, support_subset ext k hl] at bad

variable {α ι : Type}

/-- 相同的共享原子在所有输入上保留同一个键。 -/
def caseKey (shared : α → Bool) (i : ι) (x : α) : Option ι × α :=
  (if shared x then none else some i, x)

def caseCNF (shared : α → Bool) (domain : List ι) (cs : ι → CNF α) :
    CNF (Option ι × α) :=
  domain.flatMap fun i => (cs i).map fun c => c.map fun (x, b) => (caseKey shared i x, b)

theorem cases_iff (shared : α → Bool) (domain : List ι) (cs : ι → CNF α)
    (v : Option ι × α → Bool) :
    checkCNF v (caseCNF shared domain cs) = true ↔
    ∀ i ∈ domain, checkCNF (v ∘ caseKey shared i) (cs i) = true := by
  simp only [checkCNF, caseCNF, List.all_eq_true, List.mem_flatMap, List.mem_map]
  constructor
  · intro h i hi c hc
    have got := h _ ⟨i, hi, c, hc, rfl⟩
    simpa [List.any_map, Function.comp_def] using got
  · rintro h c ⟨i, hi, a, ha, rfl⟩
    simpa [List.any_map, Function.comp_def] using h i hi a ha

theorem cases_uniform (shared : α → Bool) (domain : List ι) (cs : ι → CNF α) :
    (∃ v, checkCNF v (caseCNF shared domain cs) = true) ↔
    Uniform (fun i => i ∈ domain) (fun (θ : α → Bool) i (h : α → Bool) =>
      checkCNF (fun x => if shared x then θ x else h x) (cs i) = true) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun x => v (none, x), fun i hi => ⟨fun x => v (some i, x), ?_⟩⟩
    have eq : (fun x => if shared x then v (none, x) else v (some i, x)) =
        v ∘ caseKey shared i := by
      funext x
      cases h : shared x <;> simp [caseKey, h]
    dsimp only
    rw [eq]
    exact (cases_iff shared domain cs v).mp hv i hi
  · classical
    rintro ⟨θ, good⟩
    let localValue := fun i => if hi : i ∈ domain then Classical.choose (good i hi) else θ
    let v : Option ι × α → Bool := fun (k, x) =>
      match k with
      | none => θ x
      | some i => localValue i x
    refine ⟨v, (cases_iff shared domain cs v).mpr ?_⟩
    intro i hi
    have eq : v ∘ caseKey shared i =
        (fun x => if shared x then θ x else Classical.choose (good i hi) x) := by
      funext x
      cases h : shared x <;> simp [caseKey, h, v, localValue, hi]
    rw [eq]
    exact Classical.choose_spec (good i hi)

end MedicalHarness.Global.Solver
