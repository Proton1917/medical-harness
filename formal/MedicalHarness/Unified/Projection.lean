import MedicalHarness.Global.Solver.Options

/-! 单一已绑定记录的精确投影。文字的正反是“模型有无这一项”。
    与原表所记的医学明否分开，后者在 A 中使用另一个有符号的键。 -/
namespace MedicalHarness.Unified.Projection

open Global Global.Joint Global.Solver.Options

variable {A : Type}

abbrev Clause (A : Type) := A → Bool → Prop
abbrev System (A : Type) := Clause A → Prop

def sat (m : A → Prop) (c : Clause A) :=
  ∃ a b, c a b ∧ (m a ↔ b = true)

def models (s : System A) (m : A → Prop) := ∀ c, s c → sat m c

def taut (c : Clause A) := ∃ a, c a true ∧ c a false

def untouched (x : A) (c : Clause A) := ∀ b, ¬c x b

def merge (x : A) (c d : Clause A) : Clause A :=
  fun a b => a ≠ x ∧ (c a b ∨ d a b)

/-- 同时保留原表中不含 x 的全部行，以及所有正负两侧能合成的非恒真行。 -/
def remove (x : A) (s : System A) : System A :=
  fun e => ¬taut e ∧ ((s e ∧ untouched x e) ∨ ∃ c d, s c ∧ ¬taut c ∧ c x true ∧
                            s d ∧ ¬taut d ∧ d x false ∧ e = merge x c d)

def outside (x : A) (m : A → Prop) (c : Clause A) :=
  ∃ a b, a ≠ x ∧ c a b ∧ (m a ↔ b = true)

def demand (x : A) (s : System A) (m : A → Prop) :=
  ∃ c, s c ∧ ¬taut c ∧ c x true ∧ ¬outside x m c

/-- 只在某个正子句除本位外无人见证时才取此项。 -/
def supply (x : A) (s : System A) (m : A → Prop) (a : A) :=
  (a = x ∧ demand x s m) ∨ (a ≠ x ∧ m a)

theorem same {x a : A} {s : System A} {m : A → Prop} (h : a ≠ x) :
    supply x s m a ↔ m a := by simp [supply,h]

theorem always {m : A → Prop} {c : Clause A} (h : taut c) : sat m c := by
  obtain ⟨a,p,n⟩ := h
  by_cases y : m a
  · exact ⟨a,true,p,by simp [y]⟩
  · exact ⟨a,false,n,by simp [y]⟩

theorem resolve {m : A → Prop} {x : A} {c d : Clause A}
    (p : sat m c) (n : sat m d) (u : ¬taut c) (v : ¬taut d)
    (pc : c x true) (nd : d x false) : sat m (merge x c d) := by
  obtain ⟨a,b,ha,ok⟩ := p
  obtain ⟨a',b',hb,ok'⟩ := n
  by_cases r : a = x
  · subst a
    by_cases t : a' = x
    · subst a'
      cases b
      · exact False.elim (u ⟨x,pc,ha⟩)
      cases b'
      · exact False.elim (Bool.noConfusion (ok'.mp (ok.mpr rfl)))
      · exact False.elim (v ⟨x,hb,nd⟩)
    · exact ⟨a',b',⟨t,.inr hb⟩,ok'⟩
  · exact ⟨a,b,⟨r,.inl ha⟩,ok⟩

theorem forward (x : A) (s : System A) (m : A → Prop)
    (ok : models s m) : models (remove x s) m := by
  rintro _ ⟨_,⟨h,_⟩|⟨c,d,sc,uc,h,sd,ud,k,rfl⟩⟩
  · exact ok _ h
  · exact resolve (ok c sc) (ok d sd) uc ud h k

theorem backwards (x : A) (s : System A) (m : A → Prop)
    (ok : models (remove x s) m) : models s (supply x s m) := by
  intro c sc
  by_cases uc : taut c
  · exact always uc
  by_cases hit : outside x m c
  · obtain ⟨a,b,h,p,t⟩ := hit
    exact ⟨a,b,p,(same h).trans t⟩
  by_cases p : c x true
  · exact ⟨x,true,p,by simp [supply,show demand x s m from ⟨c,sc,uc,p,hit⟩]⟩
  by_cases n : c x false
  · have no : ¬demand x s m := by
      rintro ⟨d,sd,ud,hd,empty⟩
      have mixed : sat m (merge x d c) := by
        by_cases t : taut (merge x d c)
        · exact always t
        · exact ok _ ⟨t,.inr ⟨d,c,sd,ud,hd,sc,uc,n,rfl⟩⟩
      obtain ⟨a,b,⟨h,w⟩,k⟩ := mixed
      exact w.elim (fun y => empty ⟨a,b,h,y,k⟩) (fun y => hit ⟨a,b,h,y,k⟩)
    exact ⟨x,false,n,by simp [supply,no]⟩
  · have untouchedHere : untouched x c := by rintro (_|_) <;> assumption
    obtain ⟨a,b,h,t⟩ := ok c ⟨uc,.inl ⟨sc,untouchedHere⟩⟩
    exact False.elim (hit ⟨a,b,fun e => untouchedHere b (e ▸ h),h,t⟩)

def project (s : System A) : List A → System A
  | [] => s
  | x :: xs => project (remove x s) xs

def restore (s : System A) : List A → (A → Prop) → A → Prop
  | [],m => m
  | x :: xs,m => supply x s (restore (remove x s) xs m)

theorem construction (s : System A) (xs : List A) (m : A → Prop)
    (ok : models (project s xs) m) : models s (restore s xs m) ∧
    ∀ a, a ∉ xs → (restore s xs m a ↔ m a) := by
  induction xs generalizing s with
  | nil => exact ⟨ok,fun _ _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨h,g⟩ := ih (remove x s) ok
    refine ⟨backwards x s _ h,?_⟩
    intro a outsideList
    simp only [List.mem_cons,not_or] at outsideList
    exact (same outsideList.1).trans (g a outsideList.2)

/-- 任意一组问题联合比较，适用于未列入消元表的原子所能决定的全部谓词。 -/
theorem exact {Y : Type} (s : System A) (xs : List A) (q : (A → Prop) → Y)
    (respects : ∀ u v, (∀ a, a ∉ xs → (u a ↔ v a)) → q u = q v) (y : Y) :
    (∃ m, models s m ∧ q m = y) ↔ (∃ m, models (project s xs) m ∧ q m = y) := by
  constructor
  · rintro ⟨m,h,rfl⟩
    refine ⟨m,?_,rfl⟩
    clear respects
    induction xs generalizing s with
    | nil => exact h
    | cons x xs ih => exact ih _ (forward x s m h)
  · rintro ⟨m,h,rfl⟩
    obtain ⟨r,e⟩ := construction s xs m h
    exact ⟨_,r,respects _ _ e⟩

/-- “日次”和“方本”在核实过的表中没有正后件；遇到别的表必须重新检查。 -/
def neverPositive (s : System A) (a : A) := ∀ c, s c → ¬c a true

theorem negative_step {s : System A} {a : A} (h : neverPositive s a) (x : A) :
    neverPositive (remove x s) a := by
  rintro _ ⟨_,⟨sc,_⟩|⟨c,d,hc,_,_,hd,_,_,rfl⟩⟩
  · exact h _ sc
  · exact fun p => p.2.elim (h _ hc) (h _ hd)

theorem no_invention (s : System A) (xs : List A) (m : A → Prop)
    {a : A} (neg : neverPositive s a) (gone : a ∈ xs) : ¬restore s xs m a := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp gone with rfl | later
    · rintro (⟨_,c,sc,_,pos,_⟩|⟨h,_⟩)
      · exact neg c sc pos
      · exact h rfl
    · by_cases h : a = x
      · subst x
        rintro (⟨_,c,sc,_,pos,_⟩|⟨k,_⟩)
        · exact neg c sc pos
        · exact k rfl
      · exact fun t => ih _ (negative_step neg x) later ((same h).mp t)

def rule (r : Law A) : Clause A :=
  fun a b => (b = false ∧ a ∈ r.needs) ∨ (b = true ∧ r.gives = some a)

theorem rule_iff (v : A → Prop) (r : Law A) : sat v (rule r) ↔ obey v r := by
  classical
  constructor
  · rintro ⟨a,b,⟨rfl,h⟩|⟨rfl,h⟩,t⟩ ready
    · exact False.elim (Bool.noConfusion (t.mp (ready a h)))
    · exact ⟨a,h,t.mpr rfl⟩
  · intro ok
    by_cases h : contains v r.needs
    · obtain ⟨a,g,m⟩ := ok h
      exact ⟨a,true,.inr ⟨rfl,g⟩,by simp [m]⟩
    · unfold contains at h
      obtain ⟨a,n,e⟩ : ∃ a ∈ r.needs, ¬v a := by
        exact Classical.byContradiction fun no => h fun a ha =>
          Classical.byContradiction fun neg => no ⟨a,ha,neg⟩
      exact ⟨a,false,.inl ⟨rfl,n⟩,by simp [e]⟩

def members (o : Choice) : Clause Int :=
  fun a b => (b = false ∧ a = o.trigger) ∨ (b = true ∧ ∃ p ∈ o.members, p.1 = a)

theorem members_iff (m : Int → Prop) (o : Choice)
    (disjoint : ∀ p ∈ o.members, m p.1 → ¬m p.2) :
    sat m (members o) ↔ realizes m o := by
  constructor
  · rintro ⟨a,b,⟨rfl,rfl⟩|⟨rfl,p,h,rfl⟩,v⟩ active
    · exact False.elim (Bool.noConfusion (v.mp active))
    · exact ⟨p,h,v.mpr rfl,disjoint _ h (v.mpr rfl)⟩
  · intro h
    by_cases y : m o.trigger
    · obtain ⟨p,mem,k,_⟩ := h y
      exact ⟨_,true,.inr ⟨rfl,p,mem,rfl⟩,by simp [k]⟩
    · exact ⟨_,false,.inl ⟨rfl,rfl⟩,by simp [y]⟩

end MedicalHarness.Unified.Projection
