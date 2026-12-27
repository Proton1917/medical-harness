import MedicalHarness.Application.Decision

/-! 两棵树分别读“符合原题且成立”和“符合原题且不成立”。
    共享节点可展开为树。读数按固定次序增加，同一位置在一条路径中至多读一次。 -/
namespace MedicalHarness.Application.Certificate

open MedicalHarness.Global MedicalHarness.Application

inductive Test where
  | leaf (value : Bool)
  | split (i : Nat) (lo hi : Test)

abbrev Row := Nat → Bool
abbrev Evidence := Nat → Option Bool

def run (x : Row) : Test → Bool
  | .leaf b => b
  | .split i lo hi => if x i then run x hi else run x lo

def ordered : Test → Nat → Prop
  | .leaf _, _ => True
  | .split i l h, n => n ≤ i ∧ ordered l (i+1) ∧ ordered h (i+1)

def fits (e : Evidence) (x : Row) := ∀ i v, e i = some v → x i = v

/-- e 未记此位时，须同时排掉两支；明给时只排所选的那一支。 -/
def cut (e : Evidence) : Test → Prop
  | .leaf b => b = false
  | .split i l h => (e i = some true ∨ cut e l) ∧ (e i = some false ∨ cut e h)

private theorem suffix {n : Nat} {t : Test} (ht : ordered t n) {x y : Row}
    (same : ∀ i, n ≤ i → x i = y i) : run x t = run y t := by
  induction t generalizing n with
  | leaf => rfl
  | split i l h il ih =>
    obtain ⟨le,lo,hi⟩ := ht
    have tail : ∀ j, i + 1 ≤ j → x j = y j := fun j hj => same j (by omega)
    simp only [run,same i le,il lo tail,ih hi tail]

private theorem replace {e : Evidence} {x : Row} (f : fits e x) (i : Nat) (b : Bool)
    (allow : e i ≠ some (!b)) :
    fits e (fun j => if j = i then b else x j) := by
  intro j v h
  by_cases k : j = i
  · subst j
    cases b <;> cases v <;> simp_all
  · simpa only [if_neg k] using f j v h

/-- 可达性既不丢掉补全，也不借两次不同的补全验证同一个命题。 -/
theorem witness_iff (e : Evidence) {n : Nat} (t : Test) (ht : ordered t n) :
    (∃ x, fits e x ∧ run x t = true) ↔ ¬cut e t := by
  induction t generalizing n with
  | leaf b =>
    have total : fits e (fun i => (e i).getD false) := by
      intro i v h
      simp [h]
    cases b
    · simp [run,cut]
    · exact iff_of_true ⟨_,total,rfl⟩ (by simp [cut])
  | split i l h il ih =>
    obtain ⟨_,lo,hi⟩ := ht
    constructor
    · rintro ⟨x,f,ok⟩ ⟨a,b⟩
      cases val : x i
      · exact (il lo).mp ⟨x,f,by simpa [run,val] using ok⟩
          (a.resolve_left fun k => Bool.false_ne_true (val.symm.trans (f i true k)))
      · exact (ih hi).mp ⟨x,f,by simpa [run,val] using ok⟩
          (b.resolve_left fun k => Bool.false_ne_true ((f i false k).symm.trans val))
    · have alternatives {A B : Prop} : ¬(A ∧ B) ↔ ¬A ∨ ¬B := by grind
      simp only [cut,alternatives,not_or]
      rintro (⟨allow,m⟩|⟨allow,m⟩)
      · obtain ⟨x,f,ok⟩ := (il lo).mpr m
        refine ⟨_,replace f i false allow,?_⟩
        simp only [run]
        exact (suffix lo (y:=x) (fun j hj => if_neg (by omega))).trans ok
      · obtain ⟨x,f,ok⟩ := (ih hi).mpr m
        refine ⟨_,replace f i true allow,?_⟩
        simp only [run]
        exact (suffix hi (y:=x) (fun j hj => if_neg (by omega))).trans ok

variable (T : Row → Prop) (P : Row → Prop)

def Forces (e : Evidence) :=
  Decision.shared (fun x => T x ∧ fits e x) (fun x (_ : Unit) => P x) ()

/-- 先保留正例，再排除反例。若输入相抵，两根都不可达，不能判必然。 -/
theorem exact (e : Evidence) (yes no : Test) (oy : ordered yes 0) (on : ordered no 0)
    (positive : ∀ x, run x yes = true ↔ T x ∧ P x)
    (negative : ∀ x, run x no = true ↔ T x ∧ ¬P x) :
    Forces T P e ↔ ¬cut e yes ∧ cut e no := by
  have neg : cut e no ↔ ¬∃ x, fits e x ∧ run x no = true := by
    rw [witness_iff e no on,Classical.not_not]
  rw [←witness_iff e yes oy,neg]
  constructor
  · rintro ⟨⟨x,t,f⟩,all⟩
    refine ⟨⟨x,f,(positive x).mpr ⟨t,all x ⟨t,f⟩⟩⟩,?_⟩
    rintro ⟨y,g,b⟩
    exact ((negative y).mp b).2 (all y ⟨((negative y).mp b).1,g⟩)
  · rintro ⟨⟨x,f,b⟩,none⟩
    exact ⟨⟨x,((positive x).mp b).1,f⟩,fun y h => Classical.byContradiction fun n =>
      none ⟨y,h.2,(negative y).mpr ⟨h.1,n⟩⟩⟩

def part (s t : Evidence) := ∀ i v, s i = some v → t i = some v
def erase (e : Evidence) (i : Nat) : Evidence := fun j => if j = i then none else e j

/-- 对任意已足够的补证，包含极小恰当逐个撤项都有反向完整见证。
    在给定 T 中工作，撤去的是新增项，不能改动 T 内的原病史与共参。 -/
theorem deletion (e : Evidence) (h : Forces T P e) :
    (∀ d, part d e → Forces T P d → part e d) ↔
    ∀ i v, e i = some v → ∃ x, T x ∧ fits (erase e i) x ∧ ¬P x := by
  obtain ⟨z,t,f⟩ := h.1
  constructor
  · intro minimal i v hv
    have sub : part (erase e i) e := by
      intro j w hw
      by_cases eq : j = i
      · simp [erase,eq] at hw
      · simpa [erase,eq] using hw
    apply Classical.byContradiction
    intro miss
    have good : Forces T P (erase e i) :=
      ⟨⟨z,t,fun j w r => f j w (sub j w r)⟩,fun x r => Classical.byContradiction fun n =>
        miss ⟨x,r.1,r.2,n⟩⟩
    have bad := minimal _ sub good i v hv
    simp [erase] at bad
  · intro test d sub force i v hv
    by_cases p : d i = none
    · obtain ⟨x,tx,fx,n⟩ := test i v hv
      apply (n (force.2 x ⟨tx,?_⟩)).elim
      intro j w eq
      by_cases same : j = i
      · simp [same,p] at eq
      · exact fx j w (by simpa [erase,same] using sub j w eq)
    · obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp p
      exact hw.trans ((sub i w hw).symm.trans hv)

end MedicalHarness.Application.Certificate
