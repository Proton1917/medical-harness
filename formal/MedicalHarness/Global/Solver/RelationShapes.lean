import MedicalHarness.Global.Solver.Regions

/-! 同一观察域内的五种关系。交集和两个差集各自是否非空，均约束同一模型，
    不能把分别可行的模型拼接成一个域。 -/
namespace MedicalHarness.Global.Solver.RelationShapes
open MedicalHarness.Global.Solver.Regions
open MedicalHarness.Global.Interpretation.Regions

inductive Shape where
  | equal
  | leftStrict
  | rightStrict
  | overlap
  | disjoint
  deriving Repr, DecidableEq

def allShapes := [Shape.equal,.leftStrict,.rightStrict,.overlap,.disjoint]

structure Spec where
  needs : List SetBits
  banned : SetBits

def Spec.accepts (s : Spec) (pools : Pools) (m : Model) := Fits pools s.needs s.banned m

def impose (s : Spec) (zone : SetBits) (present : Bool) : Spec :=
  if present then ⟨zone::s.needs,s.banned⟩ else ⟨s.needs,s.banned ||| zone⟩

theorem impose_iff (s : Spec) (p : Pools) (m : Model) (z : SetBits) (present : Bool) :
    (impose s z present).accepts p m ↔
    s.accepts p m ∧ (if present then Hit m.2 z else ¬Hit m.2 z) := by
  cases present
  · exact avoid_domain p s.needs s.banned z m
  · exact add_domain p s.needs s.banned z m

/-- 依次取交集、左差、右差。非空的真包含必须同时保留一个公共点和一个差别点。 -/
def flags : Shape → Bool × Bool × Bool
  | .equal => (true,false,false)
  | .leftStrict => (true,false,true)
  | .rightStrict => (true,true,false)
  | .overlap => (true,true,true)
  | .disjoint => (false,true,true)

def pair (s : Spec) (x y : SetBits) (shape : Shape) : Spec :=
  let bits := flags shape
  let r := impose s (x &&& y) bits.1
  let r := impose r (without x y) bits.2.1
  impose r (without y x) bits.2.2

def relation (a b : Region Nat) : Shape → Prop
  | .equal => Overlap a b ∧ a = b
  | .leftStrict => Overlap a b ∧ Strict a b
  | .rightStrict => Overlap a b ∧ Strict b a
  | .overlap => ProperOverlap a b
  | .disjoint => Disjoint a b ∧ Outside a b ∧ Outside b a

theorem same_iff (a b : Region Nat) :
    a = b ↔ ¬Outside a b ∧ ¬Outside b a := by
  constructor
  · rintro rfl
    simp [Outside]
  · rintro ⟨h,k⟩
    exact funext fun x => propext ⟨fun ax => Classical.byContradiction fun n => h ⟨x,ax,n⟩,
                                  fun bx => Classical.byContradiction fun n => k ⟨x,bx,n⟩⟩

theorem pair_exact (s : Spec) (p : Pools) (m : Model) (x y : SetBits) (shape : Shape) :
    (pair s x y shape).accepts p m ↔
      s.accepts p m ∧ relation (concept m.2 x) (concept m.2 y) shape := by
  cases shape <;>
    simp only [pair,flags,impose_iff,if_true,Bool.false_eq_true,if_false,
      Regions.overlap_iff, Regions.outside_iff, relation,same_iff,Strict,
      ProperOverlap,disjoint_iff, Interpretation.Regions.outside_iff] <;> grind

def joint (s : Spec) (a b c : SetBits) (bc ab ac : Shape) :=
  pair (pair (pair s b c bc) a b ab) a c ac

def common (s : Spec) (p : Pools) (a b c : SetBits) (bc ab ac : Shape) (m : Model) :=
  s.accepts p m ∧
  relation (concept m.2 b) (concept m.2 c) bc ∧
  relation (concept m.2 a) (concept m.2 b) ab ∧
  relation (concept m.2 a) (concept m.2 c) ac

theorem joint_exact (s : Spec) (p : Pools) (a b c : SetBits) (bc ab ac : Shape) (m : Model) :
    (joint s a b c bc ab ac).accepts p m ↔ common s p a b c bc ab ac m := by
  simp only [joint,pair_exact,common,and_assoc]

def validate (s : Spec) (p : Pools) (a b c : SetBits) (bc ab ac : Shape) (answer : Option Model) :=
  let q := joint s a b c bc ab ac
  valid p q.needs q.banned answer

theorem checked (s : Spec) (p : Pools) (a b c : SetBits) (bc ab ac : Shape) (ans : Option Model)
    (ok : validate s p a b c bc ab ac ans) :
    (ans.isSome ↔ Possible (common s p a b c bc ab ac)) ∧
    (∀ m, ans = some m → common s p a b c bc ab ac m) := by
  have h := answer_exact p (joint s a b c bc ab ac).needs (joint s a b c bc ab ac).banned ans ok
  simp only [Possible,← joint_exact,Spec.accepts]
  exact h

/-- 真重叠的三份正见证在同一域内，且不能是同一个点。 -/
theorem three_witnesses (a b : Region Nat) (h : relation a b .overlap) :
    ∃ u v w, a u ∧ b u ∧ a v ∧ ¬b v ∧ b w ∧ ¬a w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨⟨u,ua,ub⟩,⟨v,va,vb⟩,⟨w,wb,wa⟩⟩ := h
  exact ⟨u,v,w,ua,ub,va,vb,wb,wa,fun e => vb (e ▸ ub),fun e => wa (e ▸ ua),fun e => wa (e ▸ va)⟩

theorem incompatible_equalities (a b c : Region Nat)
    (ab : relation a b .equal) (ac : relation a c .equal) :
    ¬relation b c .disjoint := by
  obtain ⟨⟨x,_,bx⟩,e⟩ := ab
  obtain ⟨_,f⟩ := ac
  exact fun h => h.1 x bx ((e.symm.trans f) ▸ bx)

/-- 无额外限定时 D₅₁=A；H6 再令 D₅₁=F。取 x 为浮紧、y 为浮数，
    或在有下后仍浮数的禁例时互换。三项假设只经明列的非空证据起作用。 -/
theorem forced_overlap {Ω : Type} {a x y f d i p ban : Region Ω}
    (scope : d = a) (width : d = f) (apart : Disjoint x y) (final : i = p)
    (positive : Included d i) (excluded : Disjoint ban p)
    (ex : Overlap x f) (ey : Overlap y f) (post : Overlap x ban) :
    ProperOverlap a x := by
  obtain ⟨u,xu,fu⟩ := ex
  obtain ⟨v,yv,fv⟩ := ey
  obtain ⟨w,xw,bw⟩ := post
  have eq : f = a := width.symm.trans scope
  refine ⟨⟨u,eq ▸ fu,xu⟩,⟨v,eq ▸ fv,fun xv => apart v xv yv⟩,⟨w,xw,?_⟩⟩
  intro aw
  exact excluded w bw (final ▸ positive w (scope.symm ▸ aw))

/-- 两类非空而互斥且均属于第三类，则各自相对于第三类均为真子域。 -/
theorem common_container {Ω : Type} {a b c : Region Ω}
    (hb : Included b a) (hc : Included c a) (apart : Disjoint b c)
    (ex : ∃ x, b x) (ey : ∃ y, c y) : Strict b a ∧ Strict c a := by
  obtain ⟨x,bx⟩ := ex
  obtain ⟨y,cy⟩ := ey
  exact ⟨⟨hb,y,hc y cy,fun by' => apart y by' cy⟩,⟨hc,x,hb x bx,apart x bx⟩⟩

end MedicalHarness.Global.Solver.RelationShapes
