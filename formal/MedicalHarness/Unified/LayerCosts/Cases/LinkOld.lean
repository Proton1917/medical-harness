import MedicalHarness.Unified.LayerCosts.Cases.LinkCount
import MedicalHarness.Unified.LayerCosts.Cases.MData
import MedicalHarness.Unified.LayerCosts.Cases.TrioMenu
import MedicalHarness.Unified.LayerCosts.Cases.Replay27070
import MedicalHarness.Unified.LayerCosts.Cases.Six
import MedicalHarness.Unified.LayerCosts.Cases.DualCases
import MedicalHarness.Unified.LayerCosts.Cases.TwoInputsLink

/-! 用同一份实表逐项核对五组可能占用的普通位置。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite SupportPath

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}

/-- 三个反模型同时排除多项要求。 -/
def masks : List Terms :=
  [[-38446,-35099,-33774,-6434,721,1469,2503,3289,3515,16562,23592,26891,31900,33721,
    33836,33966,34120,34667,35651,35713,35863,35982,36231,38031,38153,38154,38155,
    38156,38162,38164,38489,38498,38500,38501,38622,58183,58215],
   [-38446,-35099,721,5533,8409,16561,16562,31900,33957,33966,34927,35114,35651,35746,
    35863,35864,35865,37764,38031,38162,38164,40696,45640,48727,49494,49685,55777,55778,
    55791,59103,59106,59108],
   [-721,16561,33957,37764,37777,45640,48727,49494,49685,55777,55778,55791]]

set_option maxHeartbeats 2000000 in
theorem masks_ok : ∀ v ∈ masks, source (val v) := by
  have good : masks.all (model laws) = true := by decide +kernel
  exact fun v hv => model_ok (List.all_eq_true.mp good v hv)

def oldArm (p : M409.Point) : Arm :=
  ⟨p.top,p.w, if p.key = 0 then [some p.head] else [none,some p.head],[],[],[]⟩

private theorem on_old (e : Exact rs source Replay.consistent hidden) {p : M409.Point}
    {r : Rule B} (paid : p.Paid rs r) (h : p.head ≠ 0) :
    Pays source rs (oldArm p).range r := by
  have back : p.probe.insert = some p.head := by simp [M409.Point.probe,h]
  have eq : put p.probe.point p.head = val p.top := by
    funext x
    simp [put,M409.Point.probe,val,M409.Point.top,or_comm]
  have ok := paid.good.2.2.2 _ (Or.inl ⟨_,back,rfl⟩)
  have hit : contains (ext rs (put p.probe.point p.head)) r.needs :=
    body.mpr ⟨fun x hx => Or.inl (paid.pays.1.1 x hx),paid.pays.2 _ back⟩
  obtain ⟨z,g,_⟩ := e.model ok r paid.mem hit
  have shape := paid.pays.1.2
  rw [g] at shape
  rw [eq] at ok hit
  refine ⟨paid.mem,ok,hit,paid.pays.1.1,⟨z,g,?_,by simp [Arm.range,oldArm]⟩,
    by simp [Arm.range,oldArm],by simp [Arm.range,oldArm]⟩
  cases z with
  | inl x =>
    have same : p.head = x := shape.2.1 _ back
    by_cases k : p.key = 0 <;> simp [Arm.range,oldArm,kind,k,same]
  | inr x =>
    obtain ⟨a,⟨neq,_⟩,_⟩ := shape
    simp [Arm.range,oldArm,kind,neq]

def plausible (p : M409.Point) (a : Arm) : Bool :=
  (p.key == 0 || a.allowed.contains p.key) &&
  (p.key != 0 || a.gives.contains (some p.head)) &&
  (if p.head == 0 then a.reads.all (fun q => q.any p.w.contains)
   else !(check masks a (oldArm p)))

theorem overlap_possible (e : Exact rs source Replay.consistent hidden)
    {p : M409.Point} {a : Arm} {r : Rule B} (old : p.Paid rs r) (hit : Pays source rs a.range r) :
    plausible p a = true := by
  have shape := old.pays.1.2
  obtain ⟨z,eq,g,_⟩ := hit.output
  rw [eq] at shape
  simp only [plausible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases nz : p.key = 0
    · exact .inl nz
    right
    cases z with
    | inl x => exact hit.inputs _ (shape.2.2 _ ⟨nz,rfl⟩)
    | inr x =>
      obtain ⟨i,⟨_,same⟩,m⟩ := shape
      exact same ▸ hit.inputs i m
  · by_cases nz : p.key = 0
    · right
      have live : p.head ≠ 0 := by
        intro zero
        obtain ⟨v,near⟩ := old.good.2.2.1
        simp [Probe.near,M409.Point.probe,nz,zero] at near
      cases z with
      | inl x =>
        have same : p.head=x := shape.2.1 _ (by simp [M409.Point.probe,live])
        exact same.symm ▸ g
      | inr x =>
        obtain ⟨i,⟨n,_⟩,_⟩ := shape
        exact (n nz).elim
    exact .inl (by simpa using nz)
  · split
    · apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨x,hx,m⟩ := hit.required (val q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
      exact List.any_eq_true.mpr ⟨x,hx,List.contains_iff_mem.mpr (old.pays.1.1 x m)⟩
    · rename_i nz
      have exclusion : check masks a (oldArm p) ≠ true :=
        fun chk => Scope.separate e (check_ok masks_ok chk) hit (on_old e old nz) rfl
      simpa using exclusion

def configs : List (List Arm × List (List Nat)) := [
  (Trio.refined,Trio.menu),
  (areas[1]?.getD [],Replay27070.menu),
  (areas[2]?.getD [],Six.menu),
  (areas[3]?.getD [],Dual.menu),
  (areas[4]?.getD [],twoInputsMenu)]

def ruleFits (i : Nat) (a : Arm) (allow : List Nat) :=
  !(plausible (M409.row i) a) || allow.contains i

def forAll (test : Arm → List Nat → Bool) (ls : List Arm) (qs : List (List Nat)) : Bool :=
  (ls.zipIdx).all fun pair => test pair.1 (qs[pair.2]?.getD [])

def scan (i : Nat) := configs.all fun q => forAll (ruleFits i) q.1 q.2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem scanned : M409.ids.all scan = true := by decide +kernel

end MedicalHarness.Unified.LayerCosts.Link
