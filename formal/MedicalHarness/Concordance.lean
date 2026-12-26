import MedicalHarness.Evidence
import MedicalHarness.Studies.SWCore
import MedicalHarness.Studies.LSMoreCore
import MedicalHarness.Studies.NJCore
import MedicalHarness.Studies.SHCore
import MedicalHarness.Studies.JGReason
import MedicalHarness.Studies.WBCore
import MedicalHarness.Studies.BC346

/-! 分书表示保留各自的限定语。以下对应只消去表的表示差别，不连通不同书的术语。 -/
namespace MedicalHarness.Concordance
open MedicalHarness.Evidence MedicalHarness.Studies

def swRules (rs : List SWCore.Rule) :=
  rs.map fun r => (⟨r.needs,r.gives⟩ : Rule SWCore.Fact SWCore.Fact)

theorem sw_valid (rs : List SWCore.Rule) (xs : List SWCore.Fact) (m : SWCore.Fact → Prop) :
    Valid (swRules rs) xs m ↔ SWCore.Valid rs xs m := by
  simp [Valid,swRules,Supported,SWCore.Valid]

theorem sw_exact (rs : List SWCore.Rule) (xs : List SWCore.Fact) (f : SWCore.Fact) :
    f ∈ derive (swRules rs) xs ↔ f ∈ SWCore.run rs xs := by
  rw [derives_iff, ← SWCore.entails]
  simp only [sw_valid]

theorem ls_exact (rs : List LSMore.Case) (xs : List String) (j : LSMore.Judgment) :
    j ∈ LSMore.answers rs xs ↔ ∀ m, Valid (rs.map LSMore.Case.rule) xs m → m j :=
  derives_iff _ _ _

/-- 一行多项输出逐项取证，不增设反向推导。 -/
def njRules (rs : NJCore.Table) : List (Rule String String) :=
  rs.flatMap fun r => r.2.map fun out => ⟨r.1,out⟩

theorem nj_exact (rs : NJCore.Table) (xs : NJCore.Terms) (s : String) :
    s ∈ derive (njRules rs) xs ↔ s ∈ NJCore.applyTable rs xs := by
  rw [NJCore.exact_inputs]
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hr
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,hz,rfl⟩ := List.mem_map.mp hy
    exact ⟨b,hb,fun _ hx => (applies_iff _ _).mp yes _ hx,hz⟩
  · rintro ⟨b,hb,hx,hy⟩
    refine List.mem_map.mpr ⟨⟨b.1,s⟩,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨s,hy,rfl⟩⟩
    · exact (applies_iff _ _).mpr fun _ h => hx h

/-- 伤寒一支内为若干组，组内任选其一。只取有见证的组作公共前提。 -/
def hitGroups (r : SHCore.Branch) (s : SHCore.Supply) :=
  (List.range r.groups.length).filter fun i =>
    (List.range r.groups[i]!.length).any fun j => s i j

def shRule (r : SHCore.Branch) : Rule Nat String := ⟨List.range r.groups.length,r.claim⟩

theorem sh_exact (r : SHCore.Branch) (s : SHCore.Supply) :
    applies (shRule r) (hitGroups r s) = true ↔ SHCore.fires r s = true := by
  rw [applies_iff, SHCore.exactTest]
  simp [Supported, shRule, hitGroups, SHCore.Sufficient]
  exact ⟨fun h i hi => (h i hi).2, fun h i hi => ⟨hi,h i hi⟩⟩

theorem jg_exact (bs : List JGCore.Branch) (xs : JGCore.Context) (s : String) :
    s ∈ derive (JGReason.rules bs) xs ↔ JGCore.Supports bs xs s := by
  rw [derives_iff,JGReason.exact]

def wbRules (p : WBCore.Path) : List (Rule String String) :=
  p.options.map fun out => ⟨p.needs, out⟩

/-- 导出的对象是有文字依据的选项，不表示诸项同时实施。 -/
theorem wb_exact (p : WBCore.Path) (xs : List String) (a : String) :
    a ∈ derive (wbRules p) xs ↔ a ∈ WBCore.answers p xs := by
  rw [WBCore.answers_iff]
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hr
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp mem
    exact ⟨(applies_iff _ _).mp yes,hm⟩
  · rintro ⟨req,out⟩
    exact List.mem_map.mpr ⟨⟨p.needs,a⟩,List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨a,out,rfl⟩,(applies_iff _ _).mpr req⟩,rfl⟩

open BCCore
def bcRules (ds : List Drug) : List (Rule Unit Claim) :=
  ds.flatMap fun d => d.claims.map fun c => ⟨[],c⟩

theorem bc_exact (ds : List Drug) (q : Claim) :
    q ∈ derive (bcRules ds) [] ↔ ∀ m, Fits ds m → m q := by
  rw [strict_iff]
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨d,hd,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hr).1
    obtain ⟨_,hq,rfl⟩ := List.mem_map.mp hs
    exact ⟨d,hd,hq⟩
  · rintro ⟨d,hd,hq⟩
    exact List.mem_map.mpr ⟨⟨[],q⟩,List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,rfl⟩,rfl⟩

end MedicalHarness.Concordance
