import MedicalHarness.Research
import MedicalHarness.Studies.BC000
import MedicalHarness.Studies.SW74D

namespace MedicalHarness.Studies.X08
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
/-- 品级是条目属性。君臣使按分别主病、佐君、应臣的职责取值。
    “佐君”是臣的职责，不能据此把佐位并入臣。 -/
inductive Tier where
  | upper | middle | lower
  deriving DecidableEq

inductive Duty where
  | principal | support | respond | assist
  deriving DecidableEq

def gradeTitle : Tier → Duty → Bool
  | .upper,.principal | .middle,.support | .lower,.respond | .lower,.assist => true
  | _,_ => false

def tier (i : Nat) : Tier := if i < 120 then .upper else if i < 240 then .middle else .lower

/-- 两个十一位方例，第二方仅调换君与使。 -/
def recipe : Bool → List Nat
  | true => [0,120,121,240,241,242,243,244,245,246,247]
  | false => [243,120,121,240,241,242,0,244,245,246,247]

def duties : List Duty :=
  [.principal,.support,.support,.assist,.assist,.assist,.respond,.respond,.respond,.respond,.respond]

def countRoles : BC000.Roles :=
  ⟨duties.count .principal,duties.count .support,duties.count .assist,duties.count .respond⟩

def serves (f : Bool) (i : Nat) (r : Duty) := (recipe f |>.zip duties).contains (i,r)

theorem feasible (f : Bool) : BC000.First countRoles ∧ BC000.size countRoles = 11 ∧
    (recipe f).length = duties.length ∧ (recipe f).Nodup ∧
    (recipe f).all (· < 365) := by
  cases f <;> unfold BC000.First <;> decide

theorem swap : tier 0 = .upper ∧ serves true 0 .principal ∧
    ¬serves false 0 .principal ∧ serves false 0 .respond ∧
    tier 243 = .lower ∧ serves false 243 .principal := by decide

/-- 在单个方位上考察所有品级与职责组合。其他位置可由不同药补齐。 -/
def tiers := [Tier.upper,.middle,.lower]
def roles := [Duty.principal,.support,.assist,.respond]

def exampleId : Tier → Nat
  | .upper => 4
  | .middle => 130
  | .lower => 250

def placed (g : Tier) (r : Duty) :=
  (recipe true).set (duties.idxOf r) (exampleId g)

def realized (g : Tier) (r : Duty) : Bool :=
  let xs := placed g r
  decide (tier (exampleId g) = g ∧ xs.Nodup ∧ xs.length = duties.length ∧
    exampleId g < 365) && (xs.zip duties).contains (exampleId g,r)

theorem any_slot (g : Tier) (r : Duty) : realized g r := by
  cases g <;> cases r <;> decide

theorem neither_direction (g : Tier) (r : Duty) :
    (∃ d ∈ roles, d ≠ r ∧ realized g d) ∧
    (∃ k ∈ tiers, k ≠ g ∧ realized k r) := by
  cases g <;> cases r <;> simp [roles,tiers,any_slot]

theorem uniqueness_requires_link {D F : Type} (grade : D → Tier) (role : F → D → Duty)
    (assign : Tier → Duty) (law : ∀ f i, role f i = assign (grade i))
    (f k : F) (i : D) : role f i = role k i :=
  (law f i).trans (law k i).symm

def label : Duty → String
  | .principal => "君"
  | .support => "臣"
  | .assist => "佐"
  | .respond => "使"

open SWCore in
theorem by_function :
    ∀ f r, (f,r) ∈ [("主病","君"),("佐君","臣"),("应臣","使")] →
      ∀ m, Valid SW74D.rules [⟨.function,f⟩] m → m ⟨.role,r⟩ := by
  intro f r h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact SW74D.lord.1
  · exact SW74D.minister.1
  · exact SW74D.envoy.1

open SWCore in
theorem by_grade :
    OpenAt SW74D.rules [⟨.kind,"上品"⟩] ⟨.role,"君"⟩ ∧
    OpenAt SW74D.rules [⟨.kind,"中品"⟩] ⟨.role,"臣"⟩ ∧
    OpenAt SW74D.rules [⟨.kind,"下品"⟩] ⟨.role,"使"⟩ :=
  ⟨SW74D.lord.2,SW74D.minister.2,SW74D.envoy.2⟩

def findings : List Finding := [
  ⟨"X08.roles","固定药物品级能唯一指定每方中的职责吗？",
    [⟨"BC000",5,"上藥一百二十種為君"⟩,⟨"BC000",6,"中藥一百二十種為臣"⟩,
      ⟨"BC000",7,"下藥一百二十五種為佐、使"⟩,⟨"BC000",9,"一君、二臣、三佐、五使"⟩,
      ⟨"SW74D",1984,"主病之謂君，佐君之謂臣，應臣之謂使，非上下三品之謂也"⟩],
    ["品级按本草序录零起下标分段。方中职责按主病、佐君、应臣分别记，另保留佐位。","两方只取序录第一种人数，药物下标与职责的搭配是逻辑实例，未指定真实处方。"],
    "同一上品在两个满足人数约束的方例中分任君与使，下品也可在模型中任君。另有十二个逐位替换例覆盖三品与四种职责的每一种搭配，两个方向均无法唯一确定。若另假设一张固定的品级到职责函数，才由此推出跨方不变。",
    .refuted,[``by_function,``by_grade,``feasible,``swap,``any_slot,``neither_direction,``uniqueness_requires_link],
    obj [("functions",strings ["主病","佐君","应臣"]),("roles",strings (duties.map label)),("grade_titles",rows (tiers.map fun g =>
      strings ((roles.filter (gradeTitle g)).map label))),("recipes",rows ([true,false].map fun f =>
      array ((recipe f).map num)))]⟩]

end MedicalHarness.Studies.X08
