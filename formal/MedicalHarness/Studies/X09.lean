import MedicalHarness.Research
import MedicalHarness.Studies.BC241
import MedicalHarness.Studies.SH08C

namespace MedicalHarness.Studies.X09
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
open SHFormula

def mainDrug := BC241.rows[6]'(by decide)
def large := (SH08C.formulas[0]'(by decide)).drugs
def small := (SH08C.formulas[1]'(by decide)).drugs

def names (xs : List Drug) := xs.map (·.raw)
def words (xs : List Drug) := xs.map (·.wording)

theorem compositions :
    large.length = 4 ∧ small.length = 3 ∧ names large = names small ++ ["芒硝"] ∧
    (words large).take 1 = ["大黃（四兩，酒洗）"] ∧ (words small).take 1 = (words large).take 1 ∧
    (words large)[1]? ≠ (words small)[1]? ∧ (words large)[2]? ≠ (words small)[2]? := by decide

def reference (enabled : Bool) (d : Drug) : Option Nat :=
  if enabled && d.raw == mainDrug.title then some mainDrug.number else none

theorem lookup (d : Drug) (enabled : Bool) :
    reference enabled d = some 247 ↔ enabled ∧ d.raw = "大黃" := by
  change (if enabled && d.raw == "大黃" then some (247 : Nat) else none) = _ ↔ _
  simp

theorem local_evidence :
    mainDrug.number = 247 ∧ mainDrug.title = "大黃" ∧
    ∀ xs ∈ [large,small], "大黃（四兩，酒洗）" ∈ words xs ∧
      xs.filterMap (reference true) = [247] ∧ xs.filterMap (reference false) = [] := by
  refine ⟨rfl,rfl,?_⟩
  intro xs h
  simp at h
  rcases h with rfl | rfl <;> decide

/-- 将手足汗出和腹大满不通取作各分支近句，其他各自的上文限定均已满足。
    不把“可与”转成必用，也不据此判断两支互斥。 -/
def major (limbs : Bool) := (SH08C.lastTests limbs false false).1
def minor (distended obstructed : Bool) := (SH08C.lastTests false distended obstructed).2

theorem different_cases :
    major true ∧ ¬minor true false ∧ minor true true ∧ ¬major false := by decide

theorem no_transfer :
    ¬(∀ a b c, (words large).head? = (words small).head? → (major a ↔ minor b c)) :=
  fun h => different_cases.2.1 ((h true true false rfl).mp different_cases.1)

/-- 保留每一条前置条件。证据齐备时才触发该条，不把禁令分支施于所有同药方。 -/
def branches := SH08C.readings.filter (·.line == 823)

theorem all_branches : branches.length = 4 ∧
    ∀ r ∈ branches, SHCore.fires r SHCore.firstOnly ∧
      ∀ i, i < r.groups.length → ¬SHCore.fires r (SHCore.withoutGroup i) :=
  ⟨rfl,fun r h => SH08C.branchModels r (List.mem_filter.mp h).1⟩

def trial (xs : List Drug) := obj [("words",strings (words xs)),
  ("display",strings (xs.map (·.display))),("linked",array (xs.map (fun d => optional num (reference true d)))),
  ("unlinked",array (xs.map (fun d => optional num (reference false d))))]

def findings : List Finding := [
  ⟨"X09.reference","本草主条和两张方中大黄如何对应？",
    [⟨"BC241",784,"二四七　大黃"⟩,⟨"BC241",785,"大黃。味苦，寒，無毒"⟩,
     ⟨"SH08C",825,"大黃（四兩，酒洗）　厚朴（半斤，炙，去皮）　枳實（五枚，炙）　芒硝（三合）"⟩,
     ⟨"SH08C",828,"大黃（四兩，酒洗）　厚朴（二兩，炙，去皮）　枳實（三枚，大者，炙）"⟩],
    ["只试两张方中同名大黄与第二百四十七条相接。药名、分量和制法分开比较。"],
    "两方各有一处四两酒洗大黄。撤去药名对应，两张方文仍各自成立。大方另有芒硝，厚朴、枳实的分量记法也有别。主条无毒不推出方药安全。",
    .proved,[``SH08C.differences,``compositions,``lookup,``local_evidence,``BC241.rhubarbRecorded3],
    obj [("major",trial large),("minor",trial small),("entry",num mainDrug.number)]⟩,
  ⟨"X09.scope","同有酒洗大黄能推出两条方证相同吗？",
    [⟨"SH08C",823,"有潮熱者，此外欲解，可攻裏也"⟩,
      ⟨"SH08C",823,"若汗多，微發熱惡寒者，外未解也，其熱不潮，未可與承氣湯"⟩,
      ⟨"SH08C",823,"手足濈然汗出者，此大便已鞕也，大承氣湯主之"⟩,
      ⟨"SH08C",823,"若腹大滿不通者，可與小承氣湯，微和胃氣，勿令致大泄下"⟩,
      ⟨"SH08C",825,"大黃（四兩，酒洗）"⟩,⟨"SH08C",828,"大黃（四兩，酒洗）"⟩],
    ["限阳明病与各支其余上文前提已满足的比较。取近句，手足汗出引出便硬，腹大满与不通合取。"],
    "固定大黄的用量和制法，仍有只满足其中一支近句的例子。未判定两方互斥或未可与分支的承接范围。",
    .refuted,[``all_branches,``different_cases,``no_transfer],
    obj [("branches",SHCore.branchData branches),("trials",rows ([(true,true,false),(false,true,true)].map fun (a,b,c) =>
      obj [("limb_sweat",flag a),("distended",flag b),("obstructed",flag c),
        ("major",flag (major a)),("minor",flag (minor b c))]))]⟩]

end MedicalHarness.Studies.X09
