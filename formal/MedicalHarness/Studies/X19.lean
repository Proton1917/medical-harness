import MedicalHarness.Studies.SWMore21
import MedicalHarness.Studies.LSMore
import MedicalHarness.Studies.Conflict

/-! 六经血气常数。三个表都沿用各篇的读法，另试元刻《灵枢》所见少阴异读。
仅在这些“多少”判断中比较两项的先后顺序，不从经名推出跨篇同值。 -/
namespace MedicalHarness.Studies.X19
open MedicalHarness.Research MedicalHarness.Export

def channels := [("太阳","太陽"),("少阳","少陽"),("阳明","陽明"),
                 ("少阴","少陰"),("厥阴","厥陰"),("太阴","太陰")]

def form : String → Option String
  | "多血少氣" | "多血少气" => some "多血少气"
  | "少血多气" | "多氣少血" | "多气少血" => some "少血多气"
  | "多血多氣" | "多气多血" => some "多血多气"
  | _ => none

def suwen := SWMore21.columnsRules.filterMap fun r => do
  guard (r.line == 518)
  let [⟨.subject,s⟩] := r.needs | none
  let ⟨.relation,t⟩ := r.gives | none
  pure (s,t)

def value (table : List (String × String)) (key : String) : Option String := do
  let [(_,v)] := table.filter (fun p => p.1 == key) | none
  form v

abbrev Row := String × String × String × String

def compare (alt : Bool) := channels.filterMap fun (s,raw) => do
  let a ← value suwen s
  let b ← value LSMore.amounts65 raw
  let c ← value LSMore.amounts78 raw
  pure ((s,a,if alt && s == "少阴" then "多血少气" else b,c) : Row)

def expected (alt : Bool) : List Row := [
  ("太阳","多血少气","多血少气","多血少气"),
  ("少阳","少血多气","少血多气","少血多气"),
  ("阳明","多血多气","多血多气","多血多气"),
  ("少阴","少血多气",if alt then "多血少气" else "少血多气","少血多气"),
  ("厥阴","多血少气","少血多气","多血少气"),
  ("太阴","少血多气","多血少气","多血少气")]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem from_tables (alt : Bool) :
    suwen.length = 6 ∧ LSMore.amounts65.length = 6 ∧ LSMore.amounts78.length = 6 ∧
    (channels.map Prod.fst).Nodup ∧ (channels.map Prod.snd).Nodup ∧
    compare alt = expected alt := by cases alt <;> decide

def disagrees (xs : List Row) :=
  (xs.filter (fun (_,a,b,c) => a != b || a != c)).map Prod.fst

def common (rows : List Row) (keep : String → Prop) :=
  ∃ f : String → String, ∀ r ∈ rows, keep r.1 →
    f r.1 = r.2.1 ∧ f r.1 = r.2.2.1 ∧ f r.1 = r.2.2.2

/-- 一般情形下首先保留篇别。只要求同一篇和同一经名有唯一读数。 -/
def localTables (xs : List Row) :=
  ∃ f g h : String → String, ∀ r ∈ xs,
    f r.1 = r.2.1 ∧ g r.1 = r.2.2.1 ∧ h r.1 = r.2.2.2

def get (xs : List Row) (v : Row → String) (k : String) :=
  ((xs.find? fun x => x.1 == k).map v).getD ""

theorem local_consistency (alt : Bool) : localTables (compare alt) := by
  rw [(from_tables alt).2.2.2.2.2]
  refine ⟨get (expected alt) (·.2.1), get (expected alt) (·.2.2.1),
          get (expected alt) (·.2.2.2),?_⟩
  cases alt <;> decide

theorem merged_iff (xs : List Row) (ok : localTables xs) (keep : String → Prop) :
    common xs keep ↔ ∀ s ∈ disagrees xs, ¬ keep s := by
  constructor
  · rintro ⟨f,h⟩ s hs selected
    obtain ⟨⟨k,a,b,c⟩,hit,rfl⟩ := List.mem_map.mp hs
    obtain ⟨mem,neq⟩ := List.mem_filter.mp hit
    obtain ⟨fa,fb,fc⟩ := h _ mem selected
    have ab : a = b := fa.symm.trans fb
    have ac : a = c := fa.symm.trans fc
    simp [← ab,← ac] at neq
  · rintro h
    obtain ⟨f,_,_,fits⟩ := ok
    refine ⟨f,?_⟩
    rintro ⟨s,a,b,c⟩ hit keepS
    have excluded : ¬(a != b || a != c) = true := by
      intro bad
      exact h s (List.mem_map.mpr ⟨(s,a,b,c),List.mem_filter.mpr ⟨hit,bad⟩,rfl⟩) keepS
    have eq : a = b ∧ a = c := by simpa using excluded
    have fa : f s = a := (fits _ hit).1
    exact ⟨fa,fa.trans eq.1,fa.trans eq.2⟩

theorem differences (alt : Bool) :
    disagrees (compare alt) = if alt then ["少阴","厥阴","太阴"] else ["厥阴","太阴"] := by
  rw [(from_tables alt).2.2.2.2.2]
  cases alt <;> decide

theorem subset_iff (alt : Bool) (keep : String → Prop) :
    common (compare alt) keep ↔
    ¬keep "厥阴" ∧ ¬keep "太阴" ∧ (alt = true → ¬keep "少阴") := by
  rw [merged_iff _ (local_consistency alt),differences]
  cases alt <;> simp [and_assoc,and_comm]

theorem all_impossible (alt : Bool) : ¬common (compare alt) (fun _ => True) :=
  fun h => ((subset_iff _ _).mp h).1 trivial

def subsets := Conflict.subsets (channels.map Prod.fst)

def passes (alt : Bool) (ks : List String) :=
  (disagrees (expected alt)).all fun s => !(ks.contains s)

theorem test_iff (alt : Bool) (ks : List String) :
    passes alt ks = true ↔ common (compare alt) (· ∈ ks) := by
  rw [merged_iff _ (local_consistency alt),(from_tables alt).2.2.2.2.2]
  simp [passes]

set_option maxHeartbeats 2000000 in
theorem tally : subsets.length = 64 ∧ subsets.Nodup ∧
    (subsets.filter (passes false)).length = 16 ∧
    (subsets.filter (passes true)).length = 8 := by decide

def details (alt : Bool) : Json := .obj [
  ("常数",.array ((compare alt).map fun (s,a,b,c) =>
    .obj [("经名",.str s),("血气形志",.str a),("五音五味",.str b),("九针论",.str c)])),
  ("分歧",.strings (disagrees (compare alt))),
  ("对齐",.array (subsets.map fun ks =>
    .obj [("同值范围",.strings ks),("相容",.flag (passes alt ks))]))]

def quotes : List Quote := [
  ⟨"SW21",518,"太陽常多血少氣，少陽常少血多氣，陽明常多氣多血，少陰常少血多氣，厥陰常多血少氣，太陰常多氣少血"⟩,
  ⟨"LS64",2733,"太陽常多血少氣，少陽常多氣少血，陽明常多血多氣，厥陰常多氣少血，少陰常多氣少血，太陰常多血少氣"⟩,
  ⟨"LS78",2849,"陽明多血多氣，太陽多血少氣，少陽多氣少血，太陰多血少氣，厥陰多血少氣，少陰多氣少血"⟩]

def findings : List Finding := [
  ⟨"X19.conflict","三篇的血气常数能否都由一个不分篇别的六经表给出？",quotes,
   ["只比较各篇所列经名和血气多少。少血多气与多气少血按两个分量逐个对齐，其他词义不随之互换。",
    "每篇各有自己的表。另加同经在三篇中均须取同一对值。"],
   "各篇分别有模型。合成同值表时，厥阴在五音五味与另两篇相反，太阴在血气形志与另两篇相反。仅要求其中任一经跨篇同值就矛盾。",
   .conflict,[``SWMore21.columnsRows,``LSMore.separate_amounts,``from_tables,``local_consistency,
     ``merged_iff,``differences,``all_impossible], details false⟩,
  ⟨"X19.selection","只在选定经名上要求同值，换用元刻《灵枢》所见少阴异读有何影响？",quotes,
   ["每经分别决定是否要求三篇同值。不要求同值时仍保留三条记录。",
    "仅把《五音五味》少阴换作元刻胡氏本的多血少气，文渊阁本《甲乙经》卷一第十六及《类经》卷三亦如此。CM042 的《甲乙经》另读，须按整段分本。"],
   "底本可在太阳、少阳、阳明、少阴四经任取子集，六十四组中十六组相容。换读后少阴也不能同值，只余八组相容。不能把《类经》的三阴皆反套在项目底本上。",
   .proved,[``from_tables,``local_consistency,``merged_iff,``subset_iff,``test_iff,``tally],
   details true⟩]

end MedicalHarness.Studies.X19
