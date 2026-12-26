import MedicalHarness.Global.Books.Materials
import MedicalHarness.Studies.SH08E

/-! 同一观察允许多类判断并存。以症候或诊名定位本草主治，
不把查到的主治当成患者所患、已服方药或已发生的结果。 -/
namespace MedicalHarness.Global.Books.BC.States
open MedicalHarness.Studies MedicalHarness.Studies.BCCore

structure Observation where
  episode : Episode
  instant : Nat
  deriving DecidableEq

def Lookup (sameMeaning : Prop) (observed : Observation → String → Prop)
    (current source : Observation) (term : String) (rows : List Drug) (q : Claim) :=
  sameMeaning ∧ current = source ∧ observed source term ∧
  Records rows q ∧ q.kind = .indication ∧ q.term = term

def stone : Claim := ⟨61,.main,"石龍蒭",.indication,"","","小便不利"⟩
def insect : Claim := ⟨357,.main,"衣魚",.indication,"","","小便不利"⟩

theorem aligned_iff (on : Prop) (seen : Observation → String → Prop) (x y : Observation) :
    (Lookup on seen x y "小便不利" BC046.rows stone ∧
     Lookup on seen x y "小便不利" BC346.rows insect) ↔
    on ∧ x = y ∧ seen y "小便不利" := by
  have h : Records BC046.rows stone := (has_iff _ _).mp (by decide)
  have i : Records BC346.rows insect := (has_iff _ _).mp (by decide)
  exact ⟨fun ⟨⟨a,b,c,_⟩,_⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ =>
    ⟨⟨a,b,c,h,rfl,rfl⟩,⟨a,b,c,i,rfl,rfl⟩⟩⟩

def flower : Claim := ⟨162,.main,"款冬花",.indication,"","","咳逆上氣"⟩

theorem separate_iff (on : Prop) (seen : Observation → String → Prop)
    (o : Observation) (t : String) :
    Lookup on seen o o t BC161.rows flower ↔
      on ∧ seen o t ∧ t = "咳逆上氣" := by
  have h : Records BC161.rows flower := (has_iff _ _).mp (by decide)
  exact ⟨fun ⟨a,_,s,_,_,e⟩ => ⟨a,s,e.symm⟩,fun ⟨a,s,e⟩ => ⟨a,rfl,s,h,rfl,e.symm⟩⟩

/-- 《素问》足厥阴疟例可兼有小便不利、如癃状和非癃。
本草有同症条目不能反推病名，也不能移作利小便功效。 -/
theorem no_reverse (o : Observation) :
    ∃ seen : Observation → String → Prop,
      Lookup True seen o o "小便不利" BC046.rows stone ∧
      seen o "如癃狀" ∧ ¬seen o "癃" ∧
      ¬Lookup True seen o o "小便不利" BC046.rows ⟨53,.part,"其根",.effect,"","利","小便"⟩ := by
  let seen := fun i t => i = o ∧ (t = "小便不利" ∨ t = "如癃狀")
  refine ⟨seen,((aligned_iff True seen o o).mpr ⟨trivial,rfl,rfl,.inl rfl⟩).1,
    ⟨rfl,.inr rfl⟩,by simp [seen],?_⟩
  rintro ⟨_,_,_,_,bad,_⟩
  contradiction

/-- 两条方证的其余条件各自保留，既有共同观察，也有不能互推的两侧反例。 -/
def eligible (s : String → Prop) (terms : List String) := ∀ t ∈ terms, s t

def sh := ["太阳病","发汗后","脉浮","小便不利","微热","消渴"]
def jg := ["虚劳","腰痛","少腹拘急","小便不利"]

theorem class_overlap : ∃ s, eligible s sh ∧ eligible s jg ∧ ¬s "已服五苓散" :=
  ⟨fun t => t ∈ sh ++ jg,fun _ h => List.mem_append_left _ h,
    fun _ h => List.mem_append_right _ h,by decide⟩

theorem formula_limit :
    (∃ s, s "小便不利" ∧ ¬eligible s sh ∧ ¬eligible s jg) ∧
    (∃ s, eligible s sh ∧ ¬eligible s jg) ∧
    (∃ s, eligible s jg ∧ ¬eligible s sh) :=
  ⟨⟨(· = "小便不利"),rfl,fun h => (by decide : "太阳病" ≠ "小便不利") (h _ (by decide)),
       fun h => (by decide : "虚劳" ≠ "小便不利") (h _ (by decide))⟩,
   ⟨(· ∈ sh),fun _ h => h,fun h => (by decide : "虚劳" ∉ sh) (h _ (by decide))⟩,
   ⟨(· ∈ jg),fun _ h => h,fun h => (by decide : "太阳病" ∉ jg) (h _ (by decide))⟩⟩

def song := SH08E.formulas[0].drugs
def jin := JGMore.formsJG15[0].drugs
def warm := WBMoreRecipes2.form02C[2].entries.map (·.drug)

theorem shared_columns :
    song.map (·.raw) = jin.map (·.raw) ∧
    song.map (·.wording) ≠ jin.map (·.wording) ∧
    (song.map (·.raw)).take 2 = (warm.map (·.raw)).take 2 ∧
    warm.map (·.raw) = ["茵陳蒿","梔子","生大黃"] ∧
    (song.map (·.wording))[0]? = some "茵陳蒿（六兩）" ∧
    (warm.map (·.wording))[0]? = some "茵陳蒿（六錢）" := by decide

/-- 吴氏自述只能作为本次对照的引文。即使给齐病程和例外证据，
复脉汤的记述仍不决定所比较患者是否服药。 -/
def inScope (yes no : String → Prop) :=
  (yes "风温" ∨ yes "温热") ∧ yes "气复浮肿" ∧ yes "愈后阳气暴复" ∧
  yes "阴仍亏" ∧ no "暑温" ∧ no "湿温"

theorem reported_only (yes no : String → Prop) (ok : inScope yes no)
    (o : Observation) (used : Prop) :
    ∃ history : Observation → Prop, inScope yes no ∧ (history o ↔ used) :=
  ⟨fun x => x = o ∧ used,ok,by simp⟩

end MedicalHarness.Global.Books.BC.States
