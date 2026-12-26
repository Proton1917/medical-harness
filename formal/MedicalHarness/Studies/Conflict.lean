import MedicalHarness.Studies.X01
import MedicalHarness.Studies.X04
import MedicalHarness.Studies.X05
import MedicalHarness.Studies.X06

/-! 固定分书解释后，比较可单独撤去的附加条件。相容见证必须满足所有保留项。
最小指按包含关系，不能由此断言全书只有这一组冲突。 -/
namespace MedicalHarness.Studies.Conflict
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Prevention

structure Minimal {M I : Type} (base : M → Prop) (holds : M → I → Prop) : Prop where
  impossible : ∀ x, base x → (∀ k, holds x k) → False
  release : ∀ i, ∃ x, base x ∧ ∀ k, k ≠ i → holds x k

def feasible {M I : Type} (base : M → Prop) (holds : M → I → Prop) (keep : I → Prop) :=
  ∃ x, base x ∧ ∀ k, keep k → holds x k

theorem proper_iff {M I : Type} {base : M → Prop} {holds : M → I → Prop}
    (proof : Minimal base holds) (keep : I → Prop) :
    feasible base holds keep ↔ ∃ i, ¬ keep i := by
  classical
  constructor
  · rintro ⟨x,b,h⟩
    apply Classical.byContradiction
    intro none
    exact proof.impossible x b (fun i => h i (Classical.byContradiction fun p => none ⟨i,p⟩))
  · rintro ⟨i,off⟩
    obtain ⟨x,b,allBut⟩ := proof.release i
    exact ⟨x,b,fun j on => allBut j (fun e => off (e ▸ on))⟩

/-- 无需枚举模型。只检查保留开关是否覆盖整个最小集合。 -/
def conflict {I : Type} (domain : List I) (keep : I → Bool) := domain.all keep

theorem check_iff {M I : Type} {base : M → Prop} {holds : M → I → Prop}
    (proof : Minimal base holds) (domain : List I) (all : ∀ i, i ∈ domain)
    (keep : I → Bool) :
    conflict domain keep = true ↔ ¬feasible base holds (fun i => keep i = true) := by
  rw [proper_iff proof]
  simp [conflict,List.all_eq_true,all]

inductive Limit | season | strong | resistant | carry | equate deriving DecidableEq, Repr
open Limit

def context (j : JinAdvice) := Jingui liverOnly true 1 j
def conditions (j : JinAdvice) : Limit → Prop
  | season => j.seasonApplies
  | strong => j.spleenStrong
  | resistant => j.resistant
  | carry => nan.fortifyQi → j.fortify
  | equate => j.fortify → j.supplement

def relaxed (seasonal vigorous protectedFrom : Prop) : JinAdvice :=
  { ordinary with seasonApplies := seasonal, spleenStrong := vigorous, resistant := protectedFrom }

theorem notExcept (a b c : Prop) (h : ¬(a ∧ b ∧ c)) : context (relaxed a b c) :=
  ⟨liver_example,fun _ => .inl rfl,fun blocked _ => h blocked⟩

theorem transfer_core : Minimal context conditions := by
  constructor
  · intro j h full
    exact linked_conflict liverOnly true 1 nanjing_model h ⟨full season,full strong,full resistant⟩
      (full carry) (full equate)
  · intro i
    cases i
    · refine ⟨relaxed False True True, notExcept _ _ _ (by simp), ?_⟩
      intro k ne; cases k <;> simp_all [conditions,relaxed,ordinary,JinAdvice.fortify,JinAdvice.supplement]
    · refine ⟨relaxed True False True, notExcept _ _ _ (by simp), ?_⟩
      intro k ne; cases k <;> simp_all [conditions,relaxed,ordinary,JinAdvice.fortify,JinAdvice.supplement]
    · refine ⟨relaxed True True False, notExcept _ _ _ (by simp), ?_⟩
      intro k ne; cases k <;> simp_all [conditions,relaxed,ordinary,JinAdvice.fortify,JinAdvice.supplement]
    · refine ⟨withhold,jingui_model.2.1,?_⟩
      intro k ne; cases k <;> simp_all [conditions,withhold,JinAdvice.fortify,JinAdvice.supplement]
    · refine ⟨distinguish,different_actions_model.2.1,?_⟩
      intro k ne; cases k <;> simp_all [conditions,distinguish,JinAdvice.fortify]

def switches := [season,strong,resistant,carry,equate]

theorem trigger (keep : Limit → Bool) :
    conflict switches keep = true ↔ ¬feasible context conditions (fun i => keep i = true) :=
  check_iff transfer_core switches (by intro i; cases i <;> decide) keep

inductive Alignment | person | winter | cold | stored | shared deriving DecidableEq
open Alignment
structure Pair where
  c : SW03.Course
  d : SW03.Course
  year : Nat
  other : Nat

def seasons (p : Pair) := SW03.Seasons p.c ∧ SW03.Seasons p.d
def links (p : Pair) : Alignment → Prop
  | person => p.c = p.d
  | winter => p.year = p.other
  | cold => p.c.cold p.year
  | stored => p.d.stored p.other
  | shared => X05.linked p.c

theorem season_core : Minimal seasons links := by
  constructor
  · intro p ok h
    exact X05.aligned ok.1 (h person) (h winter) (h cold) (h stored) (h shared)
  · intro i
    have a := X05.separate_people.1
    have b := X05.separate_people.2
    cases i
    · refine ⟨⟨SW03.staggered,X05.keeper,0,0⟩,⟨a.1,b.1⟩,?_⟩
      intro k ne
      cases k
      · exact False.elim (ne rfl)
      · exact rfl
      · exact a.2.2
      · exact b.2.2
      · exact a.2.1
    · refine ⟨⟨SW03.staggered,SW03.staggered,0,4⟩,⟨a.1,a.1⟩,?_⟩
      intro k ne
      cases k
      · exact rfl
      · exact False.elim (ne rfl)
      · exact a.2.2
      · exact SW03.anotherYear.2.2.1
      · exact a.2.1
    · refine ⟨⟨X05.keeper,X05.keeper,0,0⟩,⟨b.1,b.1⟩,?_⟩
      intro k ne
      cases k
      · exact rfl
      · exact rfl
      · exact False.elim (ne rfl)
      · exact b.2.2
      · exact b.2.1
    · refine ⟨⟨SW03.staggered,SW03.staggered,0,0⟩,⟨a.1,a.1⟩,?_⟩
      intro k ne
      cases k
      · exact rfl
      · exact rfl
      · exact a.2.2
      · exact False.elim (ne rfl)
      · exact a.2.1
    · refine ⟨⟨SW03.separate,SW03.separate,0,0⟩,⟨SW03.witness.1,SW03.witness.1⟩,?_⟩
      intro k ne
      cases k
      · exact rfl
      · exact rfl
      · exact SW03.witness.2.1
      · exact SW03.witness.2.2
      · exact False.elim (ne rfl)

def seasonsList := [person,winter,cold,stored,shared]
theorem sameWinter (keep : Alignment → Bool) :
    conflict seasonsList keep = true ↔ ¬feasible seasons links (fun i => keep i = true) :=
  check_iff season_core seasonsList (by intro i; cases i <;> decide) keep

inductive Membership | damp | level | exclusive deriving DecidableEq

abbrev Taxonomy := (String → Nat → Prop) × X04.Cases
def inhabitedTables (t : Taxonomy) := NJ57.Populated t.1 ∧ X04.filled t.2
def correspondence (t : Taxonomy) : Membership → Prop
  | .damp => X04.dampLink t.1 t.2
  | .level => X04.levelLink t.1 t.2
  | .exclusive => ¬NJ57.overlap t.1

theorem taxonomy_core : Minimal inhabitedTables correspondence := by
  constructor
  · intro t ok full
    exact full .exclusive (X04.forced_overlap ok.1 (full .damp) (full .level))
  · intro i
    cases i with
    | damp =>
      refine ⟨(X04.split, X04.allAt 2),⟨X04.members.1,X04.members.2.2 2⟩,?_⟩
      intro k ne
      cases k
      · exact False.elim (ne rfl)
      · exact X04.links_open.2.1.2
      · exact X04.members.2.1
    | level =>
      refine ⟨(X04.split, X04.allAt 1),⟨X04.members.1,X04.members.2.2 1⟩,?_⟩
      intro k ne
      cases k
      · exact X04.links_open.1.1
      · exact False.elim (ne rfl)
      · exact X04.members.2.1
    | exclusive =>
      obtain ⟨n,w,hn,hw,a,b⟩ := X04.links_open.2.2
      refine ⟨(n,w),⟨hn,hw⟩,?_⟩
      intro k ne
      cases k
      · exact a
      · exact b
      · exact False.elim (ne rfl)

def membershipList : List Membership := [.damp,.level,.exclusive]
theorem classify (keep : Membership → Bool) :
    conflict membershipList keep = true ↔ ¬feasible inhabitedTables correspondence (fun i => keep i = true) :=
  check_iff taxonomy_core membershipList (by intro i; cases i <;> decide) keep

inductive Cause | spasm | stiff | initial | fromLabel | sole deriving DecidableEq
def coexist (s : X06.Case) := X06.Narrow s ∧ X06.Wu s
def causes (s : X06.Case) : Cause → Prop
  | .spasm => s.spasm
  | .stiff => s.stiff
  | .initial => s.acute
  | .fromLabel => X06.CauseLink s
  | .sole => X06.OnlyDamp s

def alternate : Cause → X06.Case
  | .spasm => ⟨False,True,True,False,False,False⟩
  | .stiff => X06.loose
  | .initial => X06.chronic
  | .fromLabel => X06.classification
  | .sole => X06.mixed

theorem alternatives (i : Cause) : coexist (alternate i) ∧
    ∀ k, k ≠ i → causes (alternate i) k := by
  cases i <;> constructor
  all_goals first
    | solve | simp [coexist,X06.Narrow,X06.Wu,alternate,X06.loose,X06.chronic,X06.mixed,X06.classification]
    | intro k ne
      cases k <;> simp_all [causes,alternate,X06.loose,X06.chronic,X06.mixed,X06.classification,
                            X06.OnlyDamp,X06.CauseLink]

theorem causes_core : Minimal coexist causes := by
  refine ⟨fun x bg all => X06.exclusive_conflict bg.1 bg.2 (all .fromLabel) (all .initial)
    (all .spasm) (all .stiff) (all .sole),fun i => ⟨alternate i,alternatives i⟩⟩

def causeList : List Cause := [.spasm,.stiff,.initial,.fromLabel,.sole]

theorem soleCause (keep : Cause → Bool) :
    conflict causeList keep = true ↔ ¬feasible coexist causes (fun i => keep i = true) :=
  check_iff causes_core causeList (by intro i; cases i <;> decide) keep

/-- 枚举额外前提的各个子集。判断其相容性使用已证的一般充要条件。 -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let rest := subsets xs; rest ++ rest.map (x :: ·)

theorem subset_count {α : Type} (xs : List α) : (subsets xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem subsets_cover {α : Type} (xs : List α) (keep : α → Bool) :
    xs.filter keep ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons a t ih =>
    simp only [subsets,List.filter_cons,List.mem_append]
    cases keep a
    · exact .inl ih
    · exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

def encode {I : Type} [DecidableEq I] (domain : List I) (name : I → String) : Json :=
  .obj [("premises",.strings (domain.map name)), ("trials",.array ((subsets domain).map fun on =>
    .obj [("active",.strings (on.map name)),("conflict",.flag (conflict domain on.contains))]))]

def results : List Nat :=
  [((subsets switches).countP fun p => conflict switches p.contains),
   ((subsets seasonsList).countP fun p => conflict seasonsList p.contains),
   ((subsets membershipList).countP fun p => conflict membershipList p.contains),
   ((subsets causeList).countP fun p => conflict causeList p.contains)]

theorem tally : results = [1,1,1,1] := by decide


def findings : List Finding := [
  ⟨"X01.minimum","实脾转用与勿补相冲突时，五项额外前提是否缺一不可？",
    [⟨"NJ77",422,"故先實其脾氣"⟩,⟨"JG01A",1502,"當先實脾，四季脾旺不受邪，即勿補之"⟩],
    ["固定《难经》所举病程与建议，按《金匮》例外之外才要求实脾的读法。",
     "分别开关时令适用、脾旺、不受邪、实脾气可转为实脾、实脾可转为补脾。未启用指不作要求。"],
    "在这个背景下，五项都启用才不可相容。前面三项任缺一项可以在例外之外，后两项任缺一项可让例外与两书建议并存。",
    .proved,[``transfer_core,``trigger,``notExcept,``proper_iff,``subset_count,``subsets_cover,``tally],
    encode switches (fun | .season => "时令适用" | .strong => "脾旺" | .resistant => "不受邪"
                         | .carry => "实脾气转实脾" | .equate => "实脾转补脾")⟩,
  ⟨"X04.minimum","湿温与温病的排他读法，和两项跨书归类能同时成立吗？",
    [⟨"NJ57",335,"有濕溫，有熱病，有溫病"⟩,⟨"WB01A",88,"有暑溫、有濕溫、有秋燥"⟩],
    ["各书各类先有实例。另加湿温可跨书转用、温病九类都计入《难经》的温病、两类互斥三个条件。"],
    "三个条件同时加入必有矛盾，去掉任意一个都有相容模型。仅凭各书的列举，不能把这个冲突归到原文。",
    .proved,[``taxonomy_core,``classify,``X04.forced_overlap,``proper_iff,``subsets_cover,``tally],
    encode membershipList (fun | .damp => "湿温对应" | .level => "九类归入温病"
                               | .exclusive => "难经湿温和温病互斥")⟩,
  ⟨"X05.minimum","冬伤而春温与藏精而春不病温的冲突，是否依赖所列每一项假设？",
    [⟨"SW03",82,"藏於精者，春不病溫"⟩,⟨"SW05",106,"冬傷於寒，春必溫病"⟩,
     ⟨"WB00B",28,"冬傷於寒，春必病溫"⟩,⟨"WB00B",31,"藏於精者，春不病溫"⟩],
    ["两套病程都满足无例外的季节读法。以病程记录相同来对齐人物，冬季编号另行对齐。",
     "温病与病温先作为不同谓词，只试温病推病温这一方向。"],
    "五项同时成立出现冲突。病程不对齐、冬季不同、未要求冬伤、未要求藏精或未打通两谓词时，均有满足其余全部前提的见证。",
    .proved,[``season_core,``sameWinter,``X05.aligned,``proper_iff,``subsets_cover,``tally],
    encode seasonsList (fun | .person => "病程对齐" | .winter => "同冬" | .cold => "冬伤于寒"
                            | .stored => "藏精" | .shared => "温病推出病温")⟩,
  ⟨"X06.minimum","痉兼项强归湿为什么会和初起湿痉兼风产生冲突？", X06.evidence,
    ["固定《素问》痉兼项强的窄读和《温病条辨》初起湿痉那一句。归湿、湿因和排除风因分开。",
     "检查痉、项强、初起、归湿即有湿因、有湿因即无风因五件事，不把单一病因当作默认前提。"],
    "只有这五项都要求时才冲突。保持前四项而放开唯一病因，湿因和风因就可以并存。其余四项也逐项有撤去后的相容模型。",
    .proved,[``causes_core,``alternatives,``soleCause,``X06.exclusive_conflict,``proper_iff,``subsets_cover,``tally],
    encode causeList (fun | .spasm => "痉" | .stiff => "项强" | .initial => "初起"
                          | .fromLabel => "归湿推出有湿因" | .sole => "有湿因即排除风因")⟩]

end MedicalHarness.Studies.Conflict
