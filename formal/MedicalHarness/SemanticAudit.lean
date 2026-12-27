import MedicalHarness.SemanticRecords
import MedicalHarness.Yangming
import MedicalHarness.Temporal
import MedicalHarness.Prevention
import MedicalHarness.Export.Exceptions
import MedicalHarness.Sources
import MedicalHarness.Vocabulary
import MedicalHarness.Global
import MedicalHarness.Unified
import MedicalHarness.Application
/-! 从反例和可消去的区分检查词义。等价只限于给定前提，不写回医学术语的定义。 -/
namespace MedicalHarness.SemanticAudit

section
open Yangming

/-- 丙删掉的 G → Y 能从 G → Z 和 Z → Y 恢复。两种读法选出的模型相同。 -/
theorem same_models_AC {α : Type u} (m : Terms α) : GroupA m ↔ GroupC m := by
  constructor
  · rintro ⟨zy, zg, gz, yg, _⟩
    exact ⟨zy, zg, gz, yg⟩
  · rintro ⟨zy, zg, gz, yg⟩
    exact ⟨zy, zg, gz, yg, fun x g => zy x (gz x g)⟩

/-- 乙和丁各自允许对方不允许的取值，同时满足二者恰好是甲。 -/
theorem distinct_readings {α : Type u} (m : Terms α) :
    (GroupA m ↔ GroupB m ∧ GroupD m) ∧
    (GroupB modelB ∧ ¬GroupD modelB) ∧ (GroupD modelD ∧ ¬GroupB modelD) := by
  refine ⟨?_, ⟨groupB_model.1, ?_⟩, groupD_model.1, ?_⟩
  · constructor
    · rintro ⟨zy, zg, gz, yg, gy⟩
      exact ⟨⟨zy, zg, yg, gy⟩, zy, zg, gz, gy⟩
    · rintro ⟨⟨zy, zg, yg, gy⟩, _, _, gz, _⟩
      exact ⟨zy, zg, gz, yg, gy⟩
  · intro d
    exact groupD_witness_not_g modelB d groupB_model.2.2.1 trivial
  · intro b
    exact Bool.false_ne_true (groupB_witness_g modelD b groupD_model.2.2.1)

end

section
open Temporal

/-- 已有两日示例中身热与发热同值。只改发热，仍满足第 182 至 184 条的阶段读法。 -/
theorem heat_terms_separable :
    ∃ h : History Unit, Reading h () 1 2 ∧ h.bodyHeat () 2 ∧ ¬h.fever () 2 := by
  let h : History Unit := { course 1 2 with fever := fun _ _ => False }
  obtain ⟨ext, ⟨_, later⟩, rest⟩ := two_day_model
  exact ⟨h, ⟨ext, ⟨⟨id, rfl⟩, later⟩, rest⟩, rfl, id⟩

end

section
open Prevention

/-- 《灵枢》两处“其次”共用评语，未盛与已衰仍是不同的对象。 -/
theorem shared_rank (rank : Window → Rank) (book : Lingshu rank) :
    rank .notYetStrong = rank .declining ∧ Window.notYetStrong ≠ .declining :=
  ⟨book.2.1.trans book.2.2.1.symm, fun bad => nomatch bad⟩

/-- 两书的对应仅限例外之外。把有条件的对应推广到所有情形会排除合法模型。 -/
theorem scoped_not_global :
    ∃ j, Nanjing liverOnly true 1 nan ∧ Jingui liverOnly true 1 j ∧
      Exception j ∧ ScopedLink nan j ∧ ¬(nan.fortifyQi → j.fortify) := by
  obtain ⟨na, _, ji, e, localLink, _, _⟩ := scoped_same_action_model
  exact ⟨withhold, na, ji, e, localLink, fun link => link na.2.1⟩

end

section
open Exceptions

/-- 九个分名的导出名称不能发生碰撞。 -/
theorem distinct_kind_labels : (roster.map Export.Exceptions.title).Nodup := by decide

/-- 同样没有触发本条的依据时，未提及与明文排除仍能区分。 -/
theorem silence_not_exclusion (mode : Timing) (x : Signs) (f : Formula) :
    ∃ s, Faithful s ∧ ¬ByFourth s mode .autumnDryness x f ∧
      ¬s.excludes .autumnDryness ∧ ¬ByFourth s mode .toxicWarmth x f ∧
      s.excludes .toxicWarmth := by
  have faithful := extension_faithful .silent
  refine ⟨extend .silent, faithful, ?_, ?_, excluded_cannot_trigger faithful rfl, rfl⟩
  · intro hit
    cases hit.1
  · intro bad
    cases bad

end

section
open MateriaMedica

/-- 不同等级以及“無毒”和“未记”的文字表示可区分。 -/
theorem distinct_wording (a b : Mark) : a.wording = b.wording ↔ a = b := by
  cases a <;> cases b <;> decide

/-- 未记的条目可往两边补值，明确否定的条目在主条口径下始终为否。 -/
theorem missing_not_negative (e : Entry) :
    (e.mark = .unrecorded →
      ∀ b : Bool, complete .byEntry (fun _ => b) e = b) ∧
    (e.mark = .nonToxic →
      ∀ fill, complete .byEntry fill e = false) := by
  constructor <;> intro h _ <;> unfold complete unresolved <;> rw [h] <;> rfl

end

/-! 数据检查。比较的是调用方给出的同一语境内的键，不能由词形自动决定词义。 -/

/-- 两个方向都核对，允许复用同一映射。Key 应包含所有会影响判断的限定。 -/
def conflict? {Key : Type} [BEq Key] [LawfulBEq Key] (links : List (String × Key)) :
    Option ((String × Key) × (String × Key)) :=
  links.findSome? fun a =>
    (links.find? fun b => (a.1 == b.1) != (a.2 == b.2)).map fun b => (a, b)

/-- 检查通过当且仅当表内任意两条的编号相同与完整键相同互相蕴含。 -/
theorem no_conflict_iff {Key : Type} [BEq Key] [LawfulBEq Key] (links : List (String × Key)) :
    conflict? links = none ↔ ∀ a ∈ links, ∀ b ∈ links, (a.1 = b.1 ↔ a.2 = b.2) := by
  have same (a b : String × Key) : ((a.1 == b.1) = (a.2 == b.2)) ↔
      (a.1 = b.1 ↔ a.2 = b.2) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp only [conflict?, List.findSome?_eq_none_iff, Option.map_eq_none_iff,
    List.find?_eq_none, Bool.not_eq_true, bne_eq_false_iff_eq, same]

-- 同一映射可以复用。同键拆号或同号混入“氣”的有无都应被检出。
section
open Prevention
#guard (conflict? [("實脾", fortifySpleen), ("實脾", fortifySpleen),
  ("實其脾氣", fortifySpleenQi), ("補脾", supplementSpleen)]).isNone
#guard (conflict? [("實脾", fortifySpleen), ("另編號", fortifySpleen)]).isSome
#guard (conflict? [("實脾", fortifySpleen), ("實脾", fortifySpleenQi)]).isSome
end

/-- 原文使用同一位置时复用引用。药名、出现次数及相同的证据短句都不作位置键。 -/
def checkCitations (corpus : Sources.Corpus) : IO Unit := do
  let cites := corpus.excerpts.map (·.cite) ++
    corpus.drugs.map (fun d => Sources.drugCitation d.entry)
  let links := cites.map fun c => (c.id, (c.book.title, c.first, c.last))
  if let some (a, b) := conflict? links then
    throw <| IO.userError s!"引文编号与原文位置有冲突。{repr a} 与 {repr b}"
  let unique := (cites.map (·.id)).eraseDups.length
  unless cites.length == unique do
    throw <| IO.userError "原文表里有重复的引文记录，应复用已有编号。"
  let marks := (corpus.drugs.map fun d =>
    let m := d.entry.mark
    (m.wording, (m.assertion, m.degree))).eraseDups
  if let some (a, b) := conflict? marks then
    throw <| IO.userError s!"毒性原词与肯否、程度的对应有冲突。{repr a} 与 {repr b}"
  let forms := (corpus.drugs.map (·.entry.evidence)).eraseDups.length
  IO.println s!"引文编号与原文位置一一对应，共 {unique} 处。毒性标注 {marks.length} 类，均可区分。"
  IO.println s!"下品 {corpus.drugs.length} 条有 {forms} 种证据短句，按出处保留。"

/-- 选取讨论过的一组检索词。命中仅供复核，不把它们定义成药性或视作同义词。 -/
def searchFragments : List String := ["利小便", "利水道", "通水道", "逐水", "小便不利"]

/-- 匹配检索片段后保留整个短句，避免把“利小便水道”截为“利小便”。 -/
def searchPhrases (body : String) (fragments : List String) : List String :=
  (body.splitToList fun c => "　，、。；".contains c).filter fun phrase =>
    fragments.any fun frag => !frag.isEmpty && phrase.contains frag

#guard searchPhrases "利小便水道，小便不利。" searchFragments == ["利小便水道", "小便不利"]

/-- 从 CM096 原文取三品编号主条，不把序录内的品目表当作第二份药条。 -/
def drugRows (txt : String) : List (String × String × String) :=
  (txt.splitOn "\n\n").filterMap fun block => do
    let [heading, body] := block.trimAscii.toString.splitOn "\n" | none
    let [number, title] := heading.splitOn "　" | none
    guard (!number.isEmpty && !title.isEmpty && !body.isEmpty &&
      number.toList.all fun c => "一二三四五六七八九十〇".contains c)
    return (number, title, body)

/-- 只统计短句所在的主条数。多次命中同一主条不增加其权重。 -/
def checkPhrases : IO Unit := do
  Vocabulary.check
  let txt ← IO.FS.readFile ("../" ++ Sources.Book.bencao.file)
  let rows := drugRows txt
  unless rows.length == 365 && (rows.map Prod.fst).eraseDups.length == 365 do
    throw <| IO.userError "本草主条编号缺失或重复，须复核分段。"
  let found := rows.filterMap fun (number, title, body) =>
    let words := (searchPhrases body searchFragments).eraseDups
    if words.isEmpty then none else some (number ++ " " ++ title, words)
  let forms := (found.flatMap Prod.snd).eraseDups
  let mut singles := 0
  for form in forms do
    let hits := found.filter fun row => row.2.contains form
    if let [(name, _)] := hits then
      singles := singles + 1
      IO.println s!"  「{form}」见 1 条（{name}）"
    else
      IO.println s!"  「{form}」见 {hits.length} 条"
  IO.println s!"本草检索样本覆盖 {rows.length} 条，命中 {found.length} 条，{forms.length} 种原词形中 {singles} 种仅见一条。频次不决定词义。"

section
open Semantics SemanticRecords Inventory Sources Export

/-- 仅比较同处、同层、同人、同主体、同时点且谓词与对象相同的两条。
肯否成对与规范语气相反分开筛选。 -/
def opposed : Mode → Mode → Bool
  | .stated, .denied | .denied, .stated
  | .forbidden, .advised | .advised, .forbidden
  | .forbidden, .permitted | .permitted, .forbidden => true
  | _, _ => false

def sameTarget (a b : Item) : Bool :=
  opposed a.claim.mode b.claim.mode &&
    decide (a.frame = b.frame) && a.claim.relation == b.claim.relation &&
    a.claim.value == b.claim.value

theorem modes_active (a b : Mode) (h : opposed a b = true) :
    a.assertive = true ∧ b.assertive = true := by
  cases a <;> cases b <;> first | contradiction | exact ⟨rfl,rfl⟩

def joint (a b : Semantics.Evidence) : Semantics.Evidence :=
  ⟨a.present ++ b.present,a.absent ++ b.absent⟩

theorem joint_iff (w : World) (a b : Semantics.Evidence) :
    Fits w (joint a b) ↔ Fits w a ∧ Fits w b := by
  simp only [Fits,joint,List.mem_append]
  constructor
  · rintro ⟨y,n⟩
    exact ⟨⟨fun s h => y s (.inl h),fun s h => n s (.inl h)⟩,
           ⟨fun s h => y s (.inr h),fun s h => n s (.inr h)⟩⟩
  · rintro ⟨⟨p,q⟩,⟨u,v⟩⟩
    exact ⟨fun s h => h.elim (p s) (u s),fun s h => h.elim (q s) (v s)⟩

/-- 条件符号按原样取值。可给同一份证据只说明存在字面模型，
另加词义约束、时序或互斥前提后，结果可能改变。 -/
theorem coactivation_iff (a b : Item) (eqn : sameTarget a b = true)
    (left : a.guard.Consistent) (right : b.guard.Consistent) :
    a.guard.agrees b.guard = true ↔
      ∃ e, evaluate a a.frame e = .supported ∧ evaluate b a.frame e = .supported := by
  simp only [sameTarget,Bool.and_eq_true,decide_eq_true_eq] at eqn
  obtain ⟨act1,act2⟩ := modes_active _ _ eqn.1.1.1
  rw [agrees_iff_possible left right]
  constructor
  · rintro ⟨w,wa,wb⟩
    have ok := (has_world _).mp ⟨w,(joint_iff _ _ _).mpr ⟨wa,wb⟩⟩
    exact ⟨joint a.guard b.guard,
      (applies_iff _ _ _).mpr ⟨rfl,act1,ok,left,fun _ h => ((joint_iff _ _ _).mp h).1⟩,
      (applies_iff _ _ _).mpr ⟨eqn.1.1.2,act2,ok,right,fun _ h => ((joint_iff _ _ _).mp h).2⟩⟩
  · rintro ⟨e,ha,hb⟩
    obtain ⟨_,_,he,_,ea⟩ := (applies_iff _ _ _).mp ha
    obtain ⟨w,hw⟩ := (has_world e).mpr he
    exact ⟨w,ea w hw,((applies_iff _ _ _).mp hb).2.2.2.2 w hw⟩

theorem no_transfer {r : Item} {ctx : Frame} {e : Semantics.Evidence} {c : Claim}
    (changed : ctx ≠ r.frame ∨ c ≠ r.claim) : infer r ctx e ≠ some c := by
  intro h
  obtain ⟨eqn,fr,_⟩ := preserves_claim h
  exact changed.elim (· fr) (· eqn)

/-- 只遍历表内确实出现的肯否或规范语气对照。输出双方实际的分项编号。 -/
def contrastRows (idx : Index) (t : Tables) : Array Json := Id.run do
  let mut out := #[]
  for p in idx.locations do
    let xs := t.entries.getD p.key #[]
    if !xs.any (fun x => [.denied,.forbidden].contains x.item.claim.mode) then continue
    for h : i in [:xs.size] do
      let a := xs[i].item
      if ![.denied,.forbidden].contains a.claim.mode then continue
      for k : j in [:xs.size] do
        let b := xs[j].item
        if sameTarget a b then
          out := out.push (.obj [("negative",.str s!"{p.key}@{i+1}"),
            ("other",.str s!"{p.key}@{j+1}"),
            ("joint_literals",.flag (a.guard.agrees b.guard))])
  return out

def rowAt (idx : Index) (t : Tables) (anchor : String) (book : Book) (line : Nat) (sub rel val : String)
    (mode : Mode) : Except String Item := do
  let some p := idx.at? book line | throw s!"未登记审计行 {line}"
  let rows := (t.entries.getD p.key #[]).filter fun x =>
    x.item.frame.subject == sub && x.item.claim.relation == rel &&
    x.item.claim.value == val && x.item.claim.mode == mode &&
    (anchor.isEmpty || (String.ofList ((p.text.toList.drop x.start).take (x.stop-x.start))).contains anchor)
  let [x] := rows.toList | throw s!"审计分项缺失或重复 {p.key} {sub} {rel} {val}"
  return x.item

/-- 用真实读入的行作正反例，防止只有合成的逻辑样例通过。 -/
def checkEntries (idx : Index) (t : Tables) : Except String Unit := do
  let pick := rowAt idx t ""
  let before ← pick .suwen 1319 "寒后病" "治" "本" .advised
  let after ← pick .suwen 1319 "病后寒" "治" "本" .advised
  unless before.frame.time == "先寒后生病" && after.frame.time == "先病后生寒" &&
      evaluate before {before.frame with time := after.frame.time} before.guard == .otherContext do
    throw "标本先后互换未检出"
  let first ← rowAt idx t "五曰，汗不出" .lingshu 2416 "热病" "处置" "刺" .forbidden
  let second ← rowAt idx t "五曰汗大出" .wenbing 45 "热病" "治法" "刺" .forbidden
  let old ← pick .wenbing 45 "第五禁刺证" "预后" "死" .variant
  unless first.guard.present == ["汗不出","呕","下血"] && first.guard = second.guard &&
      old.guard.present == ["汗大出","呕","下血"] && evaluate old old.frame old.guard == .reference &&
      evaluate second second.frame old.guard == .unknown &&
      evaluate first second.frame second.guard == .otherContext do
    throw "第五禁刺原引、校读或出处混淆"
  let advice ← pick .jingui 1502 "上工" "治法" "实脾" .advised
  let ban ← pick .jingui 1502 "上工" "治法" "补脾" .forbidden
  unless advice.guard.present == ["见肝之病","知肝传脾"] &&
      advice.guard.absent == ["四季脾旺不受邪"] && ban.guard.present == ["四季","脾旺","不受邪"] &&
      evaluate advice advice.frame ⟨advice.guard.present,[]⟩ == .unknown &&
      infer advice advice.frame advice.guard ≠ some ban.claim do
    throw "实脾、补脾或例外范围混淆"
  let purpose ← pick .nanjing 414 "泻火补水" "目的" "金得平木" .stated
  let reading ← pick .nanjing 414 "金平木" "原读" "金不得平木" .variant
  let pulse ← pick .nanjing 336 "热病" "沉取" "散涩" .stated
  unless purpose.claim.relation == "目的" && (infer reading reading.frame reading.guard).isNone &&
      evaluate pulse {pulse.frame with subject := "温病"} pulse.guard == .otherContext do
    throw "难经断句或否定范围污染正文"
  let yes ← pick .shanghan 205 "太阳病" "所用方" "桂枝汤" .permitted
  let no ← pick .shanghan 205 "太阳病" "所用方" "桂枝汤" .forbidden
  unless sameTarget yes no && !yes.guard.agrees no.guard &&
      evaluate yes yes.frame ⟨["下后"],[]⟩ == .unknown &&
      evaluate no no.frame ⟨["下后"],[]⟩ == .unknown &&
      evaluate no no.frame ⟨["下后"],["气上冲"]⟩ == .supported do
    throw "未记上冲不能当成不上冲"
  let part ← pick .bencao 199 "旋花的根" "功效" "利小便" .stated
  let herb ← pick .bencao 621 "猪苓" "功效" "利水道" .stated
  let pending ← pick .bencao 687 "麻蕡" "下血词义" "主治下血或使血下" .unresolved
  unless evaluate part {part.frame with subject := "旋花"} part.guard == .otherContext &&
      infer herb herb.frame herb.guard ≠ some part.claim &&
      infer herb herb.frame herb.guard ≠ some {herb.claim with relation := "主治"} &&
      (infer pending pending.frame pending.guard).isNone do
    throw "药用部位、主治、近义或未决读法发生越界"
  let ab ← pick .wenbing 97 "太阴风温或温热或温疫或冬温" "所用方" "桂枝汤" .advised
  let cd ← pick .wenbing 97 "太阴风温或温热或温疫或冬温" "所用方" "银翘散" .advised
  unless ab.frame.time == "初起" && cd.frame.time.isEmpty &&
      ab.guard.absent == ["温毒","暑温","湿温","温疟"] && cd.guard.absent == ab.guard.absent &&
      evaluate ab ab.frame ⟨["恶风寒","温毒"],[]⟩ == .blocked do
    throw "上焦第四条例外或时点不符"
  -- 旧标注在两方均写呕止。此处同时核正文和原有方后表，防止更正丢失。
  let ginger ← rowAt idx t "停後服" .jingui 2661 "生姜半夏汤" "续服" "后服" .forbidden
  let cinnamon ← rowAt idx t "停後服" .jingui 2701 "桂枝汤" "续服" "后服" .forbidden
  let _ ← rowAt idx t "若一服汗出病瘥" .jingui 2701 "桂枝汤" "停服条件" "一服汗出且病瘥" .stated
  unless ginger.guard.present == ["呕止"] && cinnamon.guard.present == ginger.guard.present &&
      Global.Books.JG.ginger.needs == ["生姜半夏汤","呕止"] &&
      Global.Books.JG.cinnamon.needs == ["桂枝汤","一服汗出","病瘥"] do
    throw "两处停后服的原记录或采用分支失联"
  let wet ← rowAt idx t "身煩疼" .jingui 1589 "湿家" "治法" "发汗" .advised
  let report ← rowAt idx t "濕家忌發汗" .wenbing 302 "湿家" "治法" "发汗" .forbidden
  let secondReport ← rowAt idx t "濕家禁汗" .wenbing 1517 "湿家" "治法" "发汗" .forbidden
  let cold ← rowAt idx t "兼寒者也" .wenbing 1580 "湿门" "发汗条件" "兼寒" .stated
  unless wet.guard.present == ["身烦疼"] && wet.guard.absent.isEmpty &&
      report.frame.layer == "引文" && secondReport.frame.layer == "引文" &&
      report.claim = secondReport.claim && report.frame.speaker != secondReport.frame.speaker &&
      cold.frame.speaker == "吴瑭" do throw "湿家引文、兼寒例或同一禁令回指失联"
  let prior ← rowAt idx t "若下之" .shanghan 335 "本条病者" "处置" "发汗" .forbidden
  let chi ← rowAt idx t "尺中遲" .shanghan 337 "本条病者" "处置" "发汗" .forbidden
  let general ← rowAt idx t "脈浮者" .shanghan 339 "本条病者" "处置" "发汗" .permitted
  let combined ← rowAt idx t "浮而數" .shanghan 341 "本条病者" "处置" "发汗" .permitted
  unless prior.guard.present == ["浮数","下后","身重","心悸"] &&
      chi.guard.present == ["浮紧","尺中迟"] && general.guard.present == ["脉浮"] &&
      combined.guard.present == ["浮","数"] && general.guard.absent.isEmpty do
    throw "脉名、组合、下后或尺脉定位改变"
  let diagnostic ← rowAt idx t "此名陽明" .shanghan 769 "本条病者" "命名" "阳明" .stated
  let division ← rowAt idx t "傳至中焦" .wenbing 444 "温病" "传至" "中焦" .stated
  let pos ← rowAt idx t "有是者心也" .nanjing 103 "所得心脉" "归属" "心" .hypothetical
  let double ← rowAt idx t "上焦未清" .wenbing 480 "三焦俱急" "解释" "上焦未清已入阳明" .stated
  unless diagnostic.guard.present == ["不更衣","内实","大便难"] &&
      division.guard.present.length == 9 && division.guard.present.contains "面目俱赤" &&
      !pos.claim.mode.assertive && double.frame.subject == "三焦俱急" do
    throw "三系同诊错用命名、兼位或假令"
  let yawning ← rowAt idx t "病人欠者" .shanghan 71 "病人" "判断" "无病" .stated
  let sick ← rowAt idx t "病人不可食" .jingui 3238 "病人" "食" "胡荽" .forbidden
  let warm ← rowAt idx t "下後無汗脈浮者" .wenbing 497 "温病" "所用方" "银翘汤" .advised
  let stay ← rowAt idx t "皆久留之" .lingshu 2376 "飧泄" "处置" "久留" .advised
  let harm ← rowAt idx t "邪不可留也" .lingshu 2680 "邪" "处置" "久留" .forbidden
  unless yawning.guard.present == ["欠"] && sick.guard.present.isEmpty &&
      warm.frame.time == "下后无汗" && warm.guard.present == ["脉浮"] &&
      stay.claim.value == harm.claim.value && stay.frame.subject != harm.frame.subject do
    throw "病人、诊次或久留受事的分项证据丢失"
  let tongue ← rowAt idx t "舌白滑者" .wenbing 248 "手厥阴暑温" "所用方" "清营汤" .forbidden
  let comment ← rowAt idx t "若舌白滑" .wenbing 249 "舌白滑" "所用方" "清营汤" .forbidden
  let stage ← rowAt idx t "不可攻痞" .shanghan 704 "本条病者" "处置" "攻痞" .forbidden
  unless tongue.guard.present == [comment.frame.subject] && stage.frame.time == "表未解时" do
    throw "同一观察在原句及注文中的作用或阶段错位"
  let bitter ← rowAt idx t "苦走骨" .lingshu 2701 "苦" "结果" "变呕" .stated
  let salt ← rowAt idx t "鹹走血" .lingshu 2701 "咸" "结果" "渴" .stated
  let branch ← rowAt idx t "益氣" .bencao 588 "竹叶的根" "功效" "益气" .stated
  let picked ← rowAt idx t "三月三日採" .jingui 2772 "王不留行散·桑东南根白皮" "采期" "三月三日" .stated
  unless bitter.guard.present == ["多食"] && salt.guard.present == ["多食"] &&
      branch.guard.present == ["作汤"] && picked.claim.value == "三月三日" do
    throw "多食之的对象、作汤的药用部位或采期失联"
  let observed ← rowAt idx t "水漿不入" .suwen 674 "两感" "表现" "水浆不入" .stated
  let forecast ← rowAt idx t "六日死" .suwen 674 "两感" "预期" "死" .stated
  let exam ← rowAt idx t "腹不滿" .jingui 2550 "瘀血" "表现" "腹满" .denied
  let speech ← rowAt idx t "其人言我滿" .jingui 2550 "病人" "自述" "我满" .stated
  unless observed.frame.time == "三日" && forecast.frame.time == "六日" &&
      exam.claim.mode != speech.claim.mode && speech.frame.speaker == "病人" do
    throw "两感的病日、自述和腹诊不得互代"
  let _ ← rowAt idx t "卒然喜怒不節" .lingshu 2668 "喜怒不节或饮食不适或寒温失时" "结果" "腠理闭" .stated
  let jade ← rowAt idx t "陰氣不足，陽氣有餘" .lingshu 2680 "病之初生" "结果" "痈疽" .stated
  let _ ← rowAt idx t "當先補其陰" .nanjing 418 "阴不足阳有余" "补" "阴" .advised
  let _ ← rowAt idx t "而後瀉其陽" .nanjing 418 "阴不足阳有余" "泻" "阳" .advised
  let _ ← rowAt idx t "虛邪之中人也" .lingshu 2738 "虚邪" "始中" "皮肤" .stated
  let lodged ← rowAt idx t "留著於脈" .lingshu 2738 "虚邪留着于脉" "结果" "息而成积" .stated
  unless jade.guard.present == ["喜怒不测","饮食不节","阴不足","阳有余","营气不行"] &&
      lodged.guard.present == ["稽留不去"] do
    throw "病初营卫或同程留着的原文条件丢失"
  let gate ← rowAt idx t "關門不利" .suwen 1179 "关门" "结果" "聚水从类" .stated
  let powder ← rowAt idx t "不利，進熱粥" .shanghan 624 "三物白散" "将息" "进热粥一杯" .advised
  let hard ← rowAt idx t "心下滿而鞕痛" .shanghan 646 "伤寒" "归属" "结胸" .stated
  let soft ← rowAt idx t "但滿而不痛" .shanghan 646 "伤寒" "归属" "痞" .stated
  unless gate.guard.present == ["不利"] && powder.guard.present == ["不利"] &&
      gate.frame.subject != powder.frame.subject && hard.guard.present.contains "痛" &&
      soft.guard.present.contains "不痛" do
    throw "关门、方后与心下的观察对象或肯否改变"
  let silver ← rowAt idx t "加滑石六錢，桔梗五錢，葦根五錢" .wenbing 310
    "银翘马勃散" "加药" "滑石六钱桔梗五钱苇根五钱" .stated
  let early ← rowAt idx t "初起腹痛脹" .wenbing 887 "滞下" "预后" "易治" .stated
  let late ← rowAt idx t "日久不痛並不脹" .wenbing 887 "滞下" "预后" "难治" .stated
  unless silver.guard.present == ["不痛","阻甚"] && early.frame.time == "初起" &&
      late.frame.time == "日久" && late.guard.present == ["不痛","不胀"] do
    throw "银翘马勃散三味合引或滞下初久的原始证据缺失"
  let _ ← rowAt idx t "尺寸俱長者" .shanghan 128 "俱长" "归属" "阳明受病" .stated
  let _ ← rowAt idx t "病人無表裏證" .shanghan 946 "无表里证" "处置" "下" .permitted
  let _ ← rowAt idx t "脈數者，不可下" .shanghan 1398 "脉数" "处置" "下" .forbidden
  let _ ← rowAt idx t "脈浮者不可下" .wenbing 445 "脉浮" "治法" "下" .forbidden
  let mild ← rowAt idx t "其熱不潮" .shanghan 823 "阳明病" "所用方" "大承气汤" .forbidden
  let slight ← rowAt idx t "大便微鞕者" .shanghan 831 "阳明" "所用方" "大承气汤" .permitted
  let notHard ← rowAt idx t "不鞕者" .shanghan 831 "阳明" "所用方" "大承气汤" .forbidden
  unless mild.guard.present == ["脉迟","汗多","微热","恶寒","热不潮"] &&
      slight.guard.present == ["潮热","便微硬"] && notHard.guard.present == ["潮热","便不硬"] do
    throw "阳明篇热候或便质的肯否原位丢失"
  let five ← rowAt idx t "微熱消渴者" .jingui 2319 "脉浮者" "所用方" "五苓散" .stated
  let other ← rowAt idx t "微熱消渴者" .shanghan 406 "太阳病" "所用方" "五苓散" .advised
  let zhu ← rowAt idx t "脈浮發熱" .jingui 2352 "脉浮发热者" "所用方" "猪苓汤" .stated
  unless five.guard.present == ["小便不利","微热消渴"] &&
      other.guard.present == ["发汗后","脉浮","小便不利","微热","消渴"] &&
      zhu.guard.present == ["渴欲饮水","小便不利"] do
    throw "五苓散与猪苓汤的版本 3 条件改变"
  let _ ← rowAt idx t "今自愈" .jingui 2683 "下利" "转归" "自愈" .stated
  let _ ← rowAt idx t "設不差" .jingui 2683 "下利" "条件" "不差" .hypothetical
  let _ ← rowAt idx t "必圊膿血" .jingui 2683 "下利" "预期" "必圊脓血" .stated
  let _ ← rowAt idx t "亦有外感，亦有內傷" .wenbing 1162 "湿温" "病因" "外感或内伤" .stated
  let _ ← rowAt idx t "其變證也" .wenbing 1162 "湿温" "变证" "湿痹" .stated
  let _ ← rowAt idx t "癰膿等證" .wenbing 1162 "湿温" "变证" "痈脓" .stated
  let noFall ← rowAt idx t "斷不內陷" .wenbing 718 "湿在上焦" "动作" "内陷" .denied
  let fall ← rowAt idx t "其勢必致內陷" .wenbing 718 "湿在上焦" "结果" "内陷" .stated
  unless noFall.guard.present == ["中阳不虚"] && fall.guard.present == ["中阳本虚或药伤"] do
    throw "中阳本虚、药伤与当下中阳不虚须分开查证"

end

/-- 对于未提供此前同方服后两项证据的输入，不能从具有相同后件的他方移植条件。 -/
theorem stop_preserves_scope :
    Studies.JGCore.check Global.Books.JG.cinnamon ["桂枝汤","呕止"] = false ∧
    Studies.JGCore.check Global.Books.JG.ginger ["生姜半夏汤","呕止"] = true :=
  ⟨Global.Books.JG.misplaced.1,Global.Books.JG.misplaced.2.2.1⟩

/-- 两处转述都在，若未另采为当前禁令，仍可保留原建议和火攻禁令。
    建议与实际发生分别判定。 -/
theorem scoped_transfer_is_optional (p : Global.Moisture.Setting)
    (w : p.wet) (pain : p.painful) (unendorsed : ¬p.endorse) :
    Global.Reachable (Global.Moisture.TheoryAt p)
      (fun m => m.reported ∧ m.advised ∧ m.fireBan ∧ ¬m.appliedBan) ∧
    Global.Underdetermined (Global.Moisture.TheoryAt p) Global.Moisture.World.actual := by
  have ok : ¬Global.Moisture.clash p := fun h => unendorsed h.2.2.1
  exact ⟨⟨_,Global.Moisture.model ok False,trivial,⟨w,pain⟩,⟨w,pain⟩,
    fun h => unendorsed h.1⟩, Global.Moisture.action_open ok⟩

/-- 对任意状态，若认可脉浮数到脉浮的包含且一般许可无例外，必须承继许可。 -/
theorem no_inheritance_block {S : Type} (m : Global.PulseRegions.Reading S)
    (b : Global.PulseRegions.H1 m) (p : ∀ x, m.a x → m.permission x) :
    ∀ x, m.b x → m.permission x :=
  Global.PulseRegions.inherited m b p

/-- 同一临床状态可有多套分类。能否仅靠整组标签回答一项观察，
    由该观察在具有相同标签的状态上是否不变决定。 -/
theorem label_limit {S L : Type} (classify : S → L) (q : S → Prop)
    (s t : S) (same : classify s = classify t) (yes : q s) (no : ¬q t) :
    ¬∃ f : L → Prop, ∀ a, f (classify a) ↔ q a :=
  Global.StateSpace.indistinguishable classify q s t same yes no

/-- 第51条与吴氏温病忌汗。在同一状态域上只合并同次同义的发汗判断。
    可字是否给出最终许可，宜方是否取得这种许可，都明列为附加解释。
    方名不同既不能产生矛盾，也不消除来自治法许可的矛盾。 -/
theorem permission_domain {S : Type} (scope ma yin banned : S → Prop)
    (asFinal maMaps yinMaps : Prop) :
    (∃ permitted : S → Prop, ∀ x,
      (scope x → asFinal → permitted x) ∧ (ma x → maMaps → permitted x) ∧
      (yin x → yinMaps → permitted x) ∧ (banned x → ¬permitted x)) ↔
    ∀ x, banned x → ¬((scope x ∧ asFinal) ∨ (ma x ∧ maMaps) ∨ (yin x ∧ yinMaps)) := by
  constructor
  · rintro ⟨p,ok⟩ x ban (⟨h,f⟩|⟨h,f⟩|⟨h,f⟩)
    · exact (ok x).2.2.2 ban ((ok x).1 h f)
    · exact (ok x).2.2.2 ban ((ok x).2.1 h f)
    · exact (ok x).2.2.2 ban ((ok x).2.2.1 h f)
  · intro h
    exact ⟨fun x => (scope x ∧ asFinal) ∨ (ma x ∧ maMaps) ∨ (yin x ∧ yinMaps),fun x =>
      ⟨fun a b => .inl ⟨a,b⟩,fun a b => .inr (.inl ⟨a,b⟩),
       fun a b => .inr (.inr ⟨a,b⟩),h x⟩⟩

/-- 受诊不能代替有病。健康的受诊者与现病者可用同一人域和同一套饮食规则。 -/
theorem examinee_not_ill :
    ∃ seen sick banned : Bool → Prop,
      (∀ x, seen x → sick x → banned x) ∧
      seen false ∧ ¬sick false ∧ ¬banned false ∧ seen true ∧ sick true ∧ banned true :=
  ⟨fun _ => True,fun b => b = true,fun b => b = true,
    fun _ _ h => h,trivial,Bool.false_ne_true,Bool.false_ne_true,trivial,rfl,rfl⟩

/-- 同次选中多个对象。省略受事改为只问“有一个对象见此条件”，
    恰在所有已选对象对这个条件一致时，才不改变任一条的适用性。 -/
theorem bearer_erasure_iff {S A : Type} (selected seen : S → A → Prop) :
    (∀ s a, selected s a →
       (seen s a ↔ ∃ b, selected s b ∧ seen s b)) ↔
    (∀ s a b, selected s a → selected s b → (seen s a ↔ seen s b)) := by
  constructor
  · intro h s a b ha hb
    exact (h s a ha).trans (h s b hb).symm
  · intro h s a ha
    exact ⟨fun e => ⟨a,ha,e⟩,fun ⟨b,hb,e⟩ => (h s a b ha hb).mpr e⟩

/-- 以两味同列而只多食一味反驳任意省略受事。用到两味有别，
    不要求真实病人一定同时具有这两种饮食史。 -/
theorem distinct_bearers {A : Type} (a b : A) (different : a ≠ b) :
    ∃ selected seen : A → Prop, selected a ∧ selected b ∧ seen a ∧ ¬seen b ∧
      (∃ x, selected x ∧ seen x) :=
  ⟨fun _ => True,fun x => a = x,trivial,trivial,rfl,different,a,trivial,rfl⟩

/-- 第223、224条合读。用明否证据排除“汗出多且渴”，允许两条排除路径。
    同次渴欲饮水已蕴含渴，故排除渴的路径不可用。未记汗量仍不够。 -/
theorem thirst_exception (wants thirsty deniesThirst deniesSweat rest : Prop)
    (extract : wants → thirsty) (consistent : thirsty → deniesThirst → False) :
    (rest ∧ wants ∧ (deniesSweat ∨ deniesThirst)) ↔ (rest ∧ wants ∧ deniesSweat) := by
  constructor
  · rintro ⟨r,w,d|t⟩
    · exact ⟨r,w,d⟩
    · exact (consistent (extract w) t).elim
  · rintro ⟨r,w,d⟩
    exact ⟨r,w,.inl d⟩

/-- 同一次所见与自言分属两个判断。即使在同一人、同一时刻，记录
    “自言满”和“腹不满”仍可共同支持一个判断，不能改作腹满的实测。 -/
theorem report_exam (observed reports diagnosis : Prop)
    (rule : ¬observed → reports → diagnosis) (exam : ¬observed) (said : reports) :
    diagnosis ∧ ¬(reports → observed) :=
  ⟨rule exam said,fun promote => exam (promote said)⟩

/-- 已知一处为真、另一处明否，只在所指不同时才有不相撞的解释。
    未提及的其他所见在构造中可以两边都不记录。 -/
theorem observation_scope {A : Type} (a b : A) :
    (∃ yes no : A → Prop, (∀ x, yes x → no x → False) ∧ yes a ∧ no b) ↔ a ≠ b := by
  constructor
  · rintro ⟨p,n,h,x,y⟩ rfl
    exact h _ x y
  · intro h
    exact ⟨(· = a),(· = b),fun _ x y => h (x.symm.trans y),rfl,rfl⟩

/-- 对所有后件都能省略病程限制，当且仅当其余前件已经蕴含该限制。 -/
theorem time_guard {S : Type} (condition phase : S → Prop) :
    (∀ goal : S → Prop,
      (∀ s, condition s → phase s → goal s) ↔ ∀ s, condition s → goal s) ↔
    ∀ s, condition s → phase s := by
  constructor
  · intro h
    exact (h phase).mp (fun _ _ p => p)
  · intro h goal
    exact ⟨fun f s c => f s c (h s c),fun f s c _ => f s c⟩

/-- 假设原条件可达。用一个共同的量替换全部分量，对每份对象和量的解释
    都保持条件判断，当且仅当原列各量都等于这个量。 -/
theorem joint_quantities {S A Q : Type} (guard : S → Prop)
    (nonempty : ∃ s, guard s) (rows : List (A × Q)) (q : Q) :
    (∀ test : S → A → Q → Prop,
      (∀ s, guard s → ∀ row ∈ rows, test s row.1 row.2) ↔
      (∀ s, guard s → ∀ row ∈ rows, test s row.1 q)) ↔
    ∀ row ∈ rows, row.2 = q := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := nonempty
    exact (h (fun _ _ u => u = q)).mpr (fun _ _ _ _ => rfl) s hs
  · intro equal test
    constructor
    · intro h s hs row member
      exact (equal row member) ▸ h s hs row member
    · intro h s hs row member
      rw [equal row member]
      exact h s hs row member

/-- 上焦第四十五条银翘马勃散加味。单位为原文的钱。
    末两味同量不能证明首味也是五钱。 -/
theorem silver_doses :
    let rows : List (String × Nat) := [("滑石",6),("桔梗",5),("苇根",5)]
    ¬∃ q, ∀ row ∈ rows, row.2 = q := by
  intro rows
  rintro ⟨q,h⟩
  have a : 6 = q := h ("滑石",6) (by decide)
  have b : 5 = q := h ("苇根",5) (by decide)
  exact (by decide : (6 : Nat) ≠ 5) (a.trans b.symm)

/-- 同一次判断中，主体限制已经蕴含重复列出的条件时，两次引用可共用证据。
    若只知同名而无此方向，不能据此定理省去条件。 -/
theorem repeated_condition {S : Type} (subject observation other : S → Prop) :
    (∀ s, (subject s ∧ observation s ∧ other s) ↔ (subject s ∧ other s)) ↔
    (∀ s, subject s → other s → observation s) := by
  constructor
  · intro h s a b
    exact ((h s).mpr ⟨a,b⟩).2.1
  · intro h s
    exact ⟨fun x => ⟨x.1,x.2.2⟩,fun x => ⟨x.1,h s x.1 x.2,x.2⟩⟩

/-- 即便列举的两项各有实例，也不能由此保证有一名患者同时具备两项。 -/
theorem distinct_instances {A : Type} (a b : A) (different : a ≠ b) :
    ∃ holds : A → A → Prop, (∀ feature, ∃ x, holds x feature) ∧
      ¬∃ x, holds x a ∧ holds x b :=
  ⟨fun x v => x = v,fun v => ⟨v,rfl⟩,fun ⟨_,ha,hb⟩ => different (ha.symm.trans hb)⟩

/-- 预期与实际转归分开。即便作出了预期，不能代替另一个分支所需的不差明证。 -/
theorem expectation_open {S : Type} (base expected : S → Prop)
    (s : S) (w : base s) (f : ∀ x, base x → expected x) :
    expected s ∧ ∀ result : Prop, ∃ actual : S → Prop, base s ∧ (actual s ↔ result) :=
  ⟨f s w,fun r => ⟨fun _ => r,w,Iff.rfl⟩⟩

section
open Global.Interpretation.Regions

/-- 肯否直接同给与推论抵触明否是两种障碍。此处将指定规则已迫出的所见
    作为集合 D。其他规则的闭包和规范互斥仍由完整证书另验。 -/
theorem signed_observation_iff {A : Type} (e : Global.Interpretation.Regions.Evidence A)
    (D : Region A) :
    (∃ m, e.Fits m ∧ Included D m) ↔
    Disjoint e.negative e.positive ∧ Disjoint e.negative D := by
  constructor
  · rintro ⟨m,⟨p,n⟩,d⟩
    exact ⟨fun x h k => n x h (p x k),fun x h k => n x h (d x k)⟩
  · rintro ⟨p,n⟩
    exact ⟨fun x => e.positive x ∨ D x,⟨fun _ h => .inl h,
      fun x h k => k.elim (p x h) (n x h)⟩,fun _ h => .inr h⟩

/-- 忽略病程、剂次或部位时，剩下的索引仍能解释这份观察的充要条件。
    此处只论已有证据的可满足性，不担保合并后保留所有查询的答案。 -/
theorem observation_projection_iff {A B : Type} (e : Global.Interpretation.Regions.Evidence A)
    (index : A → B) :
    (∃ m : B → Prop, e.Fits (m ∘ index)) ↔
      ∀ x y, e.positive x → e.negative y → index x ≠ index y := by
  exact (Unified.Core.signed e.positive e.negative index).trans
    ⟨fun h x y hx hy eq => h x y eq hx hy,fun h x y eq hx hy => h x y hx hy eq⟩

/-- 第209条的单向读法只新增一种阻碍，即具体所见与通项的明否同位。
    两项自身的肯否一致仍须分别成立。 -/
theorem directed_feature_iff {A : Type}
    (a b : Global.Interpretation.Regions.Evidence A) :
    (∃ m n, a.Fits m ∧ b.Fits n ∧ Included m n) ↔
    Disjoint a.negative a.positive ∧
    Disjoint b.negative b.positive ∧ Disjoint b.negative a.positive := by
  rw [← signed_observation_iff]
  constructor
  · rintro ⟨m,n,⟨p,q⟩,hb,h⟩
    exact ⟨fun x i j => q x i (p x j),n,hb,included_trans p h⟩
  · rintro ⟨h,n,hb,d⟩
    exact ⟨a.positive,n,⟨fun _ i => i,h⟩,hb,d⟩

/-- 两项都非空，通项仍可有不属于较窄项的实例。不能由硬倒推微硬。 -/
theorem strict_feature :
    ∃ a b : Region Bool, (∃ x, a x) ∧ Strict a b ∧ ¬Included b a :=
  ⟨(· = true),fun _ => True,⟨true,rfl⟩,
    ⟨fun _ _ => trivial,false,trivial,by decide⟩,fun h => Bool.noConfusion (h false trivial)⟩

/-- 第13.4条四候共见。只有脉浮本身已蕴含其余三候时，才能对所有后件
    仅据脉浮触发原规则。保留者字之前的全部条件。 -/
theorem compound_guard {A : Type} (pulse urine heat thirst : Region A) :
    (∀ goal : Region A, (∀ x, pulse x → urine x → heat x → thirst x → goal x) →
        ∀ x, pulse x → goal x) ↔
    (∀ x, pulse x → urine x ∧ heat x ∧ thirst x) := by
  constructor
  · intro h
    exact h _ (fun _ _ u f t => ⟨u,f,t⟩)
  · intro h goal rule x p
    obtain ⟨u,f,t⟩ := h x p
    exact rule x p u f t

end

section
open Unified

/-- 来源可用于记载，不能让相同的观察索引偷偷决定两种相反的原数。
    替换候选解释时，同一个标签若给出两个不同答案，必须另拿证据区分。 -/
theorem common_test {X A B : Type} (T : X → Prop) (p : X → A) (q : X → B)
    (x y : X) (hx : T x) (hy : T y) (same : p x = p y) (diff : q x ≠ q y) :
    ¬∃ f : A → B, ∀ t, T t → f (p t) = q t := by
  letI : Nonempty B := ⟨q x⟩
  exact fun h => diff ((Core.recover_iff T p q).mp h x y hx hy same)

/-- 按篇对照、换本、消去药位时点、撤去当诊发热和兼证例外分别试验。 -/
theorem scope_controls :
    (∀ early, ¬Studies.X19.common (Studies.X19.compare early) (· = "厥阴")) ∧
    (¬∃ f : Bool → Measurement.Channels.Level,
      ∀ x ∈ Measurement.Channels.contextRows true, f x.1 = x.2) ∧
    ¬Preparation.Recovers Preparation.exampleColumn Preparation.rhubarb (fun _ => False) ∧
    (∀ r s z, z.fever = false → Standard.modern r s z 6 ≠ true) ∧
    Classification.OpenAt Classification.inException .w := by
  refine ⟨fun early h => ((Studies.X19.subset_iff early _).mp h).1 rfl,
    fun h => Bool.noConfusion ((Measurement.Channels.context_iff true).mp h),
    fun h => (Preparation.time_required _).mp h,?_,
    Classification.opposed_and_unknown.2.1.2.2⟩
  intro r s z cold h
  exact Bool.noConfusion (cold.symm.trans ((Standard.fever_now r s z).mp h).2)

end

section
open Application Unified

/-- 部位同指、共同方名和可执行的下一步属于三种不同的要求。 -/
theorem decision_boundaries :
    ¬Global.Possible (Record.facts (fun _ : Bool => True) id (fun _ => ())).Fits ∧
    ¬Core.image (Decision.shared (fun _ => True) Prescriptions.column) Prod.fst "桂枝汤" ∧
    ¬Obstruction.Selects (fun x a => Prescriptions.nextDose x a = true) (fun _ => True)
      (fun _ (_ : Unit) => () = ()) :=
  ⟨(Record.site_loss false true Bool.false_ne_true).2, Prescriptions.strict.2.1,
    fun h => (Prescriptions.fifth_key (fun _ => ())).mp h rfl⟩

/-- 兼候不足以指认见过全部前件。去药和设定总量必须审查同一终值。 -/
theorem prescription_scope :
    Prescriptions.summer false Prescriptions.nine = [] ∧
    (∀ s ∈ Prescriptions.nine,
      Prescriptions.summer true (Prescriptions.nine.filter (· != s)) = []) ∧
    ¬Modification.Compatible [fun _ : Unit => some (0 : Nat),fun _ => some 9] :=
  ⟨Prescriptions.summer_scope.2.1, Prescriptions.summer_scope.2.2.1,
    Modification.ginseng_conflict.2.2.2.2⟩

/-- 同句的湿蕴可由原来三组所见供给，不能反向充作三组所见。
    只认经络对应而不认湿热对应，也不能闭合中焦六十五条。 -/
theorem local_causes :
    let hit := fun g => "湿疟、厚朴草果汤" ∈
      Studies.WBCore.answers Studies.WB02K.paths[0] (Support.enter true g)
    hit ["舌白脘闷","寒起四末","渴喜热饮"] ∧ ¬hit ["湿蕴"] ∧
    "湿痹、宣痹汤" ∉ Studies.WBCore.answers Studies.WB02I.paths[0]
      (Support.note false true ["寒战热炽","骨骱烦疼","舌色灰滞","面目萎黄"]) := by
  dsimp only
  rw [Support.malarial_iff,Support.malarial_iff]
  exact ⟨by decide,by decide,fun h => Bool.false_ne_true
    (((Support.separate_notes false true).1.mp h).1)⟩

end

section
open Application

/-- 数药味、同一主体兼有两项性质、以及一份整方经补证后仍然成立，是三个读数。
    同名同制药位的两两量比可行也不能替代整张方的可行性。 -/
theorem joint_action_checks :
    ((Synthesis.sweet false).length = 87 ∧ (Synthesis.sweet true).length = 16) ∧
    (∀ a, (Unified.Supplement.Minimal Synthesis.composed a ∧
       ∃ i, (i,true) ∈ Synthesis.indicated "欬逆" ∧ a i) ↔
       a = (fun i => i = 170 ∨ i = 23)) ∧
    (¬∃ q, Blend.Preserves Blend.triangle q) :=
  ⟨Synthesis.sweet_cold, Synthesis.refinement, Blend.triangle_obstruction.2.2⟩

/-- 未记录病情后继时，允许某一补值命中目标不强制各补值均命中。 -/
theorem post_not_inferred :
    let unknown : Transition.Cell Bool :=
      ⟨fun _ => False,fun _ => True,False,fun _ _ => trivial,fun h => h.elim⟩
    let recovered := Transition.ensures (· = true)
    Global.Reachable (Transition.ok unknown) recovered ∧
    ¬Global.Forced (Transition.ok unknown) recovered := by
  dsimp only
  rw [(Transition.ensure_bounds _ _).1, (Transition.ensure_bounds _ _).2]
  exact ⟨⟨fun _ h => h.elim,true,trivial,rfl⟩,fun h => Bool.false_ne_true (h.1 false trivial)⟩
end
end MedicalHarness.SemanticAudit
