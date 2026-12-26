import MedicalHarness.Research
import MedicalHarness.Studies.WBCore
import MedicalHarness.Exceptions

namespace MedicalHarness.Studies.WB00A
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore
open MedicalHarness.Exceptions

def paths : List Path := [
  ⟨9, ["议论"], ["以分注注明"]⟩,
  ⟨10, ["识温病"], ["不以辛温治伤寒之法治温病"]⟩,
  ⟨10, ["识伤寒"], ["不疑麻桂之法可用"]⟩,
  ⟨11, ["作者自述"], ["取诸贤精妙考之内经参以心得"]⟩,
  ⟨12, ["首卷"], ["引经为纲分注为目"]⟩,
  ⟨13, ["暑温"], ["收入温病论而第四条不在此例"]⟩,
  ⟨13, ["湿温"], ["收入温病论而第四条不在此例"]⟩,
  ⟨14, ["能择弊补遗"], ["作者表示感谢"]⟩,
  ⟨15, ["翻版传播"], ["务望校对真确"]⟩,
  ⟨16, ["伤寒论六经"], ["横看由表入里"]⟩,
  ⟨16, ["本论三焦"], ["竖看由上及下"]⟩,
  ⟨17, ["调补","病轻"], ["日再服"]⟩,
  ⟨17, ["调补","病重"], ["日三服"]⟩,
  ⟨17, ["调补","病甚"], ["日三夜一服"]⟩,
  ⟨18, ["温病","不兼湿"], ["忌刚喜柔"]⟩,
  ⟨18, ["温病","不兼湿","愈后胃阳不复"], ["间有少用刚"]⟩,
  ⟨18, ["温病","兼湿"], ["忌柔喜刚"]⟩,
  ⟨18, ["温病","兼湿后湿退热存"], ["用柔"]⟩,
  ⟨19, ["疟痢疸痹"], ["附见粗立规模"]⟩,
  ⟨20, ["论药可否"], ["先求识证之真"]⟩,
  ⟨21, ["择方"], ["先知治法"]⟩,
  ⟨22, ["作者期望后学"], ["补其不逮"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def headings := ["上焦篇","中焦篇","下焦篇","杂说","解产难","解儿难"]
def paragraphs := List.range' 9 14

theorem inventory :
    paragraphs.length = 14 ∧ paragraphs.Nodup ∧
    headings.length = 6 ∧ headings.length ≠ 5 := by decide

theorem included_but_excepted {s : Scope} (ok : Faithful s)
    {k : Kind} (h : k = .summerHeat ∨ k = .dampWarmth) :
    k ∈ roster ∧ s.excludes k ∧ ¬s.applies k := by
  have ex : text k = .excluded := by rcases h with rfl | rfl <;> rfl
  exact ⟨all_nine.2.2 _, ok.excluded _ ex, ok.disjoint _ (ok.excluded _ ex)⟩


def findings : List Finding := [
  { id := "WB00A.branches"
    question := "凡例把暑温与湿温收入书中，能否据此援用上焦第四条？"
    evidence := [
      ⟨"WB00A", 1, "《溫病條辨》"⟩,
      ⟨"WB00A", 3, "問心堂溫病條辨原序"⟩,
      ⟨"WB00A", 5, "因有志採輯歷代名賢著述，去其駁雜，取其精微，間附己意，以及考驗，合成一書，名曰《溫病條辨》"⟩,
      ⟨"WB00A", 7, "凡例"⟩,
      ⟨"WB00A", 9, "一、是書倣仲景《傷寒論》作法，文尚簡要，便於記誦，又恐簡則不明，一切議論，悉以分注注明，俾綱舉目張，一見瞭然，並免後人妄註，致失本文奧義。"⟩,
      ⟨"WB00A", 10, "一、是書雖為溫病而設，實可羽翼傷寒。若真能識得傷寒，斷不致疑麻桂之法不可用；若真能識得溫病，斷不致以辛溫治傷寒之法治溫病。傷寒自以仲景為祖，參考諸家註述可也；溫病當於是書中之辨似處"⟩,
      ⟨"WB00A", 11, "瑭故厲取諸賢精妙，考之《內經》，參以心得"⟩,
      ⟨"WB00A", 12, "一、是書分為五卷，首卷歷引經文為綱，分注為目，原溫病之始。卷一為上焦篇，凡一切溫病之属上焦者係之。卷二為中焦篇，凡溫病之属中焦者係之。卷三為下焦篇，凡溫病之属下焦者係之。卷四雜說救"⟩,
      ⟨"WB00A", 13, "一、經謂先夏至為溫病，後夏至為病暑。可見暑亦溫之類，暑自溫而來，故將「暑溫」、「濕溫」，並收入溫病論內，然治法不能盡與溫病相同，故上焦篇內第四條謂溫毒。暑溫、濕溫不在此例。"⟩,
      ⟨"WB00A", 14, "一、是書之出，實出於不得已，因世之醫溫病者，毫無尺度，人之死於溫病者，不可勝紀，無論先達後學，有能擇其弊竇，補其未備，瑭將感之如師資之恩。"⟩,
      ⟨"WB00A", 15, "一、是書原為濟病者之苦，醫醫士之病，非為獲利而然，有能翻版傳播者聽之，務望校對真確。"⟩,
      ⟨"WB00A", 16, "一、《傷寒論》六經，由表入裏，由淺及深，須橫看；《本論》論三焦，由上及下，亦由淺入深，須豎看，與《傷寒論》為對待文字，有一縱一橫之妙，學者誠能合二書而細心體察，自無難識之證，雖不及"⟩,
      ⟨"WB00A", 17, "於調補之劑，病輕者日再服，重者日三服，甚則日三夜一服。"⟩,
      ⟨"WB00A", 18, "一、此書須前後互參，徃徃義詳於前，而畧於後，詳於後而略於前。再則法有定而病無定；如溫病之不兼濕者，忌剛喜柔，愈後胃陽不復，或因前醫過用苦寒，致傷胃陽，亦間有少用剛者。溫病之兼濕者，"⟩,
      ⟨"WB00A", 19, "一、是書原為溫病而設，如瘧、痢、疸、痹，多因暑溫、濕溫而成，不得不附見數條，以粗立規模，其詳不及備載，以有前人之法可據，故不詳論。是書所詳論者，論前人之未備者也。"⟩,
      ⟨"WB00A", 20, "一、是書著眼處，全在認證無差，用藥先後緩急得宜，不求識證之真，而妄議藥之可否，不可與言醫也。"⟩,
      ⟨"WB00A", 21, "一、古人有方即有法，故取㩗自如，無投不利。後世之失，一失於測證無方，識證不真，再失於有方無法。本論於各方條下，必註明係用《內經》何法，俾學者知先識證而後有治病之法，先知有治病之法而"⟩,
      ⟨"WB00A", 22, "是所望於後之達士賢人，補其不逮"⟩]
    premises := [
      "原序为吴瑭自述，包括父病、犹子病温、京师温疫、采辑及友人促成书，所述存活数没有对照组。",
      "凡例十四段以段首行区分。实收目录只数带卷次的篇题，原病篇另列，凡例首卷、末附一卷的口径不强行换算。",
      "采用首题九类与第四条适用性解释，兼湿与湿退分时。"]
    result := "两类均在名录且明确排除于第四条。凡例称五卷，实收卷一至六，末两卷分别论产、儿。各段另列写法、引经、剂量和例外等，诸家评议、疗效与著述史未作事实证明。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``inventory, ``extension_faithful, ``included_but_excepted]
    data := Json.obj [("paths", describeAll paths), ("headings", .strings headings), ("paragraphs", .array (paragraphs.map Json.num))] }]

end MedicalHarness.Studies.WB00A
