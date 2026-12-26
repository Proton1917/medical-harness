import MedicalHarness.Studies.WB02F
import MedicalHarness.Studies.JG06
import MedicalHarness.Studies.JGReason
import MedicalHarness.Studies.SW46

/-! 两种释读不能相加为同一作者的两条事实。方证的条件还须区分列举、可能和足以判断。 -/
namespace MedicalHarness.Studies.ScopedReadings
open MedicalHarness.Research MedicalHarness.Export

/-- 王注的“寄”和吴本的“倚”暂取两个条件，不自动对齐。 -/
def resting (support leaning calm : Prop) :=
  (support → calm) ∧ (leaning → ¬calm)

theorem separate :
    resting True False True ∧ resting False True False ∧
    resting False False True ∧ resting False False False := by simp [resting]

theorem joint_iff (a b : Prop) :
    (∃ calm, resting a b calm) ↔ ¬(a ∧ b) := by
  constructor
  · rintro ⟨_,x,y⟩ ⟨ha,hb⟩
    exact y hb (x ha)
  · exact fun h => ⟨a,id,fun hb ha => h ⟨ha,hb⟩⟩

theorem identified (a b calm : Prop) (text : resting a b calm)
    (present : a) (link : a → b) : False :=
  text.2 (link present) (text.1 present)

def symptoms := ["寒热","不饥","吞酸","形寒"]
def disease := "寒湿伤脾胃两阳"
def listed := WB02F.paths.filter (fun r => r.line == 669)

theorem attested :
    listed.map WBCore.Path.needs =
      [disease::symptoms,[disease,"脘中痞闷"],[disease,"酒客湿聚"]] ∧
    listed.all (fun x => x.options == ["苓姜术桂汤"]) = true := by decide

def fullCase (g : List String) := disease :: symptoms ⊆ g
def covered (g : List String) :=
  ∃ r ∈ listed, "苓姜术桂汤" ∈ WBCore.answers r g

theorem factor (g : List String) :
    covered g ↔ fullCase g ∨ (disease ∈ g ∧ ("脘中痞闷" ∈ g ∨ "酒客湿聚" ∈ g)) := by
  have hit (r : WBCore.Path) (h : r ∈ listed) :
      "苓姜术桂汤" ∈ WBCore.answers r g ↔ r.needs ⊆ g := by
    have opts := List.all_eq_true.mp attested.2 r h
    rw [WBCore.answers_iff,beq_iff_eq.mp opts]
    simp [List.subset_def]
  have core : covered g ↔ ∃ req ∈ listed.map WBCore.Path.needs, req ⊆ g := by
    unfold covered
    constructor
    · rintro ⟨r,h,a⟩
      exact ⟨_,List.mem_map.mpr ⟨r,h,rfl⟩,(hit r h).mp a⟩
    · rintro ⟨x,h,a⟩
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact ⟨r,hr,(hit r hr).mpr a⟩
  rw [core,attested.1]
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,fullCase]
  simp [List.subset_def,and_or_left]

theorem short_witness :
    covered [disease,"脘中痞闷"] ∧ ¬ fullCase [disease,"脘中痞闷"] ∧
    ¬covered ["酒客湿聚"] ∧ fullCase (disease::symptoms) := by
  simp [factor,fullCase,symptoms,disease,List.subset_def]

def harms := ["食伤","忧伤","饮伤","房室伤","饥伤","劳伤"]
def common := ["五劳虚极羸瘦","腹满不能饮食","内有干血","肌肤甲错","两目黯黑"]
def narrow (xs : List String) := common ⊆ xs ∧ harms ⊆ xs
def oneOf (xs : List String) := common ⊆ xs ∧ ∃ s ∈ harms, s ∈ xs

theorem links_to_source :
    ((JG06.branches.filter (fun b => b.source.line == 1848)).map (fun r => r.needs.erase "诸伤")) =
      [common] ∧ harms.length = 6 ∧ harms.Nodup := by decide

theorem widening (g : List String) (h : narrow g) : oneOf g :=
  ⟨h.1,"食伤",by decide,h.2 (by decide)⟩

theorem boundaries :
    narrow (common ++ harms) ∧ oneOf ("食伤" :: common) ∧
    ¬ narrow ("食伤" :: common) ∧ ¬ oneOf harms := by
  refine ⟨⟨by decide,by decide⟩,⟨by decide,"食伤",by decide,by decide⟩,
    fun h => ?_,fun h => ?_⟩
  · exact (by decide : "劳伤" ∉ ("食伤" :: common)) (h.2 (by decide))
  · exact (by decide : "内有干血" ∉ harms) (h.1 (by decide))

def findings : List Finding := [
  ⟨"SW46.rest","两本卧安与卧不安何时才有同一情境的矛盾？",
   [⟨"SW46",959,"人有臥而有所不安者，何也"⟩,⟨"SW46",960,"藏有所傷，及精有所之寄則安"⟩],
   ["各据本句的解释试读寄则安、倚则卧不安。将其他背景固定，前件先分开。两个后件暂以同人同时的安与不安表示。",
    "校读取吴本。两句都按充分条件只是比较实验，未主张两者同属底本的一套规则。"],
   "能同时满足两项读法，当且仅当两个前件不同时成立。强行把有寄推出偏倚，且已有寄，才会要求同一时点既安又不安。",
   .proved,[``separate,``joint_iff,``identified],
   .obj [("底本",.str "寄则安"),("校读",.str "倚则卧不安"),("合读需避免",.strings ["有寄","有所倚"]) ]⟩,
  ⟨"WB02F.orScope","寒湿条两处或见若各自立支，会扩大哪些输入？",
   [⟨"WB02F",669,"寒濕傷脾胃兩陽，寒熱，不飢，吞酸，形寒，或脘中痞悶，或酒客濕聚"⟩,
    ⟨"WB02F",670,"此兼運脾胃，宣通陽氣之輕劑也。"⟩],
   ["寒湿伤脾胃两阳是共同语境。将前四候同见作保守的充分条件。另试首轮分支，各自允许脘中痞闷或酒客湿聚取代四候。"],
   "首轮多出的输入恰是共同病类已明、至少一项或见有据而四候证据不齐。只有酒客湿聚、缺共同病类时两读都不适用。所录或见不独立授予处置。",
   .proved,[``attested,``WBCore.answers_iff,``factor,``short_witness],
   .obj [("共同语境",.str disease),("前列四候",.strings symptoms),("原表",WBCore.describeAll listed)]⟩,
  ⟨"JG06.injuries","把诸伤一律理解为六因全有，与分别举因能否互换？",
   [JG06.q1848],
   ["沿用原表除诸伤以外的五项。按浅注及程注分列六个例因，另将经络营卫气伤记为所致。只比较列举范围。",
    "分别试验六因全有和至少有一因两种读法。允许多种伤因并存。"],
   "全有能推出至少有一，反向不成立。具备共同五项并有食伤就是区分见证。只有六因而缺共同五项时，两种表都不给出方证。",
   .refuted,[``links_to_source,``widening,``boundaries],
   .obj [("共用条件",.strings common),("伤因",.strings harms),("反例",.strings ("食伤"::common))]⟩]

end MedicalHarness.Studies.ScopedReadings
