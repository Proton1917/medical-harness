import MedicalHarness.Studies.SHCore

namespace MedicalHarness.Studies.SH00
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies.SHCore

/-- 序文的比例若按精确分数套在同一宗族，分母依次为宗族、死亡者。 -/
def Family (n d h : Nat) : Prop :=
  200 < n ∧ 3*d = 2*n ∧ 10*h = 7*d

theorem exampleFamily : Family 210 140 98 := by unfold Family; decide

theorem nested {n d h : Nat} (r : Family n d h) :
    15*h = 7*n ∧ h < d ∧ d < n := by unfold Family at r; omega

theorem denominator {n d h : Nat} (r : Family n d h) : 10*h ≠ 7*n := by
  unfold Family at r; omega

inductive Layer where
  | edition | cited | author | text
  deriving DecidableEq

def direct : Layer → Bool
  | .text => true
  | _ => false

def layers : List (Nat × Layer) :=
  [(7,.cited),(8,.edition),(16,.author),(17,.author),(18,.author),(19,.author),(20,.cited)]

theorem noTransfer : layers.all (fun p => !direct p.2) = true ∧ direct .text := by decide

def findings : List Finding := [
  ⟨"SH00.share", "原序“十居其七”若以死亡者为分母，能否改以全族为分母？",
   [⟨"SH00", 1, "《傷寒雜病論》"⟩,
    ⟨"SH00", 3, "《傷寒論》（宋本）"⟩,
    ⟨"SH00", 14, "張仲景原序"⟩,
    ⟨"SH00", 17, "余宗族素多，向餘二百。建安紀年以來，猶未十稔，其死亡者，三分有二，傷寒十居其七。"⟩],
   ["按原序所述不足十年，向余二百暂取大于二百。两个比例先按精确数读，未排除概数读法。"],
   "210 人、140 人死亡、其中 98 人属伤寒是一组相容赋值。此读法下占全族十五分之七，改用全族作七成的分母会矛盾。无从据此确定实际人数。",
   .refuted, [``exampleFamily, ``nested, ``denominator],
   obj [("display",str "宗族叙事"),("example",array ([210,140,98].map num)),("ratio",array ([7,15].map num))]⟩,
  ⟨"SH00.source", "校序与原序可否直接算正文规则？",
   [⟨"SH00", 5, "林億校序"⟩,
    ⟨"SH00", 7, "故晉皇甫謐序《甲乙針經》云"⟩,
    ⟨"SH00", 8, "今先校定張仲景《傷寒論》十卷，總二十二篇，證外合三百九十七法，除重複，定有一百一十二方，今請頒行。"⟩,
    ⟨"SH00", 9, "太子右贊善大夫臣　　　　　高保衡"⟩,
    ⟨"SH00", 10, "尚書屯田員外郎臣　　　　　孫　奇"⟩,
    ⟨"SH00", 11, "尚書司封郎中秘閣校理臣　　林　億"⟩,
    ⟨"SH00", 12, "等　謹上"⟩,
    ⟨"SH00", 16, "余每覽越人入虢之診，望齊侯之色"⟩,
    ⟨"SH00", 17, "撰用《素問》、《九卷》、《八十一難》、《陰陽大論》、《胎臚藥錄》，并平脈辨證，為《傷寒雜病論》合十六卷"⟩,
    ⟨"SH00", 18, "人稟五常，以有五臟"⟩,
    ⟨"SH00", 19, "按寸不及尺，握手不及足；人迎、趺陽，三部不參；動數發息，不滿五十。"⟩,
    ⟨"SH00", 20, "孔子云：生而知之者上，學則亞之。多聞博識，知之次也。余素尚方術，請事斯語。"⟩],
   ["按标题分层。第7行取皇甫谧转引，第8行取高保衡、孙奇、林亿等所署校序的编次，第20行取引孔子语。",
    "第16至19行分别保留越人事迹与劝学、取材与撰述、五行五脏与医家谱系、诊察不备之批评。只有正文能直接以正文名义引证。"],
   "所选序文均不能直接作正文依据。原序十六卷和校序十卷各有对象。校序所报三百九十七法、一百一十二方未据序文认作实际去重计数。",
   .proved, [``noTransfer],
   obj [("display",str "序文归属"),("lines",array (layers.map fun p => obj [("line",num p.1),("direct",flag (direct p.2))]))]⟩]

end MedicalHarness.Studies.SH00
