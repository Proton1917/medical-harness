import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW42
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨885, [⟨.time, "春甲乙"⟩, ⟨.event, "伤风"⟩], ⟨.title, "肝风"⟩⟩,
  ⟨885, [⟨.time, "夏丙丁"⟩, ⟨.event, "伤风"⟩], ⟨.title, "心风"⟩⟩,
  ⟨885, [⟨.time, "季夏戊己"⟩, ⟨.event, "伤邪"⟩], ⟨.title, "脾风"⟩⟩,
  ⟨885, [⟨.time, "秋庚辛"⟩, ⟨.event, "中邪"⟩], ⟨.title, "肺风"⟩⟩,
  ⟨885, [⟨.time, "冬壬癸"⟩, ⟨.event, "中邪"⟩], ⟨.title, "肾风"⟩⟩,
  ⟨896, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩], ⟨.kind, "痹"⟩⟩,
  ⟨896, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩, ⟨.degree, "风胜"⟩], ⟨.kind, "行痹"⟩⟩,
  ⟨896, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩, ⟨.degree, "寒胜"⟩], ⟨.kind, "痛痹"⟩⟩,
  ⟨896, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩, ⟨.degree, "湿胜"⟩], ⟨.kind, "著痹"⟩⟩,
  ⟨898, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩, ⟨.time, "冬"⟩], ⟨.kind, "骨痹"⟩⟩,
  ⟨900, [⟨.context, "骨痹不已"⟩, ⟨.event, "复感邪"⟩], ⟨.site, "内舍肾"⟩⟩,
  ⟨898, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩, ⟨.time, "春"⟩], ⟨.kind, "筋痹"⟩⟩,
  ⟨900, [⟨.context, "筋痹不已"⟩, ⟨.event, "复感邪"⟩], ⟨.site, "内舍肝"⟩⟩,
  ⟨898, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩, ⟨.time, "夏"⟩], ⟨.kind, "脉痹"⟩⟩,
  ⟨900, [⟨.context, "脉痹不已"⟩, ⟨.event, "复感邪"⟩], ⟨.site, "内舍心"⟩⟩,
  ⟨898, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩, ⟨.time, "至阴"⟩], ⟨.kind, "肌痹"⟩⟩,
  ⟨900, [⟨.context, "肌痹不已"⟩, ⟨.event, "复感邪"⟩], ⟨.site, "内舍脾"⟩⟩,
  ⟨898, [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩, ⟨.time, "秋"⟩], ⟨.kind, "皮痹"⟩⟩,
  ⟨900, [⟨.context, "皮痹不已"⟩, ⟨.event, "复感邪"⟩], ⟨.site, "内舍肺"⟩⟩,
  ⟨921, [⟨.context, "肝气热"⟩, ⟨.sign, "筋膜干"⟩], ⟨.kind, "筋痿"⟩⟩,
  ⟨921, [⟨.context, "脾气热"⟩, ⟨.sign, "肌肉不仁"⟩], ⟨.kind, "肉痿"⟩⟩,
  ⟨921, [⟨.context, "肾气热"⟩, ⟨.sign, "骨枯髓减"⟩], ⟨.kind, "骨痿"⟩⟩,
  ⟨936, [⟨.degree, "阳气衰"⟩, ⟨.site, "下"⟩], ⟨.kind, "寒厥"⟩⟩,
  ⟨936, [⟨.degree, "阴气衰"⟩, ⟨.site, "下"⟩], ⟨.kind, "热厥"⟩⟩]

theorem three :
    (∀ m, Valid rules [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩] m → m ⟨.kind, "痹"⟩) ∧
    OpenAt rules [⟨.context, "风"⟩] ⟨.kind, "痹"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem reinfection :
    (∀ m, Valid rules [⟨.context, "骨痹不已"⟩, ⟨.event, "复感邪"⟩] m → m ⟨.site, "内舍肾"⟩) ∧
    OpenAt rules [⟨.context, "骨痹不已"⟩] ⟨.site, "内舍肾"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem collapse :
    (∀ m, Valid rules [⟨.degree, "阳气衰"⟩, ⟨.site, "下"⟩] m → m ⟨.kind, "寒厥"⟩) ∧
    OpenAt rules [⟨.degree, "阴气衰"⟩, ⟨.site, "下"⟩] ⟨.kind, "寒厥"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem wilt :
    (∀ m, Valid rules [⟨.context, "肝气热"⟩, ⟨.sign, "筋膜干"⟩] m → m ⟨.kind, "筋痿"⟩) ∧
    OpenAt rules [⟨.context, "肝气热"⟩] ⟨.kind, "筋痿"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem liver :
    (∀ m, Valid rules [⟨.time, "春甲乙"⟩, ⟨.event, "伤风"⟩] m → m ⟨.title, "肝风"⟩) ∧
    OpenAt rules [⟨.event, "伤风"⟩] ⟨.title, "肝风"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "风"⟩, ⟨.context, "寒"⟩, ⟨.context, "湿"⟩, ⟨.context, "杂至"⟩],
  [⟨.context, "风"⟩],
  [⟨.context, "骨痹不已"⟩, ⟨.event, "复感邪"⟩],
  [⟨.context, "骨痹不已"⟩],
  [⟨.degree, "阳气衰"⟩, ⟨.site, "下"⟩],
  [⟨.degree, "阴气衰"⟩, ⟨.site, "下"⟩],
  [⟨.context, "肝气热"⟩, ⟨.sign, "筋膜干"⟩],
  [⟨.context, "肝气热"⟩],
  [⟨.time, "春甲乙"⟩, ⟨.event, "伤风"⟩],
  [⟨.event, "伤风"⟩]]


def together : List Fact := [⟨.context,"风"⟩,⟨.context,"寒"⟩,⟨.context,"湿"⟩,⟨.context,"杂至"⟩]
def winter := together ++ [⟨.time,"冬"⟩,⟨.degree,"风胜"⟩]
theorem overlap :
    ∃ m, Valid rules winter m ∧ m ⟨.kind,"骨痹"⟩ ∧ m ⟨.kind,"行痹"⟩ :=
  ⟨_, coherent _ _, by decide, by decide⟩
theorem notExhausted :
    ∃ m, Valid rules together m ∧ m ⟨.kind,"痹"⟩ ∧
      ¬m ⟨.kind,"行痹"⟩ ∧ ¬m ⟨.kind,"痛痹"⟩ ∧ ¬m ⟨.kind,"著痹"⟩ :=
  ⟨_, coherent _ _, by decide, by decide, by decide, by decide⟩

def findings : List Finding := [
  { id := "SW42.inputs"
    question := "风、痹、痿、厥各项条件可否只留一项？"
    evidence := [⟨"SW42", 885, "風寒客於脈而不去，名曰癘風，或名曰寒熱。以春甲乙傷於風者，為肝風。以夏丙丁傷於風者，為心風。以季夏戊己傷於邪者，為脾風。以秋庚辛中於邪者，為肺風。以冬壬癸中於邪者，為腎風。風中五藏六府之俞，亦為藏府之風，各入其門戶，所中則為偏風。。"⟩,
      ⟨"SW42", 896, "歧伯對曰：「風寒濕三氣雜至，合而為痹也。其風氣勝者，為行痹。寒氣勝者，為痛痹。濕氣勝者，為著痹也。」"⟩,
      ⟨"SW42", 898, "歧伯曰：「以冬遇此者為骨痹。以春遇此者為筋痹。以夏遇此者為脈痹。以至陰遇此者為肌痹。以秋遇此者為皮痹。」"⟩,
      ⟨"SW42", 900, "歧伯曰：「五藏皆有合，病久而不去者，內舍於其合也。故骨痹不已，復感於邪，內舍於腎。筋痹不已，復感於邪，內舍於肝。脈痹不已，復感於邪，內舍於心。肌痹不已，復感於邪，內舍於脾。皮痹不已，復感於邪，內舍於肺。所謂痹者，各以其時，重感於風寒濕之氣也。"⟩,
      ⟨"SW42", 921, "心氣熱，則下脈厥而上，上則下脈虛，虛則生脈痿，樞折挈脛，縱而不任地也。肝氣熱則膽泄，口苦，筋膜乾，筋膜乾則筋急而攣，發為筋痿。脾氣熱則胃乾而渴，肌肉不仁，發為肉痿。腎氣熱，則腰脊不舉，骨枯而髓減，發為骨痿。」"⟩,
      ⟨"SW42", 936, "歧伯對曰：「陽氣衰於下則為寒厥，陰氣衰於下則為熱厥。」"⟩]
    premises := ["杂至是风寒湿共在的附加条件。痿段保留中间病候。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "风一项不触发三气杂至的痹。骨痹内舍肾需不已且复感。热厥与寒厥分以阴、阳气衰于下为据。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``three, ``reinfection, ``collapse, ``wilt, ``liver]
    data := examples },
  { id := "SW42.axes"
    question := "两分类轴必互斥且每一痹必分入行痛著之一吗？"
    evidence := [⟨"SW42", 896, "歧伯對曰：「風寒濕三氣雜至，合而為痹也。其風氣勝者，為行痹。寒氣勝者，為痛痹。濕氣勝者，為著痹也。」"⟩,
      ⟨"SW42", 898, "歧伯曰：「以冬遇此者為骨痹。以春遇此者為筋痹。以夏遇此者為脈痹。以至陰遇此者為肌痹。以秋遇此者為皮痹。」"⟩]
    premises := ["不预设三气必有一胜。不把遇病时令等同于所胜。"]
    result := "冬遇且风胜时，骨痹与行痹可并列。只给三气杂至，存在痹成立而行痛著均不成立的模型。未据此否定同一轴内互斥。"
    status := .refuted
    proofs := [``overlap, ``notExhausted]
    data := records rules [winter,together] }]

end MedicalHarness.Studies.SW42

