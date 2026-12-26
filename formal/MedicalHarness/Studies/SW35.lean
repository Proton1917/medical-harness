import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW35
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨749, [⟨.before, "伤寒"⟩, ⟨.after, "伤风"⟩, ⟨.context, "以时作"⟩], ⟨.title, "寒疟"⟩⟩,
  ⟨749, [⟨.before, "伤寒"⟩, ⟨.after, "伤风"⟩, ⟨.context, "以时作"⟩], ⟨.relation, "先寒后热"⟩⟩,
  ⟨751, [⟨.before, "伤风"⟩, ⟨.after, "伤寒"⟩, ⟨.context, "以时作"⟩], ⟨.title, "温疟"⟩⟩,
  ⟨751, [⟨.before, "伤风"⟩, ⟨.after, "伤寒"⟩, ⟨.context, "以时作"⟩], ⟨.relation, "先热后寒"⟩⟩,
  ⟨751, [⟨.sign, "但热"⟩, ⟨.absence, "寒"⟩], ⟨.title, "瘅疟"⟩⟩,
  ⟨771, [⟨.subject, "足太阳之疟"⟩], ⟨.sign, "腰痛"⟩⟩,
  ⟨771, [⟨.subject, "足太阳之疟"⟩], ⟨.sign, "头重"⟩⟩,
  ⟨771, [⟨.subject, "足太阳之疟"⟩], ⟨.relation, "先寒后热"⟩⟩,
  ⟨776, [⟨.subject, "足厥阴之疟"⟩], ⟨.sign, "腰痛"⟩⟩,
  ⟨776, [⟨.subject, "足厥阴之疟"⟩], ⟨.sign, "少腹满"⟩⟩,
  ⟨785, [⟨.subject, "脾"⟩, ⟨.event, "移寒"⟩, ⟨.site, "肝"⟩], ⟨.sign, "痈肿筋挛"⟩⟩,
  ⟨786, [⟨.subject, "脾"⟩, ⟨.event, "移热"⟩, ⟨.site, "肝"⟩], ⟨.sign, "惊衄"⟩⟩,
  ⟨796, [⟨.subject, "肺咳"⟩], ⟨.sign, "咳"⟩⟩,
  ⟨796, [⟨.subject, "肺咳"⟩], ⟨.sign, "喘息有音"⟩⟩,
  ⟨796, [⟨.subject, "心咳"⟩], ⟨.sign, "咳"⟩⟩,
  ⟨796, [⟨.subject, "心咳"⟩], ⟨.sign, "心痛"⟩⟩,
  ⟨796, [⟨.subject, "肝咳"⟩], ⟨.sign, "咳"⟩⟩,
  ⟨796, [⟨.subject, "肝咳"⟩], ⟨.sign, "两胁下痛"⟩⟩,
  ⟨796, [⟨.subject, "脾咳"⟩], ⟨.sign, "咳"⟩⟩,
  ⟨796, [⟨.subject, "脾咳"⟩], ⟨.sign, "右胁下痛"⟩⟩,
  ⟨796, [⟨.subject, "肾咳"⟩], ⟨.sign, "咳"⟩⟩,
  ⟨796, [⟨.subject, "肾咳"⟩], ⟨.sign, "腰背相引痛"⟩⟩,
  ⟨798, [⟨.subject, "脾咳"⟩, ⟨.context, "不已"⟩], ⟨.site, "胃受"⟩⟩,
  ⟨798, [⟨.subject, "肝咳"⟩, ⟨.context, "不已"⟩], ⟨.site, "胆受"⟩⟩,
  ⟨798, [⟨.subject, "肺咳"⟩, ⟨.context, "不已"⟩], ⟨.site, "大肠受"⟩⟩,
  ⟨798, [⟨.subject, "心咳"⟩, ⟨.context, "不已"⟩], ⟨.site, "小肠受"⟩⟩,
  ⟨798, [⟨.subject, "肾咳"⟩, ⟨.context, "不已"⟩], ⟨.site, "膀胱受"⟩⟩,
  ⟨798, [⟨.context, "久咳不已"⟩], ⟨.site, "三焦受"⟩⟩]

theorem onset :
    (∀ m, Valid rules [⟨.before, "伤寒"⟩, ⟨.after, "伤风"⟩, ⟨.context, "以时作"⟩] m → m ⟨.title, "寒疟"⟩) ∧
    OpenAt rules [⟨.before, "伤风"⟩, ⟨.after, "伤寒"⟩, ⟨.context, "以时作"⟩] ⟨.title, "寒疟"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem transfer :
    (∀ m, Valid rules [⟨.subject, "脾"⟩, ⟨.event, "移寒"⟩, ⟨.site, "肝"⟩] m → m ⟨.sign, "痈肿筋挛"⟩) ∧
    OpenAt rules [⟨.subject, "脾"⟩, ⟨.event, "移热"⟩, ⟨.site, "肝"⟩] ⟨.sign, "痈肿筋挛"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem cough :
    (∀ m, Valid rules [⟨.subject, "心咳"⟩] m → m ⟨.sign, "咳"⟩) ∧
    OpenAt rules [⟨.sign, "咳"⟩] ⟨.subject, "肺咳"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem persistent :
    (∀ m, Valid rules [⟨.subject, "肾咳"⟩, ⟨.context, "不已"⟩] m → m ⟨.site, "膀胱受"⟩) ∧
    OpenAt rules [⟨.subject, "肾咳"⟩] ⟨.site, "膀胱受"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.before, "伤寒"⟩, ⟨.after, "伤风"⟩, ⟨.context, "以时作"⟩],
  [⟨.before, "伤风"⟩, ⟨.after, "伤寒"⟩, ⟨.context, "以时作"⟩],
  [⟨.subject, "脾"⟩, ⟨.event, "移寒"⟩, ⟨.site, "肝"⟩],
  [⟨.subject, "脾"⟩, ⟨.event, "移热"⟩, ⟨.site, "肝"⟩],
  [⟨.subject, "心咳"⟩],
  [⟨.sign, "咳"⟩],
  [⟨.subject, "肾咳"⟩, ⟨.context, "不已"⟩],
  [⟨.subject, "肾咳"⟩]]


def attack (origin gap k : Nat) := origin + gap*k
theorem period (o g k : Nat) : attack o g (k+1) = attack o g k + g := by
  simp [attack, Nat.mul_succ, Nat.add_assoc]
theorem distinct (o k : Nat) :
    attack o 1 (k+1) = attack o 1 k + 1 ∧
    attack o 2 (k+1) ≠ attack o 2 k + 1 := by
  rw [period,period o 2]
  omega
def times (g : Nat) := Json.array ((List.range 4).map fun k => Json.num (attack 1 g k))

def findings : List Finding := [
  { id := "SW35.order"
    question := "寒风先后、移寒移热、咳之久暂分别改变哪些结论？"
    evidence := [⟨"SW35", 749, "歧伯曰：「夏傷於大暑，其汗大出，腠理開發，因遇夏氣淒滄之水寒，藏於腠理皮膚之中，秋傷於風則病成矣。夫寒者，陰氣也。風者，陽氣也。先傷於寒而後傷於風，故先寒而後熱也。病以時作，名曰寒瘧。」"⟩,
      ⟨"SW35", 751, "歧伯曰：「此先傷於風而後傷於寒，故先熱而後寒也，亦以時作，名曰溫瘧。其但熱而不寒者，陰氣先絕，陽氣獨發，則少氣煩寃，手足熱而欲嘔，名曰癉瘧。」"⟩,
      ⟨"SW35", 771, "足太陽之瘧，令人腰痛、頭重，寒從背起。先寒後熱，熇熇暍暍然。熱止，汗出，難已，刺郄中出血。"⟩,
      ⟨"SW35", 776, "足厥陰之瘧，令人腰痛，少腹滿，小便不利，如癃狀，非癃也。數便意，恐懼，氣不足，腹中悒悒。刺足厥陰。"⟩,
      ⟨"SW35", 785, "歧伯曰：「腎移寒於肝，癰腫少氣。脾移寒於肝，癰腫筋攣。肝移寒於心，狂，隔中。心移寒於肺，肺消。肺消者，飲一溲二，死不治。肺移寒於腎，為涌水。涌水者，按腹不堅，水氣客於大腸，疾行則鳴濯濯，如囊裹漿水之病也。"⟩,
      ⟨"SW35", 786, "脾移熱於肝，則為驚衂。肝移熱於心，則死。心移熱於肺，傳為鬲消。肺移熱於腎，傳為柔痓。腎移熱於脾，傳為虛、腸澼，死不可治。"⟩,
      ⟨"SW35", 792, "歧伯對曰：「五藏六府皆令人欬，非獨肺也。」"⟩,
      ⟨"SW35", 796, "歧伯曰：「肺欬之狀，欬而喘息有音，甚則唾血。心欬之狀，欬則心痛，喉中介介如梗狀，甚則咽腫喉痹。肝欬之狀，欬則兩脇下痛，甚則不可以轉，轉則兩胠下滿。脾欬之狀，欬則右脇下痛，陰陰引肩背，甚則不可以動，動則欬劇。腎欬之狀，欬則腰背相引而痛，甚則欬涎。」"⟩,
      ⟨"SW35", 798, "歧伯曰：「五藏之久欬乃移於六府，脾欬不已則胃受之，胃欬之狀，欬而嘔，嘔甚則長蟲出。肝欬不已則膽受之，膽欬之狀，欬嘔膽汁。肺欬不已則大腸受之，大腸欬狀，欬而遺失。心欬不已則小腸受之，小腸欬狀，欬而失氣，氣與欬俱失。腎欬不已則膀胱受之，膀胱欬狀，欬而遺溺。久欬不已則三焦受之，三焦欬狀，欬而腹滿，不欲食飲，此皆聚於胃，關於肺，使人多涕唾，而面浮腫氣逆也。」"⟩]
    premises := ["疟发先后按寒风先后分别处理，脾移肝固定起止只改寒热。不已另作持续条件。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "寒疟、温疟先后相反。脾移肝寒热异候。心咳可见咳，单凭咳不能定为肺咳，肾咳若无不已信息则不能断定膀胱受。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``onset, ``transfer, ``cough, ``persistent]
    data := examples },
  { id := "SW35.gap"
    question := "日作与间日而作在第几次出现次日差别？"
    evidence := [⟨"SW35", 740, "帝曰：「其間日而作者，何也？」"⟩,
      ⟨"SW35", 741, "歧伯曰：「其氣之舍深，內薄於陰，陽氣獨發，陰邪內著，陰與陽爭不得出，是以間日而作也。」"⟩,
      ⟨"SW35", 743, "歧伯曰：「邪氣客於風府，循膂而下。衛氣一日一夜大會於風府，其明日，日下一節，故其作也晏，此先客於脊背也。每至於風府則腠理開，腠理開則邪氣入，邪氣入則病作，以此日作稍益晏也。其出於風府，日下一節，二十五日下至骶骨，二十六日入於脊內，注於伏膂之脈。其氣上行九日，出於缺盆之中，其氣日高，故作日益早也。其間日發者，由邪氣內薄於五藏，橫連募原也。其道遠，其氣深，其行遲，不能與衛氣俱行，不得皆出，故間日乃作也。」"⟩,
      ⟨"SW35", 759, "帝曰：「時有間二日，或至數日發，或渴，或不渴，其故何也？」"⟩,
      ⟨"SW35", 760, "歧伯曰：「其間日者，邪氣與衛氣客於六府，而有時相失，不能相得，故休數日乃作也。瘧者，陰陽更勝也，或甚，或不甚，故或渴，或不渴。」"⟩]
    premises := ["首次均取第一日，间日暂按隔一日复发。只计日序，发作在日内早晚另记，休数日不固定为间日。"]
    result := "第二次即分为第二日和第三日。相邻两次分别相距一日与两日，不从日益晏推断隔日。"
    status := .proved
    proofs := [``period, ``distinct]
    data := Json.obj [("日作",times 1),("间日",times 2)] }]

end MedicalHarness.Studies.SW35

