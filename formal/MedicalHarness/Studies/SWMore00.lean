import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore00
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def editingRules : List Rule := [
  ⟨8, [⟨.subject, "王冰"⟩, ⟨.time, "唐宝应"⟩, ⟨.relation, "先师藏卷"⟩], ⟨.action, "次注"⟩⟩,
  ⟨17, [⟨.stage, "一篇重出"⟩], ⟨.number, "别立二名"⟩⟩,
  ⟨17, [⟨.stage, "两论并吞"⟩], ⟨.number, "都为一目"⟩⟩,
  ⟨17, [⟨.stage, "问答未已"⟩], ⟨.action, "别树篇题"⟩⟩,
  ⟨17, [⟨.subject, "王冰"⟩, ⟨.event, "访求"⟩], ⟨.number, "历十二年"⟩⟩,
  ⟨19, [⟨.stage, "简脱文断"⟩, ⟨.context, "义不相接"⟩], ⟨.action, "搜经迁补"⟩⟩,
  ⟨19, [⟨.stage, "篇目坠缺"⟩, ⟨.context, "指事不明"⟩], ⟨.action, "量意加字"⟩⟩,
  ⟨19, [⟨.stage, "篇论吞并"⟩, ⟨.context, "义不相涉"⟩, ⟨.context, "闿名目"⟩], ⟨.action, "区分类别"⟩⟩,
  ⟨19, [⟨.stage, "所加字"⟩], ⟨.action, "朱书"⟩⟩]

theorem editingRows : Supports editingRules := everyRow _

theorem editingTest1 : Test editingRules
    [⟨.stage, "一篇重出"⟩]
    [⟨.stage, "两论并吞"⟩] ⟨.number, "别立二名"⟩ :=
  test (by decide) (by decide)

theorem editingTest2 : Test editingRules
    [⟨.subject, "王冰"⟩, ⟨.time, "唐宝应"⟩, ⟨.relation, "先师藏卷"⟩]
    [⟨.subject, "王冰"⟩, ⟨.relation, "先师藏卷"⟩] ⟨.action, "次注"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW00.editing"
    question := "同一“卷”或“篇”可否据字面直接计数？"
    premises := ["按两序各自转述，重出、并吞和校补各为一类编辑情形。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW00", 8, "迄唐寶應中，太僕王冰篤好之，得先師所藏之卷，大為次註，猶是三皇遺文爛然可觀，惜乎唐令列之醫學，付之執技之流，而薦紳先生罕言之。去聖已遠，其術晻昧，是以文注紛錯，義理混淆，殊不知《三墳》之餘，帝王之高致，聖賢之能事，唐堯之授四時，虞舜之齊七政，神禹修六府，以興帝功，文王推六子，以敘卦氣，伊尹調五味以致君，箕子陳五行以佐世，其致一也。奈何以至精至微之道，傳之以至下至淺之人，其不廢絕，為已幸矣。"⟩,
      ⟨"SW00", 17, "冰弱齡慕道，夙好養生，幸遇真經，式為龜鏡，而世本紕繆，篇目重疊，前後不倫，文義懸隔，施行不易，披㑹亦難，歲月既淹，襲以成弊，或一篇重出而別立二名，或兩論併吞而都為一目，或問答未已，別樹篇題，或脫簡不書而云世闕，重經合而冠鍼服，併〈方宜〉而為〈欬篇〉，隔〈虛實〉而為〈逆從〉，合〈經絡〉而為〈論要〉，節〈皮部〉為〈經絡〉，退〈至教〉以先鍼，諸如此流，不可勝數。且將升岱嶽，非逕奚為，欲詣扶桑，無舟莫適。乃精勤博訪，而并有其人，歷十二年，方臻理要，詢謀得失，深遂夙心。"⟩,
      ⟨"SW00", 19, "其中簡脫文斷，義不相接者，捜求經論所有，遷移以補其處。篇目墜缺，指事不明者，量其意趣，加字以昭其義。篇論吞并，義不相涉，闕漏名目者，區分事類，別目以冠篇首。君臣請問，禮儀乖失者，考校尊卑，增益以光其意。錯簡碎文，前後重疊者，詳其指趣，削去繁雜，以存其要。辭理秘密，難粗論述者，別撰《玄珠》，以陳其道。凡所加字，皆朱書其文，使今古必分，字不雜糅。庶厥昭彰聖旨，敷暢玄言，有如列宿高懸，奎張不亂，深泉淨瀅，鱗介咸分，君臣無夭枉之期，夷夏有延齡之望。俾工徒勿誤，學者惟明，至道流行，徽音累屬，千載之後，方知大聖之慈惠無窮。時大唐寶應元年歲次壬寅序。"⟩]
    status := .proved
    result := "王冰所说重出可一篇二名，并吞可两论一目。换为并吞后不再取得一篇二名。宋序述次注不推出经文原有注文。"
    proofs := [``SWCore.coherent, ``editingRows, ``editingTest1, ``editingTest2]
    data := describe editingRules [
      [⟨.stage, "一篇重出"⟩],
      [⟨.stage, "两论并吞"⟩],
      [⟨.subject, "王冰"⟩, ⟨.time, "唐宝应"⟩, ⟨.relation, "先师藏卷"⟩],
      [⟨.subject, "王冰"⟩, ⟨.relation, "先师藏卷"⟩]] [
      (8,"宋校书者回顾唐代传本，不归给王冰本人。")] }]

end MedicalHarness.Studies.SWMore00

