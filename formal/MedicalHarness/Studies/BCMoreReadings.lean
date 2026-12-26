import MedicalHarness.Studies.BCMoreCore

/-! 逐条替换读法。各主体和待辨析词直接取自原表，不复制另一张底表。 -/
namespace MedicalHarness.Studies.BCMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Evidence
open MedicalHarness.Studies.BCCore

def trialsBC001 : List Trial := [
  interpret BC001.rows[5] BC001.rows[5].all[0] BC001.rows[5].all[0].cells[12]
    (.effect, "作湯", "除", "痹") (some (.effect, "", "除", "痹"))
    "甲把除痹接到作汤，乙依句号另起。后一读只省去本项的作汤标记。" [BC001.rows[5].main.cells[10]],
  ownership BC001.rows[5] BC001.rows[5].all[2] BC001.rows[5].all[1] BC001.rows[5].all[2].cells[0]
    "久服统领轻身、不老，两项一起回接干地黄，或接前句生者。",
  ownership BC001.rows[5] BC001.rows[5].all[3] BC001.rows[5].all[1] BC001.rows[5].all[3].cells[0]
    "生川泽可作全条末记，也可就近归生者。生为处所句的动词，不再新建生者。",
  ownership BC001.rows[7] BC001.rows[7].all[2] BC001.rows[7].all[1] BC001.rows[7].all[2].cells[0]
    "久服管明目、轻身、延年，比较接菟丝子或接汁，不把去面䵟移给主名。",
  ownership BC001.rows[7] BC001.rows[7].all[3] BC001.rows[7].all[1] BC001.rows[7].all[3].cells[0]
    "生川泽田野可回接主名或记取汁材料的来源。",
  ownership BC001.rows[7] BC001.rows[7].all[4] BC001.rows[7].all[1] BC001.rows[7].all[4].cells[0]
    "蔓延草木之上承接生境。乙只解释为取汁植物的生长形态，不能说汁液自身蔓延。",
  interpret BC001.rows[8] BC001.rows[8].all[0] BC001.rows[8].all[0].cells[9]
    (.indication, "", "", "傷熱") none
    "伤热与火烂并列时，甲试作治字下的病证。逐血气之后没有再写治，乙留作未分角色的原词。",
  interpret BC001.rows[8] BC001.rows[8].all[0] BC001.rows[8].all[0].cells[10]
    (.indication, "", "", "火爛") none
    "火烂可随伤热列所治，乙因动词承接不明暂不分派。不把火字转成制法。",
  ownership BC001.rows[9] BC001.rows[9].all[2] BC001.rows[9].all[1] BC001.rows[9].all[2].cells[0]
    "海滨、池泽并读。乙只标茎所从出的来源，不能把浴汤制法移给茺蔚子。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC001 : rowCheck trialsBC001 = true := by decide

def trialsBC011 : List Trial := [
  ownership BC011.rows[8] BC011.rows[8].all[2] BC011.rows[8].all[1] BC011.rows[8].all[2].cells[0]
    "其根另句后列产地，甲回到薏苡仁，乙就近接根，平泽及田野整体保留。",
  ownership BC011.rows[10] BC011.rows[10].all[2] BC011.rows[10].all[1] BC011.rows[10].all[2].cells[0]
    "叶名小草后列川谷。乙只接叶的来源，不因此把小草补作远志主名。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC011 : rowCheck trialsBC011 = true := by decide

def trialsBC046 : List Trial := [
  interpret BC046.rows[4] BC046.rows[4].all[0] BC046.rows[4].all[0].cells[9]
    (.indication, "", "", "下血") (some (.effect, "", "下", "血"))
    "甲接治瘀血等病证，乙按与止血并列的动宾结构读。两读都不预设下与止的因果次序。",
  ownership BC046.rows[7] BC046.rows[7].all[2] BC046.rows[7].all[1] BC046.rows[7].all[2].cells[0]
    "久服句后生平泽可接旋花，亦可仅记前述根的来源。利小便仍归根。",
  ownership BC046.rows[11] BC046.rows[11].all[2] BC046.rows[11].all[1] BC046.rows[11].all[2].cells[0]
    "比较景天与花。花下主女人漏下赤白不因生川谷归属改变而扩展。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC046 : rowCheck trialsBC046 = true := by decide

def trialsBC064 : List Trial := [
  interpret BC064.rows[6] BC064.rows[6].all[0] BC064.rows[6].all[0].cells[14]
    (.effect, "", "止", "舌乾") (some (.indication, "", "", "舌乾"))
    "甲让止字兼领口焦、舌干，乙取舌干为另列病证。后句的久服不回溯至此。" [BC064.rows[6].main.cells[13]],
  ownership BC064.rows[7] BC064.rows[7].all[2] BC064.rows[7].all[1] BC064.rows[7].all[2].cells[0]
    "比较榆皮与其实。其实尤良的评价独立保留。",
  interpret BC064.rows[9] BC064.rows[9].all[1] BC064.rows[9].all[1].cells[1]
    (.effect, "久服", "", "耐老") none
    "甲只试亦等兼及前句久服耐老，乙暂不指定相等的项目。即使甲读成立也不连带复制性味、毒性。" [BC064.rows[9].main.cells[12]],
  interpret BC064.rows[14] BC064.rows[14].all[0] BC064.rows[14].all[0].cells[11]
    (.indication, "", "", "齆鼻") none
    "甲将独立的齆鼻回接治字，乙保留孤立短句。两读都不把前句久服当作本句明文。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC064 : rowCheck trialsBC064 = true := by decide

def trialsBC079 : List Trial := [
  ownership BC079.rows[1] BC079.rows[1].all[2] BC079.rows[1].all[1] BC079.rows[1].all[2].cells[0]
    "比较大枣与叶，不把覆麻黄的条件带入生平泽。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC079 : rowCheck trialsBC079 = true := by decide

def trialsBC090 : List Trial := [
  interpret BC090.rows[16] BC090.rows[16].all[0] BC090.rows[16].all[0].cells[7]
    (.indication, "", "", "下膿血") (some (.effect, "", "下", "膿血"))
    "甲将下脓血列为泄利、肠澼旁的病证。乙把下作动作，脓血作对象，暂不补入人群。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC090 : rowCheck trialsBC090 = true := by decide

def trialsBC111 : List Trial := [
  ownership BC111.rows[0] BC111.rows[0].all[2] BC111.rows[0].all[1] BC111.rows[0].all[2].cells[0]
    "比较龙骨与龙齿。川谷及岩水岸土穴中死龙处保留为一段，不拆出多个独立出处。",
  interpret BC111.rows[4] BC111.rows[4].all[6] BC111.rows[4].all[6].cells[2]
    (.nature, "", "", "溫") (some (.indication, "", "", "溫"))
    "甲把温作黑雌鸡的性。乙试作治字下列举的原词，不补温病二字，也不承接丹雄鸡的微温。",
  ownership BC111.rows[4] BC111.rows[4].all[10] BC111.rows[4].all[9] BC111.rows[4].all[10].cells[0]
    "比较丹雄鸡与末名鸡白蠹。中间的黑雌鸡、鸡子等未随两读取得新属性。",
  ownership BC111.rows[5] BC111.rows[5].all[2] BC111.rows[5].all[1] BC111.rows[5].all[2].cells[0]
    "比较雁肪与肉，生池泽另起，不承接肉下的久服。",
  ownership BC111.rows[7] BC111.rows[7].all[3] BC111.rows[7].all[2] BC111.rows[7].all[3].cells[0]
    "比较蜂子与末名土蜂子。两读均不自动赋给中间的大黄蜂子。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC111 : rowCheck trialsBC111 = true := by decide

def trialsBC121 : List Trial := [
  ownership BC121.rows[0] BC121.rows[0].all[2] BC121.rows[0].all[1] BC121.rows[0].all[2].cells[0]
    "比较干姜与生者。生川谷另起，不据生字将温和微温合并。",
  ownership BC121.rows[2] BC121.rows[2].all[2] BC121.rows[2].all[1] BC121.rows[2].all[2].cells[0]
    "比较葛根与葛谷。下利十岁以上的范围不因产地判读而改变。",
  ownership BC121.rows[10] BC121.rows[10].all[2] BC121.rows[10].all[1] BC121.rows[10].all[2].cells[0]
    "比较蠡实与花、叶合称，不从合称分出花、叶两个独立的地点判断。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC121 : rowCheck trialsBC121 = true := by decide

def trialsBC141 : List Trial := [
  ownership BC141.rows[1] BC141.rows[1].all[2] BC141.rows[1].all[1] BC141.rows[1].all[2].cells[0]
    "比较茅根与其苗。山谷、田野整体保留，主下水不移给根。",
  ownership BC141.rows[6] BC141.rows[6].all[2] BC141.rows[6].all[1] BC141.rows[6].all[2].cells[0]
    "比较酸浆与其实。川泽及人家田园中不承接产难条件。",
  interpret BC141.rows[8] BC141.rows[8].all[0] BC141.rows[8].all[0].cells[8]
    (.indication, "", "", "腹中急") none
    "甲在急后断句，腹中急作病证。乙试把急与除连读，只搁置腹中急这一判断，原表下一项仍保留。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC141 : rowCheck trialsBC141 = true := by decide

def trialsBC161 : List Trial := [
  interpret BC161.rows[6] BC161.rows[6].all[1] BC161.rows[6].all[1].cells[1]
    (.indication, "", "", "見鬼精物") (some (.effect, "", "", "見鬼精物"))
    "甲按花所主的病证读，乙按所致读。两读都不把下一分句的多食或狂走提前。",
  ownership BC161.rows[6] BC161.rows[6].all[2] BC161.rows[6].all[1] BC161.rows[6].all[2].cells[0]
    "比较云实与花。生川谷不带多食或久服的条件。",
  interpret BC161.rows[13] BC161.rows[13].all[0] BC161.rows[13].all[0].cells[11]
    (.effect, "久服", "強", "志") (some (.effect, "", "強", "志"))
    "甲让久服越过句号统领强志，乙从强志另起。两读都与前面的多食分开。" [BC161.rows[13].main.cells[9]],
  interpret BC161.rows[13] BC161.rows[13].all[0] BC161.rows[13].all[0].cells[12]
    (.effect, "久服", "益", "力") (some (.effect, "", "益", "力"))
    "甲把益力纳入久服的延续，乙只列益力。不能由益力补作益气力。" [BC161.rows[13].main.cells[9]],
  interpret BC161.rows[13] BC161.rows[13].all[0] BC161.rows[13].all[0].cells[13]
    (.effect, "久服", "通", "神") (some (.effect, "", "通", "神"))
    "甲让久服续至通神，乙按句界解除承接。通神与通神明仍各存原词。" [BC161.rows[13].main.cells[9]],
  interpret BC161.rows[18] BC161.rows[18].all[0] BC161.rows[18].all[0].cells[4]
    (.indication, "", "", "下熱氣") (some (.effect, "", "下", "熱氣"))
    "甲把下热气整体作为治的宾语。乙以治领起动作下，热气为动作对象，两种句法分开。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC161 : rowCheck trialsBC161 = true := by decide

def trialsBC181 : List Trial := [
  ownership BC181.rows[3] BC181.rows[3].all[2] BC181.rows[3].all[1] BC181.rows[3].all[2].cells[0]
    "比较吴茱萸与根，川谷单列。根下的温仍保留原来主体。",
  ownership BC181.rows[4] BC181.rows[4].all[4] BC181.rows[4].all[3] BC181.rows[4].all[4].cells[0]
    "比较桑根白皮与末名五木耳。桑耳黑者的条件不因地点而推广。",
  interpret BC181.rows[14] BC181.rows[14].all[0] BC181.rows[14].all[0].cells[6]
    (.effect, "", "安", "志") none
    "甲以顿号分读，先只取安志。乙整存安志、厌食，暂不抽取安志。厌食的角色仍待考。",
  ownership BC181.rows[16] BC181.rows[16].all[2] BC181.rows[16].all[1] BC181.rows[16].all[2].cells[0]
    "比较桑上寄生与其实。保留川谷桑树上，不缩为山谷或川谷。",
  ownership BC181.rows[17] BC181.rows[17].all[3] BC181.rows[17].all[2] BC181.rows[17].all[3].cells[0]
    "比较柳花与末称实。叶的主治另记，不能据生川泽分配给三者。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC181 : rowCheck trialsBC181 = true := by decide

def trialsBC201 : List Trial := [
  ownership BC201.rows[1] BC201.rows[1].all[2] BC201.rows[1].all[1] BC201.rows[1].all[2].cells[0]
    "比较干漆与生漆，保留生漆作为状态，不把生川谷的生混作药名。",
  ownership BC201.rows[2] BC201.rows[2].all[2] BC201.rows[2].all[1] BC201.rows[2].all[2].cells[0]
    "比较石南与实。生山谷与前面三个动作分开。",
  ownership BC201.rows[7] BC201.rows[7].all[2] BC201.rows[7].all[1] BC201.rows[7].all[2].cells[0]
    "比较蓼实与马蓼。两名中同有蓼字不能补足生境归属。",
  ownership BC201.rows[8] BC201.rows[8].all[3] BC201.rows[8].all[2] BC201.rows[8].all[3].cells[0]
    "比较葱实与末名薤。茎作为第三种对象保持独立。",
  interpret BC201.rows[13] BC201.rows[13].all[0] BC201.rows[13].all[0].cells[5]
    (.description, "", "", "多熱") (some (.condition, "", "", "多熱"))
    "甲把多热作为独立叙述。乙把多热作为令人烦的条件标记。本处不把多热改作多食。",
  interpret BC201.rows[14] BC201.rows[14].all[0] BC201.rows[14].all[0].cells[7]
    (.indication, "", "", "下血") (some (.effect, "", "下", "血"))
    "甲接治字，乙与利五脏一样按动作读。后段麻子另起，不共享此项。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC201 : rowCheck trialsBC201 = true := by decide

def trialsBC216 : List Trial := [
  interpret BC216.rows[0] BC216.rows[0].all[0] BC216.rows[0].all[0].cells[12]
    (.effect, "", "益", "肝") none
    "甲在益肝后试断，乙按原词整体保留。明月不改明目，不从异字补眼部功效。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC216 : rowCheck trialsBC216 = true := by decide

def trialsBC224 : List Trial := [
  ownership BC224.rows[1] BC224.rows[1].all[3] BC224.rows[1].all[2] BC224.rows[1].all[3].cells[0]
    "比较白马茎与悬蹄的动物来源，不把地点当作悬蹄独立生活的环境。",
  interpret BC224.rows[14] BC224.rows[14].all[0] BC224.rows[14].all[0].cells[8]
    (.indication, "", "", "下血") (some (.effect, "", "下", "血"))
    "甲将下血归入治五癃的病证列举。乙与破石淋、利小便水道的动作列举相接。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC224 : rowCheck trialsBC224 = true := by decide

def trialsBC241 : List Trial := [
  ownership BC241.rows[1] BC241.rows[1].all[2] BC241.rows[1].all[1] BC241.rows[1].all[2].cells[0]
    "比较乌头与其汁。乙所指为取汁之物的来源，煎之不统领生山谷。",
  interpret BC241.rows[14] BC241.rows[14].all[0] BC241.rows[14].all[0].cells[6]
    (.indication, "", "", "發溫瘧") (some (.effect, "", "發", "溫瘧"))
    "甲以发温疟为所治表述，乙试取发为动作。不能据此把药名校成目录常山。",
  ownership BC241.rows[18] BC241.rows[18].all[2] BC241.rows[18].all[1] BC241.rows[18].all[2].cells[0]
    "比较青葙子与另列的子。平谷道傍保留全句，不在这里判两主体同一。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC241 : rowCheck trialsBC241 = true := by decide

def trialsBC261 : List Trial := [
  interpret BC261.rows[9] BC261.rows[9].all[0] BC261.rows[9].all[0].cells[10]
    (.effect, "熨", "殺", "鬼精物") (some (.effect, "", "殺", "鬼精物"))
    "甲以熨兼管后句，乙以熨止于除痈肿。此处只验制法的作用范围。" [BC261.rows[9].main.cells[8]]]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC261 : rowCheck trialsBC261 = true := by decide

def trialsBC281 : List Trial := [
  interpret BC281.rows[11] BC281.rows[11].all[0] BC281.rows[11].all[0].cells[12]
    (.effect, "", "蕩蓧", "五臟六腑") none
    "甲试把荡蓧整体作动作、五脏六腑作对象。乙因蓧字存疑保留全句，不比附荡涤。",
  ownership BC281.rows[15] BC281.rows[15].all[2] BC281.rows[15].all[1] BC281.rows[15].all[2].cells[0]
    "比较郁李仁与根。高山川谷及丘陵作为同一处所段。",
  ownership BC281.rows[18] BC281.rows[18].all[2] BC281.rows[18].all[1] BC281.rows[18].all[2].cells[0]
    "比较梓白皮与花、叶合称。饲猪不支配生山谷。",
  ownership BC281.rows[19] BC281.rows[19].all[3] BC281.rows[19].all[2] BC281.rows[19].all[3].cells[0]
    "比较桐叶与花。另列的皮不因甲乙选择自动取得地点。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC281 : rowCheck trialsBC281 = true := by decide

def trialsBC305 : List Trial := [
  ownership BC305.rows[0] BC305.rows[0].all[5] BC305.rows[0].all[4] BC305.rows[0].all[5].cells[0]
    "比较桃核仁与末名桃蠹，不逐级复制给桃花、桃枭、桃毛。",
  ownership BC305.rows[4] BC305.rows[4].all[3] BC305.rows[4].all[2] BC305.rows[4].all[3].cells[0]
    "比较大豆黄卷与赤小豆。生大豆一段不因处所句而获得同样判断。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC305 : rowCheck trialsBC305 = true := by decide

def trialsBC311 : List Trial := [
  ownership BC311.rows[6] BC311.rows[6].all[3] BC311.rows[6].all[2] BC311.rows[6].all[3].cells[0]
    "比较铁落与末名铁，保留生平泽的原措辞，不将地点赋给中间的铁精。",
  ownership BC311.rows[8] BC311.rows[8].all[2] BC311.rows[8].all[1] BC311.rows[8].all[2].cells[0]
    "比较粉锡与锡镜鼻。只检验产地承接，不据此增补材料或工艺。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC311 : rowCheck trialsBC311 = true := by decide

def trialsBC327 : List Trial := [
  interpret BC327.rows[3] BC327.rows[3].all[0] BC327.rows[3].all[0].cells[11]
    (.effect, "", "", "氣通腠理") (some (.description, "", "", "氣通腠理"))
    "甲作所述效果，乙按状态描述保留气为主语，不省字改成通腠理。",
  interpret BC327.rows[13] BC327.rows[13].all[0] BC327.rows[13].all[0].cells[8]
    (.effect, "", "敗", "漆") (some (.indication, "", "", "敗漆"))
    "甲将败、漆分读为动作和对象。乙将败漆作为治字下的整体，不补漆疮等未见字。",
  interpret BC327.rows[15] BC327.rows[15].all[0] BC327.rows[15].all[0].cells[6]
    (.indication, "", "", "下血赤白") (some (.effect, "", "下", "血赤白"))
    "甲从五痔、阴蚀等并列病证读，乙把下作动作。赤白并保留，不拆成两条。",
  interpret BC327.rows[15] BC327.rows[15].all[0] BC327.rows[15].all[0].cells[9]
    (.pairing, "酒者", "殺", "之") none
    "甲试读酒者为条件并按配伍关系暂存杀之，所指仍为原字之。乙不指定配伍，不能补出相杀对象。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC327 : rowCheck trialsBC327 = true := by decide

def trialsBC346 : List Trial := [
  ownership BC346.rows[2] BC346.rows[2].all[2] BC346.rows[2].all[1] BC346.rows[2].all[2].cells[0]
    "比较石蚕与其肉所取来源，原文利水道仍归肉。",
  interpret BC346.rows[4] BC346.rows[4].all[0] BC346.rows[4].all[0].cells[9]
    (.effect, "", "", "好色") (some (.description, "", "", "好色"))
    "甲与生子、补中并列为所述作用，乙仅保留状态描写。不以好颜色替换。",
  interpret BC346.rows[18] BC346.rows[18].all[0] BC346.rows[18].all[0].cells[8]
    (.indication, "", "", "下血") (some (.effect, "", "下", "血"))
    "甲与腹痛、五癃并列，乙与利水道同作动宾分析。其他下血用例不能代替本条判读。"]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem checkedBC346 : rowCheck trialsBC346 = true := by decide

def trials := [trialsBC001, trialsBC011, trialsBC046, trialsBC064, trialsBC079, trialsBC090, trialsBC111, trialsBC121, trialsBC141, trialsBC161, trialsBC181, trialsBC201, trialsBC216, trialsBC224, trialsBC241, trialsBC261, trialsBC281, trialsBC305, trialsBC311, trialsBC327, trialsBC346].flatten

/-- 先从 365 条旧记录独立枚举，再核对各处的主体、句子、次序和比较结果。 -/
def required := BC346.allRows.flatMap unresolved

#guard required.length == 70
#guard required.eraseDups.length == required.length
#guard (trials.map Trial.key) == required
#guard trials.all (fun x => x.sources.all (fun c => has [x.drug] c))
#guard (trials.countP (fun x => x.sources.any (·.kind == .uncertain))) == 29
#guard (trials.countP (fun x => x.sources.any (·.scope == .context))) == 41

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem allSites : trials.map Trial.key = required ∧ required.length = 70 := ⟨rfl, rfl⟩

def questions : List Finding := [
  issue "BC001" trialsBC001 [``allSites, ``checkedBC001],
  issue "BC011" trialsBC011 [``allSites, ``checkedBC011],
  issue "BC046" trialsBC046 [``allSites, ``checkedBC046],
  issue "BC064" trialsBC064 [``allSites, ``checkedBC064],
  issue "BC079" trialsBC079 [``allSites, ``checkedBC079],
  issue "BC090" trialsBC090 [``allSites, ``checkedBC090],
  issue "BC111" trialsBC111 [``allSites, ``checkedBC111],
  issue "BC121" trialsBC121 [``allSites, ``checkedBC121],
  issue "BC141" trialsBC141 [``allSites, ``checkedBC141],
  issue "BC161" trialsBC161 [``allSites, ``checkedBC161],
  issue "BC181" trialsBC181 [``allSites, ``checkedBC181],
  issue "BC201" trialsBC201 [``allSites, ``checkedBC201],
  issue "BC216" trialsBC216 [``allSites, ``checkedBC216],
  issue "BC224" trialsBC224 [``allSites, ``checkedBC224],
  issue "BC241" trialsBC241 [``allSites, ``checkedBC241],
  issue "BC261" trialsBC261 [``allSites, ``checkedBC261],
  issue "BC281" trialsBC281 [``allSites, ``checkedBC281],
  issue "BC305" trialsBC305 [``allSites, ``checkedBC305],
  issue "BC311" trialsBC311 [``allSites, ``checkedBC311],
  issue "BC327" trialsBC327 [``allSites, ``checkedBC327],
  issue "BC346" trialsBC346 [``allSites, ``checkedBC346]]

end MedicalHarness.Studies.BCMore
