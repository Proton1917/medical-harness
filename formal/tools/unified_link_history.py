"""按底本回查 400 条路径，将观察日、事件先后、前件身份与预断分开。内存试验。"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from dataclasses import dataclass, replace
from io import StringIO
from itertools import product, combinations
import json

from global_closure import accepted
from global_document import load
from global_ledger import require
from global_math import BOOKS
from global_named import joined
from global_solver_trials import _audit, _solve
from global_witness import expand
from unified_cases import DISPUTED, load_cases
from unified_inference import DATA, TOPIC, Examiner
from unified_transfer_scope import (EXTRA, SOURCES, additional, classify, inspect_routes,
    law_set, local_parallels, read_receivers, refs, trial, verify_text)


# 接收律、裁读、原文锚、见证中须能定位的先后、解释限制。
# @ 为所交的这一候。未另列时，同诊其余普通前件归在此处。
# 数字是原子号。# 是病日起算的一段闭区间，逗号分上下界。
# > 只要求前后，绝非等距。额补的实事与原有给证的时序展开分开。
# 事件文字只在本处解释，不能据此给其他病者或其他方本补条件。
TABLE = [
    ("16974 16976 16978", "定位", "有所擊墮", "23873 > @", "击坠后尚有恶血。允许刺处依原分项读法"),
    ("16975 16977 16979", "另据", "若肉傷，痛未已", "23875 > @", "痛未已若明指当下头痛，已有本处所见"),
    ("16980-16982", "定位", "日作者", "前日发作 > 昨日发作 ~1 > @ ~1", "日作按此前逐日发生，若包括本次头痛则本书自足"),
    ("20298", "定位", "醉以入房，汗出當風", "28863 > @", "汗与当风同次，取醉以入房在先的读法"),
    ("20300", "定位", "入房汗出浴", "28867 > @ > 6079", "汗在入房与浴之间"),
    ("24466", "定位", "頭痛至七日以上自愈", "@ > 35090 #7,∞", "自愈是已给后事，只回释行其经尽"),
    ("25132 25137 25138", "定位", "八九日不解，表證仍在", "太阳病初 #1 > @ #8,9", "只在八九日仍有表证时以争热无汗入证"),
    ("25133 25134", "定位", "服藥已微除", "太阳病初 #1 > @ #8,9 > 服药 > 35909", "无汗在服前，35909 为服后"),
    ("25135", "补事", "劇者必衄", "太阳病初 #1 > @ #8,9 > 服药 > 35909 +剧", "在此只问剧者之预断，实际衄须另记"),
    ("25136", "定位", "衄乃解", "太阳病初 #1 > @ #8,9 > 服药 > 35909 > 衄 > 35913", "另给衄后，不以剧者必衄造病史"),
    ("25568-25569", "定位", "若不差，身體疼痛", "@ > -36445 4203", "先见头痛，继以不差身痛"),
    ("25572-25573", "补事", "先下而不愈，因復發汗", "+太阳病 +先下不愈 > +复发汗 > 36450 > @", "试取本条冒家承上文，不把复施汗法当后来汗出"),
    ("25574", "补事", "裏未和，然後復下之", "+太阳病 +先下不愈 > +复发汗 > 36450 > @ > 36453 36454", "表和里未和另给，复下只论主张"),
    ("26369", "定位", "而復惡寒汗出", "37495 > @", "复恶寒已有前件，汗定位在后段，不强推上次也有汗"),
    ("26966 26969", "定位", "過經乃可下之", "@ > 36708 38315", "汗谵至过经须下，不能提前给许可"),
    ("26967-26968", "定位", "下之若早", "@ > 34959", "汗谵后过早下，语言乱是预断"),
    ("26970", "定位", "下之愈", "@ > 36708 38315 > 下 > 34810", "过经再下，以下后为限"),
    ("27405", "定位", "脈緊，至七八日，自下利", "37224 > @ #7,8", "先紧而后紧去。自利在后，欲解不作已解"),
    ("27690", "定位", "或利止脈不出者", "38383 39156 > @ 35692 39162", "下利清谷、微欲绝与后来的利止脉不出分开"),
    ("27759-27760", "定位", "得之二三日，口燥，咽乾", "少阴病起 #1 > @ #2,3", "只在此窗另有狐蚀下部，口燥仍须给出"),
    ("27775-27776", "定位", "必數更衣，反少者", "@ > 39249", "用所给反少，不兑现先说的必数"),
    ("27804", "定位", "先厥後發熱", "1478 > @", "在后来的发热时无汗，利止为预期"),
    ("27805", "定位", "若不止，必便膿血", "1478 > @ > -35692", "不止是再观察，不能用预期代替"),
    ("28021", "定位", "設復緊，為未解", "@ > 39569", "先数后复紧，今自愈不代复查"),
    ("28161", "定位", "吐已下斷，汗出而厥", "39752 39753 > @", "到吐已下断时两项均有据，此后再见汗厥"),
    ("28465", "定位", "利不休，則胸中如蟲齧", "下 > 40124 > @", "下后利不休再核极寒诸候"),
    ("29714", "定位", "三、四日，目赤如鳩眼", "@ #3,4", "仅在三四日本窗同见五候"),
    ("29715", "定位", "七、八日，目四眥", "@ #7,8", "仅在七八日本窗同见五候"),
    ("29716-29717", "定位", "若能食者，膿已成也", "41504 #3,4 > @ 41505 #7,8", "前一眼征独立留史，当前另核能食。另验双窗推导"),
    ("31326-31327", "另据", "腹滿時減，復如故", "起初满 > 43407 > @ 43408", "若时减及复如故明属此腹满，末次满已可恢复"),
    ("31435", "另据", "腹滿不減", "起初满 > @ 38623", "须有初次满的参照，同腹不减读法下末次仍满"),
    ("31436", "另据", "減不足言", "起初满 > @ 38624", "采稍减仍满的读法，非先不减再减"),
    ("31890", "定位", "欲自利，利反快", "44144 44145 > @", "欲自利不能给出已利"),
    ("31891", "定位", "雖利，心下續堅滿", "44144 44145 > @ > 39649", "反快由同次利支得。续坚满只论利后"),
    ("32461", "定位", "身體洪腫，汗出乃愈", "44842 > @", "洪肿后汗出，结局另论"),
    ("32481", "定位", "其人不渴，汗出即愈", "34927 33806 44867 44868 -6434 > @", "先验前段诸候，汗出所涉仍是本病段"),
    ("32548", "定位", "若小便自利及汗出者", "下利 > @", "下利后同见，预期不是实愈"),
    ("33465", "补事", "必鬱冒，汗出而解", "35651 38383 39586 45910 46118 > +郁冒 > @", "若以郁冒为必经，需另记实见"),
    ("34061-34062", "定位", "續之數十日不解", "46847 > @ ~30", "数十日不解、时时有热均取给证，不定天数"),
    ("34273 34275 34277 34279", "定位", "暮即發熱", "下血起 > @ ~30", "按已采下血读。暮热与数十日另给，推断半产不当独立病史"),
    ("34281", "定位", "曾經半產", "47119 > 下血起 > @ ~30", "曾经半产、少腹瘀血不去依原表另给"),
    ("41737-41739", "待义", "蓋初則陽火上閉", "@", "第三日若为耳聋初见可试，不能指定为初病第一日"),
    ("41740", "待义", "繼則陽亢陰竭", "初 > @", "须辨继指耳聋进展或温病进展"),
    ("41741-41742", "待义", "若再以小柴胡湯直升少陽", "@ > 57712", "须另证温病所指及阳亢阴竭，施用在后"),
    ("41743", "异时", "瑭於溫病六、七日以外", "@ #6,∞", "取最宽迟窗仍与第三日不交，且是作者既往经历"),
    ("14228", "补事", "汗出以巾拭身", "+本次药熨 > @", "药熨所指须为此处实作"),
    ("16821", "定位", "其可刺者，急取之，不汗出則泄", "23625 > 23627 > @", "急取后查无汗"),
    ("16828", "定位", "熱病已得汗出，而脈尚躁，喘且復熱", "已得汗 > @", "复热实给，不能拿吴注所预期来补"),
    ("23320 23322", "定位", "汗出而愈，下之即死", "33262 > @", "依原程序另有实作，读为施后汗而非汗即施法"),
    ("24693", "定位", "一日再發者，汗出必解", "服桂枝汤 > 前发 > @ ~0", "当日再发另有据，必解仍属判断"),
    ("24777", "定位", "服桂枝湯，或下之", "35241 > @", "服后仍有原候"),
    ("24778", "定位", "或下之，仍頭項強痛", "12419 > @", "下后仍有原候"),
    ("24801-24802", "定位", "得之便厥，咽中乾", "误与桂枝 > @", "咽干限误与后，复阳属目的"),
    ("24867", "待义", "更飲甘草乾薑湯", "前治 > @", "问答所述继用不能移为别人的用药史"),
    ("24941", "定位", "醫反下之，利遂不止", "34927 35688 > 35691 > @", "下后仍利时喘汗"),
    ("24991-24993", "定位", "汗出惡風者，不可服之，服之則", "@ > 35750", "禁前汗与误服后汗分开"),
    ("25236", "定位", "發汗後，不可更行桂枝湯", "发汗 > @", "发汗后此诊汗出而喘"),
    ("26500", "定位", "下後，不可更行桂枝湯", "下 > @", "下后此诊汗出而喘"),
    ("26800-26801", "定位", "若下之，則腹滿，小便難", "@ > 12419", "咽干和原腹满在下前，结论是下后"),
    ("26991-26993", "定位", "若發汗則躁", "@ > 34973", "本次已汗，后又施发汗"),
    ("26994-26996", "定位", "若加溫針", "@ > 35028", "本次已汗，后加温针"),
    ("26997", "定位", "若下之，則胃中空虛", "@ > 12419", "先汗后下"),
    ("26998", "定位", "心中懊憹，舌上胎者", "@ > 下 > 35215 37143 38353 38354 38355", "下后另核胃空等条件"),
    ("27072", "定位", "無汗而喘者，發汗則愈", "@ > 发汗 > 35052", "无汗在前，实作后所论愈另定位"),
    ("27413-27414", "定位", "而強發之，必動其血", "@ > 38849", "强发后不能预定出血部位"),
    ("27415 27417", "定位", "或從口鼻", "@ > 38849 > 38852", "口鼻出血是另给的后事"),
    ("27416 27418", "定位", "或從目出者", "@ > 38849 > 38853", "目出是另给的后事"),
    ("30740", "定位", "欲作風水，發汗則愈", "@ > 34973", "先喘躁，再发汗，欲作不算已作"),
    ("35593 35597", "定位", "熱病已得汗，脈尚躁而喘", "已得汗 > @", "限吴注预期及可能，不作实见复热"),
    ("38710", "定位", "下後汗出", "下 > @", "先下，后见汗，另给阳明温病"),
    ("24506-24507", "定位", "若一服汗出病差", "桂枝汤一服 > @", "本方首服后，与病差合取"),
    ("24514", "补事", "若不汗出，乃服至二、三劑", "+桂枝汤一剂尽 +病证犹在 > +更作服 > @", "重者服后无汗。方本在前，剂与服分开"),
    ("25026", "定位", "一服汗者，停後服", "大青龙汤一服 > @", "本方首服后，不移用服前之汗"),
    ("25400", "补事", "多飲暖水，汗出愈", "+伤寒五苓散实服 > +多饮暖水 > @", "只在所论服法后"),
    ("26273", "补事", "初服微煩，復服", "柴胡桂枝干姜汤初服 > +微烦 > 复服 > @", "试读承初服微烦，另核复服"),
    ("28005", "补事", "如炊三斗米頃", "+麻黄升麻汤初服 > +二服 > +三服 > @", "令尽后核，间隔依原文不换分钟"),
    ("29204", "补事", "汗不出，食頃", "+栝蒌桂枝汤实服 > @ > 40894", "食顷后啜粥为主张"),
    ("29886", "补事", "溫服，汗出愈", "+白虎加桂枝汤实服 > @", "服后所说汗"),
    ("30263", "补事", "當小汗，薄覆脊", "+续命汤实服 > +薄覆脊凭几坐 > @", "当小汗不代汗出"),
    ("32141", "补事", "多飲暖水，汗出愈", "+金匮五苓散实服 > +多饮暖水 > @", "预期取金匮方本"),
    ("32819", "补事", "當汗出，如蟲行皮中", "+桂枝去芍药加麻黄细辛附子汤实服 > @", "当汗不作实见，如虫行皮中仍独给"),
    ("33385", "补事", "汗出即愈", "+文蛤汤实服 > @", "只取服后预期"),
    ("25547 29171", "补事", "不可發汗，汗出則", "+发汗 > @", "疮家两书同段，误施另给"),
    ("25549-25552 33038-33041", "补事", "汗出必額上陷", "+发汗 > @", "衄家两书先禁再述后果，脉急紧和紧急仍分存"),
    ("28027 33463", "补事", "汗出必脹滿", "+攻表 > @", "下利清谷两书，攻表不可直接换成发汗"),
    ("28361-28362", "补事", "汗出則四肢厥逆冷", "+发汗 > @", "咳而小便利或失小便两支"),
    ("32577", "补事", "當發汗乃愈", "+发汗 > @", "另试必须已施且已见汗，既不以当作已，也不以汗代施"),
    ("33054", "补事", "汗出即寒慄而振", "+发表 > @", "与第87条对读，前文发表另给"),
    ("29353 32629", "预断", "脈浮身重", "@", "第208条必重不代本次身重"),
    ("29490 29492", "预断", "身熱疼重", "@", "身重与脉微弱同次，身热身痛另给"),
    ("33940", "预断", "身重，小便不利", "@", "妊娠有水气另给，洒淅恶寒的同义还须辨"),
    ("46103", "预断", "身重汗少", "@", "夏月小儿暑痉另给"),
    ("26855-26856", "部位", "手足濈然汗出者", "@", "另须手足范围，本条内部身重转用另试"),
    ("17806", "待义", "刺之必已", "@ > 25158", "先病后施刺，明堂五色及平博广大另给，何病待核"),
    ("24211", "待义", "若兩感於寒而病者", "5546 > @", "所病须属两感，季节脉只能交有病"),
    ("23778", "待义", "若汗出、髮潤、喘不休者", "@", "肺先绝的比较病段和命绝语境"),
    ("26826", "定位", "反無汗而小便利", "@ > 38116 6917 38117 #2,3", "取初无汗而后呕咳厥的读法，苦头痛为预断"),
    ("32713-32715", "另据", "汗沾衣，色正黃如柏汁", "@", "若所验是这次所出黄汗，本次已有汗。入水是另一次"),
    ("34014", "待义", "故當汗出，陰陽乃復", "亡阴血虚 > @", "需核是否限承上产妇，未单用当汗"),
    ("40285", "待义", "若系中風，汗出則", "@", "假设的中风支，不倒填本案"),
    ("20172", "待义", "黃赤者，多熱氣", "@", "热争面赤不证常色"),
    ("16797-16799", "待义", "短氣息短不屬", "@", "短气判法须核"),
    ("24404-24405 29294-29295", "待义", "頭痛鼻塞而煩", "@", "面黄与心热争面赤及湿家语境"),
    ("32947", "待义", "腹滿者難治", "@", "黑疸承前范围"),
    ("46037-46039", "待义", "有汗為柔痙", "@", "吴氏述仲景，寒痉承前范围"),
    ("16666", "部位", "不得汗出", "@", "不得汗与无汗的判准"),
    ("16913 16915", "部位", "出不至足", "@", "足部与全身汗及咳衄"),
    ("17085-17087", "部位", "腰痛，痛上寒", "@", "腰部寒热或俯仰范围"),
    ("39107-39108", "部位", "但頭汗出，身無汗", "@", "头与身分部，发黄仍按预断"),
    ("32864-32866", "病类", "飽則發煩頭眩，小便必難", "@ > 28790", "同病段脉迟而后饱，必难不作已难"),
    ("32867", "病类", "此欲作穀疸", "@ > 45396", "另给饱食后诸实见，不从预断给欲作谷疸"),
    ("32868", "病类", "雖下之，腹滿如故", "@ > 45398", "虽下实指及腹满的参照另核"),
    ("34192-34195", "病类", "陽明病、下血讝語", "@", "血室语境与同病段另核"),
    ("34196", "病类", "濈然汗出者愈", "@ > 刺期门 > 38308 38312", "头汗在前，濈然汗出在后"),
    ("5372", "病类", "其留於筋骨之間", "@", "筋骨寒多非霍乱寒多"),
    ("20228-20230", "病类", "在腸胃之時", "@", "须限虚邪在肠胃时及此寒多"),
    ("31366 31540", "病类", "寒多者", "@", "方本与寒多诊断范围"),
    ("28115", "病类", "寒多不用水者", "@", "不饮和不用、寒多判法"),
    ("28557", "病类", "寒多者便清穀", "35901 > @", "复下后寒多的范围"),
    ("34003", "病类", "亡血復汗，寒多", "46760 > @", "新产亡血复汗后的寒多"),
    ("40127", "病类", "有瘀血者，加桃仁", "@", "瘀血同指和方本"),
    ("38201", "病类", "治產後瘀血", "产 > @", "主治不能倒推出病者拒按"),
    ("45361-45362", "病类", "產後瘀血實證", "产 > @", "产后瘀血实证及拒按另给"),
    ("24217 24223", "同文", "陽明受病也", "@", "原文已有经脉联系，不倒推发病日与寸尺脉"),
    ("24228 24232 24237", "同文", "太陰受病也", "@", "平行经脉不能补脉诊"),
]

# 按来源读计日，不把病因叙述或阶段词换算为天数。
SOURCE_DAYS = {3555:(2,2),3561:(3,3),3567:(4,4),3571:(5,5),3576:(6,6),
               3618:(3,3),26792:(2,2),26798:(7,8)}
APPLY = {"定位","补事","另据"}

# 有同义原子时也送入所在事件的旧表。发汗实作与汗出所见、方本与服用各分开。
# 其余处置只作本处有序的原文记录，不增医学词义。
TOKENS={"+发汗":33262,"发汗":33262,"+太阳病":34927,"+先下不愈":36447,"+复发汗":35959,
        "+剧":35072,"+桂枝汤一剂尽":35168,"+病证犹在":35169,"+微烦":36365,
        "服桂枝汤":35241,"桂枝汤一服":35241,"大青龙汤一服":35750,
        "已得汗":721,"下":12419,"下利":35651}


def index_plans(p, roots, rows):
    plans = {}
    for ids, status, quote, order, scope in TABLE:
        for d in law_set(ids):
            ks = refs(p["laws"], d)
            require(d not in plans and any(quote in roots[k.split("@")[0]]["text"] for k in ks),
                    ("接收原文",d,quote))
            require(order.count("@")==1 and ("+" in order)==(status=="补事"), ("时序",d))
            plans[d]=(status,quote,order,scope)
    require(len(rows)==400 and set(plans)=={r[2] for r in rows} and len(plans)==201,
            "原表余项已变")
    return plans


def subtable():
    # 复用原分母和分类。这里的判别在已扣除原转引、兼候相反和极小输入改变之后。
    doc = load(DATA)
    g = joined(doc["global"])
    p = g["program"]
    active = list(accepted(p["laws"],"joint"))
    fixed = set(g["clinical"]["profiles"]["joint"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    require(len(active)==53382 and len(fixed)==34 and active==g["profiles"]["joint"]["active"],
            "有据联合配置改变")
    full = Examiner(p,active,fixed,shared)
    books = {b:Examiner(p,list(accepted(p["laws"],"joint",{b})),fixed,shared,b) for b in BOOKS}
    found = inspect_routes(full,books)
    receivers = read_receivers()
    with redirect_stdout(StringIO()):
        roots=verify_text(doc,g,found,receivers)
        parallels=local_parallels(p,books,found)
        bad,reduced=additional(p,full,books,found)
    rows=[r for r in found if classify(r,receivers,parallels,bad,reduced) in
          ("另须条件","诊断或预断待证")]
    return g,full,roots,rows


def local_reading(p,full,last):
    """‘必’止于身重，或兼摄后三候。只在第208条后四支保留条内使用。
    直接所见仍能照旧触发。此处以各所见或条内前句的判断分别补足各位置。
    """
    edges = {p["laws"][b][1]:p["laws"][b][0][0] for b in range(53442,last+1)}
    require(p["laws"][53442][:2]==[[38153],33721] and
            p["atoms"][38153][0]=="necessary" and p["atoms"][33721]==["observed","身重"],
            "208条语气或位置变动")
    extra=[]
    for i in range(26853,26857):
        body,head=p["laws"][i][:2]
        require(set(edges)<=set(body),"208条后段前件改变")
        # 四个前句共用一组充分条件。任何一条改用前句时该组条件已全，
        # 因而可全用前句，无须 2^4 份逐行展开。
        require(all(set(p["laws"][a][0]) <= set(body)-set(edges)
                    for a in range(26849,26853)), "不能共用前件")
        extra.append((f"208/{i}",[edges.get(v,v) for v in body],head))
    return trial(p,full,extra,exclude=range(53442,last+1))


def variation(p,full,rows):
    """原律、全撤、只留本条以及扩大预断，每组固定用于所有路径。"""
    narrow=local_reading(p,full,53442)
    broad=local_reading(p,full,53445)
    tests=[trial(p,full,[],exclude=(53442,)),narrow,broad]
    result=[]
    for test in tests:
        missing=[(a,b,d) for a,b,d,k,q in rows if test.status(k,q)=="两可"]
        require(all((a,b,d) in missing or test.status(k,q)=="必然" for a,b,d,k,q in rows),
                "语气试验遇到别的限制")
        result.append(missing)
    require([len(m) for m in result]==[10,6,27] and all(b==53442 for _,b,_ in result[1]),
            ("预断范围变化",list(map(len,result))))
    for a,b,d,k,q in rows:
        if b!=53442:
            continue
        require(narrow.status(k,38153)=="必然" and narrow.status(k,33721)=="两可" and
                narrow.status(k|{33721},q)=="必然" and narrow.status(k|{33721},q,a)=="必然"
                and narrow.status(k|{-33721},q)=="两可",("必要不等于实见",d))
    print("预断改读，原目标转两可", [dict(Counter(b for a,b,d in m)) for m in result])
    return narrow,broad


@dataclass(frozen=True)
class Visit:
    episode: tuple
    time: int
    day: int
    known: frozenset
    events: frozenset


@dataclass(frozen=True)
class Step:
    lo: int
    hi: int | None
    at_source: bool
    gap: int | None
    explicit: frozenset
    events: frozenset


def parse(order):
    out=[]
    for phase in order.split(">"):
        lo,hi,gap=1,None,None
        atoms,words=set(),set()
        for word in phase.split():
            if word.startswith("#"):
                bounds=word[1:].split(",")
                lo=int(bounds[0])
                hi=None if bounds[-1]=="∞" else int(bounds[-1])
            elif word.startswith("~"):
                gap=int(word[1:])
            elif word.lstrip("-").isnumeric():
                atoms.add(int(word))
            elif word!="@":
                words.add(word)
        out.append(Step(lo,hi,"@" in phase,gap,frozenset(atoms),frozenset(words)))
    return out


def timing(steps,a):
    """在同一人、病程、发作内按前后赋严格次序。日序只要求不倒走。
    先填最早日。~ 给同日或固定日差的见证，~30 只是数十日的一例。
    """
    days=[]
    for s in steps:
        lo,hi=SOURCE_DAYS.get(a,(1,None)) if s.at_source else (1,None)
        value=max(days[-1] if days else 1,s.lo,lo)
        if s.gap is not None:
            require(days and value<=days[-1]+s.gap,"须另选日期")
            value=days[-1]+s.gap
        if any(h is not None and value>h for h in (hi,s.hi)):
            return None
        days.append(value)
    return days


def events(steps,days,k,episode):
    moved=set().union(*(s.explicit for s in steps))
    require(moved<=k,("旧外给未落实",moved-k))
    result=[]
    for i,(s,day) in enumerate(zip(steps,days)):
        seen=s.explicit | (k-moved if s.at_source else set())
        seen=seen | {TOKENS[t] for t in s.events if t in TOKENS}
        result.append(Visit(episode,i,day,frozenset(seen),s.events))
    return result


def sequenced(steps,visits,anchor):
    """同一次记录的有序子序列，保留中间同日另诊和旁项，不能用一件顶两件。
    只检查日期与登记事件。所交征象由原律在该诊另验，不作为时间开关。
    """
    if anchor not in visits:
        return False
    # 每一步保留全部可达的末事件。下一个片段须接到其中同一个末事件。
    reached=[None]
    for s in steps:
        options=[]
        for v in visits:
            if v.episode!=anchor.episode or (s.at_source and v!=anchor):
                continue
            if v.day<s.lo or (s.hi is not None and v.day>s.hi):
                continue
            if not s.explicit<=v.known or not s.events<=v.events:
                continue
            if any(TOKENS[t] not in v.known for t in s.events if t in TOKENS):
                continue
            if any(u is None or (u.time<v.time and u.day<=v.day and
                   (s.gap is None or u.day+s.gap==v.day)) for u in reached):
                options.append(v)
        reached=options
    return bool(reached)


def guarded(p,narrow,plans):
    """在本研究内有实质时序候选的接收律上加可计算的时序条件。
    相同条件用同一位置，只表示见证通过，不能解释成一个新症候。
    """
    keys=sorted({order for status,_,order,_ in plans.values() if status in APPLY})
    tags={key:len(p["atoms"])+i for i,key in enumerate(keys)}
    parsed={key:parse(key) for key in keys}
    laws=list(narrow.laws)
    for d,(status,_,order,_) in plans.items():
        if status in APPLY:
            body,head,kind,cites=laws[d]
            laws[d]=[body+[tags[order]],head,kind,cites]
    program=dict(p,laws=laws,atoms=p["atoms"]+[["event_order",key] for key in keys])
    examiner=Examiner(program,narrow.active,narrow.fixed,narrow.shared)
    return program,examiner,tags,parsed


def own_reading(program,exam,tags,plans):
    """五处局部读法。无此序列的部位和病程实参，不能从孤立的‘不减’等生成腹满。"""
    readings=[
        (16975,[23875,23876],23872), (31326,[43407,43408],1469),
        (31435,[38623],1469), (31436,[38624],1469), (32713,[44822,45187],721)]
    extra=[(plans[d][1],[tags[plans[d][2]],*prior],y) for d,prior,y in readings]
    direct=trial(program,exam,extra)
    for (_,prior,y),(_,body,_) in zip(readings,extra):
        require(direct.status(set(prior),y)=="两可" and direct.status(set(body),y)=="必然",
                "还原时序与部位的作用")
    return direct


def witness_tests(g,full,roots,rows,detail=False):
    p=g["program"]
    plans=index_plans(p,roots,rows)
    print("时间审查",len(rows),"来源律",len({r[0] for r in rows}),"对应",len({r[1] for r in rows}),
          "接收律",len(plans),"接收行",len({k.split('@')[0] for d in plans for k in refs(p['laws'],d)}),
          "分组",dict(Counter(plans[d][0] for _,_,d,*_ in rows)))
    narrow,broad=variation(p,full,rows)
    program,exam,tags,parsed=guarded(p,narrow,plans)
    direct=own_reading(program,exam,tags,plans)
    simultaneous=trial(dict(program,laws=direct.laws),direct,EXTRA)
    counts=Counter()
    extended=[]
    interim=[]
    def locate(i):
        ans=[]
        for k in refs(p["laws"],i):
            key,num=k.split("@")
            r=roots[key]
            item=r["items"][int(num)-1]
            cite=g["citations"][k]
            f=g["parameters"].get(k,{}).get("selected",g["formulae"][cite["formula"]])
            ans.append([r["book"],r["chapter"],r["clause"],r["line"],k,item["quote"],
                        f["strength"],f["time"],f["when"]])
        return ans
    for j,(a,b,d,k,q) in enumerate(rows):
        kind,anchor,order,explain=plans[d]
        scheme=parse(order)
        days=timing(scheme,a)
        y=p["laws"][b][1]
        require((days is None)==(kind=="异时"),("日窗改变",d,days))
        base=k
        moments=[]
        if days:
            moments=events(scheme,days,k,(j,1,1))
            src=moments[next(i for i,s in enumerate(scheme) if s.at_source)]
            require(sequenced(scheme,moments,src),("不能按序",d,days))
            require(y in full.forced(src.known,None),("所交一候不是来自此诊",a,b,d))
            # 时间修复只作用于原分组中能逐条给出试验读法的部分。
            if kind in APPLY:
                require(narrow.status(src.known,y)=="必然",("预断越界",d))
                if len(moments)>1:
                    counts["多时"]+=1
                    # 与完整时序同样的无序输入，反排不得保留同一时序见证。
                    backwards=[replace(v,time=len(moments)-v.time) for v in moments]
                    require(not sequenced(scheme,backwards,backwards[src.time]),("倒序",d))
                for i,v in enumerate(moments):
                    require(not sequenced(scheme,moments[:i]+moments[i+1:],src),("删时点",d,i))
                    displaced=moments[:i]+[replace(v,episode=(j,1,2))]+moments[i+1:]
                    require(not sequenced(scheme,displaced,src),("跨发作",d,i))
                    for tag in v.events:
                        if tag.startswith("+"):
                            drop=moments[:i]+[replace(v,events=v.events-{tag})]+moments[i+1:]
                            require(not sequenced(scheme,drop,drop[src.time]),("额补事件不必要",d,tag))
                            counts["补事逐撤"]+=1
                    counts["逐时点"]+=1
                    interim.append(v.known)
                if d in (25572,25573,25574):
                    prior=moments[0].known|moments[1].known
                    require(full.status(prior,36448)=="必然" and full.status(prior,36450)=="两可",
                            "第93条的冒和冒家仍需区别")
                active={tags[w] for w,steps in parsed.items() if sequenced(steps,moments,src)}
                signal=tags[order]
                require(signal in active and exam.status(k,q)=="两可" and
                        exam.status(k|active,q)=="必然" and exam.status(k|(active-{signal}),q)=="两可",
                        ("接收律开关",a,b,d))
                for law in (a,b,d):
                    require(exam.status(k|active,q,law)=="两可",("删律",a,b,d,law))
                for val in k:
                    require(exam.status((k-{val})|active,q)=="两可",("删原给证",a,b,d,val))
                counts["逐旧给证"]+=len(k)
                base=k|active
                if kind=="另据":
                    # 限其他给证本身证成这一候的读法。只取接收所需的给证。
                    right=k&set(p["laws"][d][0])
                    require(exam.status(right|active,q)=="两可" and
                            exam.status(right|active|{y},q,b)=="必然",("独立另给",a,b,d))
                    require(direct.status(right|active,q,b)=="必然" and
                            direct.status(right|active,y,b)=="必然" and
                            direct.status(right|active,q,d)=="两可",("原给证已有局部支持",d))
                else:
                    require(direct.status(k|active,q,b)=="两可",("额外传递",d))
                require(simultaneous.status(base,q)=="必然" and
                        simultaneous.status(base,q,b)==("必然" if kind=="另据" else "两可"),
                        ("十四项同开路径改变",a,b,d))
        state=exam.status(base,q)
        require(state==("两可" if kind=="预断" else "必然"),("共同试验",a,b,d,state))
        extended.append(base)
        if detail:
            atoms={v:p["atoms"][abs(v)] for i in (a,b,d) for v in p["laws"][i][0]+[p["laws"][i][1]]}
            print(json.dumps(dict(路径=[a,b,d],来源=locate(a),接收=locate(d),有号原子=atoms,
                原给证=sorted(k),所交=y,所问=q,来源时点=SOURCES[b][-1],接收短引=anchor,
                次序=order,接收限制=explain,分组=kind,日期见证=days,原表结论="必然",
                逐诊给证=[sorted(v.known) for v in moments],试验改律=kind in APPLY,
                试验表形式结果=state),ensure_ascii=False,separators=(",",":")))
    print("证书",len(tags),"变动接收律",sum(1 for v in plans.values() if v[0] in APPLY),
          "逐时点",dict(counts))
    together(g,full,narrow,broad,dict(program,laws=direct.laws),direct,extended,interim,detail)
    return plans


def together(g,full,narrow,broad,program,exam,extended,interim,detail=False):
    """旧列分两步。先保留完整赋值，再从原输入重推，不能以见证中选定为必然。"""
    from global_clinical import _eligible
    from global_closure import consequences
    cols,sel,run=expand(g,"joint")
    require(len(cols)==10134, "规定列改变")
    p=g["program"]
    variants=[("身重留条内",dict(p,laws=narrow.laws),narrow),
              ("四候留条内",dict(p,laws=broad.laws),broad),
              ("身重留条内且限定时序",program,exam)]
    fixed=full.fixed
    for _,table,ex in variants:
        _audit(table,ex.active,dict(run,inputs=sel["inputs"]))
    # 所有原分支，同一前件兼用在人与非人分支时分两份。
    index={tuple(row):i for i,row in enumerate(p["inputs"])}
    personal,branches=_eligible(g,"joint")
    topics=set().union(*branches.values())
    seeds=[set(xs) for xs in p["inputs"]]
    mapping={col:len(seeds)+n for n,col in enumerate(personal)}
    seeds.extend(seeds[i]|{TOPIC} for i in personal)
    allinputs=[sorted(set(xs)|fixed) for xs in seeds]
    demanded={mapping.get(i,i) for i in cols}
    paths={}
    for i in full.active:
        body,head,kind,_=p["laws"][i]
        if kind in ("integrity","detail","bridge"):
            continue
        col=index[tuple(body)]
        paths[i]=(mapping[col] if i in topics else col,head)
    require(len(paths)==52456 and len(topics)==18364 and
            all(set(allinputs[mapping.get(c,c)])==fixed|set(s)
                for c,s in zip(cols,sel["inputs"])), "分支或受诊者实参改变")
    base,_,err=consequences(full.laws,full.active,allinputs)
    oldfail={i for i,(c,h) in paths.items() if c in err}
    require(len(oldfail)==3,"旧受阻支数变化")
    for name,table,ex in variants:
        forced,_,conf=consequences(table["laws"],ex.active,allinputs)
        failed={i for i,(c,h) in paths.items() if c in conf}
        lost=[i for i,(c,h) in paths.items() if c not in err and c not in conf and
               c in base[h] and c not in forced[h]]
        weakened=defaultdict(list)
        for h,ids in base.items():
            for c in (ids-forced[h]) & demanded:
                weakened[c].append(h)
        require(failed==oldfail and not demanded & set(conf) and
                all(not ((ids-base[h])&demanded) for h,ids in forced.items()),
                "相容性或强制方向改变")
        require(not weakened and (len(lost)==132 if ex is exam else not lost), "失据数变化")
        result=_solve(table,ex.active,allinputs)
        _audit(table,ex.active,dict(result,inputs=allinputs))
        require(all(not m or {x for x in m if abs(x) in full.shared}==fixed for m in result["model"]),
                "共享量改变")
        print(name,"生效",len(ex.active),"原规定列保留",len(cols),
              "规定列正向结果减少",len(weakened),"受阻",sorted(failed),
              "原分支缺时据或后件失据",len(lost))
        if detail:
            print("分支失据律号",lost,"规定列变动",dict(weakened))
    # 只有真正逐节点核过顺序的试验进入新增时序部分。
    valid=[xs for xs in extended if any(v>=len(p["atoms"]) for v in xs)]
    require(len(valid)==248 and len(interim)==573,"时序试验计数改变")
    live=[exam.forced(k,None) for k in valid]
    require(all(any(set(exam.laws[j][0])<=m for m in live) for j in lost),
            "补时后仍有旧受用分支缺见证")
    new=[sorted(set(k)|fixed|{TOPIC}) for k in valid+interim]
    prog=run["model"]+new
    checked=_solve(program,exam.active,prog)
    _audit(program,exam.active,dict(checked,inputs=prog))
    require(not checked["bad"] and
            all({x for x in m if abs(x) in full.shared}==fixed for m in checked["model"]),
            "新增见证或共用量失败")
    print("联合回代",len(cols),"规定列，另有",len(valid),"时序摘要和",len(interim),"事件列")


def rebuild(g, full, ex, broad):
    """仅改变第208条的读法。这里不让任何时间证书进入旧外给域。"""
    import global_solver_labels as proof
    from global_conflicts import relevant
    p=g["program"]
    laws=list(ex.laws)
    for j in set(full.active)-set(ex.active):
        body,head,kind,src=laws[j]
        laws[j]=[body,head,kind,{s:m & ~4 for s,m in src.items()}]
    table=dict(p,laws=laws)
    config=dict(program=table,profiles={"joint":dict(g["profiles"]["joint"],active=ex.active)},
                instantiation=g["instantiation"])
    require(relevant(full.laws,full.active)[0]==relevant(laws,ex.active)[0] and
            list(accepted(laws,"joint"))==ex.active, "旧外给域或活动配置变化")
    rec=proof._profile(config,table,"joint")
    summary=proof._verify_profile(config,table,"joint",rec)
    old=g["label_boundaries"]["profiles"]["joint"]
    require(rec["fixed"]==old["fixed"] and summary["external"]==20456,"重算改变原共享量或输入域")
    print("四候" if broad else "身重","仅留条内，极小冲突与逐撤",summary,flush=True)
    for patient in (False,True):
        def family(record):
            ids=set(record["patient"])
            for n,(xs,path,_) in enumerate(proof.rows(record)):
                if not patient or n in ids:
                    yield n,tuple(x for x in xs if not patient or x!=TOPIC),path
        rest={k:i for i,k,_ in family(rec)}
        retained=lost=0
        vanished=set()
        for i,k,_ in family(old):
            if rest.pop(k,None) is None:
                lost+=1
                if not broad:
                    vanished.add(k)
            else:
                retained+=1
        counts=(retained,lost,len(rest))
        expected=(((202502,6481,64),(62752,4930,25)),
                  ((32530,176453,0),(12336,55346,0)))
        require(counts==expected[broad][patient], ("极小输入改动",broad,patient,counts))
        print("固定受诊者" if patient else "原域","同组、退出、新极小",counts)
        if not broad:
            for k,j in rest.items():
                npath=proof.rows(rec)[j][1]
                require(33721 in k and tuple(x for x in k if x!=33721) in vanished and
                        26979 in npath and 53698 in npath,
                        ("非补身重的其他新障碍",j,k,npath))
            if not patient:
                x=proof.rows(old)[4821][0]
                require(rest[tuple(sorted([*x,33721],key=abs))]==5181 and
                        ex.model(set(x)) is not None and ex.model(set(x)|{33721}) is None and
                        full.model(set(x)) is None and
                        all(ex.model((set(x)|{33721})-{t}) is not None for t in [*x,33721]),
                        "白虎汤第4821组与新极小组不合")


def supplied(p,source):
    return set(p["laws"][source][0]) if source else set()


def ordered_dose(p,full):
    """第38条前件与方后用同一个方本、同一服药事件。前后两次独立取样。"""
    pre={7549,34208,35750}
    post={35754,35154}
    heads=(35749,35751,35752)
    stop=35788
    require(all(set(p["laws"][i][0])==pre|{TOPIC,721} and p["laws"][i][1]==q
                for i,q in zip(range(24991,24994),heads)) and
            p["laws"][25026][:2]==[[721,35154,35754],stop] and
            p["atoms"][35754]==["formulation",20] and p["atoms"][35750]==["observed","已服大青龙汤"],
            "第38条或方本改变")
    sources=(0,3652,3679,3789,4527)
    wet=set(sources[2:])
    effect=Counter()
    for a,b in product(sources,repeat=2):
        before,after=supplied(p,a),supplied(p,b)
        u,v=pre|before,post|after
        yes,no="必然","两可"
        prior,late=(yes if a in wet else no),(yes if b in wet else no)
        require(all(full.status(u,q)==prior for q in heads) and full.status(v,stop)==late and
                all(full.status(v,q)==no for q in heads) and full.status(u,stop)==no,
                ("服前后",a,b))
        merged=u|v
        state="矛盾" if 3652 in (a,b) and wet.intersection((a,b)) else (
            yes if wet.intersection((a,b)) else no)
        require(all(full.status(merged,q)==state for q in (*heads,stop)), ("合诊",a,b))
        effect[state]+=1
        if state==yes and prior==no:
            effect["多推服前支"]+=1
        if state==yes and late==no:
            effect["多推停服"]+=1
    require(effect=={"矛盾":6,"必然":15,"两可":4,"多推服前支":3,"多推停服":3},effect)
    print("大青龙汤同次给药两侧",25,"合并",dict(effect))


def eye_trial(p,full):
    """第3.13条。三四日与七八日按同一病程计日，分别给出产生式和同窗记载。
    当窗重读必须显式启用。禁止拿单次给证充作两次。
    """
    from global_conflicts import legal
    both=trial(p,full,EXTRA)
    signs={-27664,31898,36365,41494}
    sweat=(3679,3789,4527)
    require(not legal(p["atoms"],{41500,41502}) and
            p["laws"][53433][:2]==[[41503],41507] and
            p["laws"][29716][0]==[721,2503,5839,-27664,31898,36365,41494,41504,41505],
            "目候或时窗改变")
    early={i:signs|{41500}|supplied(p,i) for i in sweat}
    late={i:signs|{41502,5839}|supplied(p,i) for i in sweat}
    for i in sweat:
        require(both.status(early[i],41499)=="必然" and both.status(early[i],41504)=="两可" and
                both.status(early[i],41501)=="两可", ("初期",i))
        require(full.status(late[i],41501)=="必然" and full.status(late[i],41505)=="两可" and
                full.status(late[i],41499)=="两可",("后期",i))
    counts=Counter()
    # 各时间窗中，原律推得的表现是否向病史回填？另有实录时就不依赖这项回填。
    for i,j in product(sweat,repeat=2):
        x,y=early[i],late[j]
        if j==3789:
            require(both.model(y) is None and both.model(y-{5839}) is not None and
                    both.model(y,len(p["laws"])+5) is not None,
                    "肾风气至所见与能食的冲突位置变动")
            counts["末诊能食与第6项相反"]+=1
            continue
        require(both.status(y,41501)=="必然" and both.model(x) and both.model(y),
                "日期分列不相容")
        if i==3789:
            # 这正是不能把前诊的不能食强加到后诊的两组。
            require(both.model((x-{41500})|y) is None, "分时对照失效")
            counts["合并两诊另阻"]+=1
        counts["分别有证"]+=1
        for red,black,noted1,noted2 in product((False,True),repeat=4):
            def receive(e,l,record1=noted1,record2=noted2):
                history=set()
                if record1 or (red and 41499 in both.forced(e,None)):
                    history.add(41504)
                if record2 or (black and 41501 in both.forced(l,None)):
                    history.add(41505)
                return l|history
            state="必然" if (red or noted1) and (black or noted2) else "两可"
            z=receive(x,y)
            require(all(both.status(z,h)==state for h in (41503,41506)), "两窗接续误判")
            counts[state]+=1
            if state=="必然":
                require(both.status(z,41506,53433)=="两可" and
                        both.status(z-{5839},41506)=="两可" and
                        both.status(receive(x,y-supplied(p,j)),41506)=="两可",
                        "后诊缺少实证")
                first_needed=both.status(receive(x-supplied(p,i),y),41506)=="两可"
                require(first_needed==(not noted1), "独立史与回填混淆")
                counts["早窗来源必要"]+=first_needed
            if red and black and not noted1 and not noted2:
                # 两路均无独立记录。完整资料中每一次给证都逐撤，保持病例与时间窗不换。
                for drop in x:
                    require(both.status(receive(x-{drop},y),41506)=="两可", ("删早窗",drop))
                for drop in y:
                    require(both.status(receive(x,y-{drop}),41506)=="两可", ("删晚窗",drop))
                counts["双窗逐撤位置"]+=len(x)+len(y)
    # 两个窗覆盖的四种确切日，不据此填补任何间日所见。
    dates=list(product((3,4),(7,8)))
    require({b-a for a,b in dates}=={3,4,5} and counts["分别有证"]==6 and
            counts["必然"]==54 and counts["两可"]==42 and counts["早窗来源必要"]==18,
            ("两诊回填分布",counts))
    print("两诊眼候",dict(counts))


def two_onsets(p,full,rows):
    """早期/继发和五日预断分别核时。不能从预测补气已至。"""
    first={5561,5645,6046,48727}
    require(all(full.status(first,q)=="必然" for q in (9923,57707,57708,57709)) and
            full.status(first,57710)=="两可", "初期另得继期所断")
    alternate=trial(p,full,[("只取本段继时的同一病机读回",[57710],57713)])
    outcome=Counter()
    # 真有三日耳聋，试排第四日仍聋。温病另给，先后带入限同一病程。
    for carry,record,read,diagnosed,dose in product((False,True),repeat=5):
        late={48727,51016}
        if carry or record:
            late.add(9923)
        if diagnosed:
            late.add(57713)
        if dose:
            late.add(57712)
        test=alternate if read else full
        fired=(carry or record) and (read or diagnosed) and dose
        state="必然" if fired else "两可"
        require(test.status(late,57710)==("必然" if carry or record else "两可")
                and all(test.status(late,h)==state for h in (57711,57714)), "两期耳聋接错")
        outcome[state]+=1
        if fired and not record:
            require(test.status(late-{9923},57711)=="两可","早窗并非必要")
            outcome["第三日来源必要"]+=1
    require(outcome=={"必然":9,"两可":23,"第三日来源必要":3},outcome)
    print("初继分时",dict(outcome))
    projected=trial(p,full,[("违针预断直接当成实至",[5911],5914)])
    n=0
    require(p["laws"][3786][:2]==[[3213,5910,5912],5911] and
            dict(p["atoms"][5911][-1])["days"]==5,"误刺后五日条件改变")
    for a,b,d,k,q in rows:
        if b!=53334:
            continue
        incoming=(k-{5914})|{3213,5912}
        require(full.status(incoming,5911)=="必然" and full.status(incoming,5914)=="两可"
                and full.status(incoming,q)=="两可" and projected.status(incoming,q)=="必然"
                and full.status(incoming|{5914},q)=="必然"
                and projected.model(incoming|{-5914}) is None, ("气至预断冒充实见",d))
        n+=1
    require(n==68,"肾风路径数改变")
    print("把气至换成虚、违禁而刺",n,"项转两可。试把预断当实见，均回必然")


def forecast_trial(p,full,rows,g):
    """第334条两个自止判断分开试验。便脓血是另一项必要判断。"""
    from unified_inference import minimal_sets
    rules=[("先厥后热之下利必自止",[39288],35692),
           ("发热无汗之利必自止",[39290],35692),
           ("不止则必便脓血",[39291],38971)]
    core,=[k for a,b,d,k,q in rows if d==27805]
    missing=core-{-35692}
    require(core=={1478,5692,5695,33836,34120,-35692,39264} and
            all(full.status(core,h)=="必然" for h in (39288,39290,39291)) and
            all(full.status(core,h)=="两可" for h in (38971,-39292)) and
            full.status(core|{38971},-39292)=="必然" and
            full.status(missing,35692)=="两可" and full.status(missing,39291)=="两可",
            "厥阴第334条变动")
    cols,_,run=expand(g,"joint")
    result=Counter()
    small=frozenset(core-{5692,5695})
    for a,b,c in product((False,True),repeat=3):
        extra=[r for r,on in zip(rules,(a,b,c)) if on]
        alt=trial(p,full,extra)
        blocked=[d for _,_,d,k,_ in rows if alt.model(k) is None]
        require(blocked==([27805] if a or b else []),("预断改读影响",a,b,c,blocked))
        require(all(not set(body)<=set(m) for _,body,_ in extra for m in run["model"]),
                "规定列已经用到预断")
        if a or b:
            bad=minimal_sets(core,lambda given: alt.model(given) is None)
            require(set(bad)=={small if a else core}, ("冲突最小截面",a,b,c,bad))
            result["冲突给证"+str(len(next(iter(bad))))]+=1
        else:
            wanted="必然" if c else "两可"
            require(alt.status(core,-39292)==wanted and alt.status(core,38971)==wanted,
                    "喉不痹的接续条件")
            result[wanted]+=1
    print("第334条三项兑现开关，规定列无触发",len(cols),"未止支喉不痹",dict(result))


def records():
    """复用既有逐诊短引。只检验无条件把本次汗象当下一次实见的假设。"""
    cases=load_cases()
    for adjacent in (True,False):
        counts=Counter()
        flips=defaultdict(list)
        uncertain=[]
        for name,(_,visits) in cases.items():
            pairs=zip(visits,visits[1:]) if adjacent else combinations(visits,2)
            for a,b in pairs:
                x,y=a.signs[1],b.signs[1]
                counts[x+y]+=1
                if x!=y and "." not in (x,y):
                    flips[name].append((a.ref,b.ref))
                    if any(s.ref in DISPUTED for s in visits[visits.index(a):visits.index(b)+1]):
                        uncertain.append((a.ref,b.ref))
        check={k:counts[k] for k in ("++","+-","-+","--")}
        require((sum(counts.values()),list(check.values()))==
                ((144,[5,0,2,3]) if adjacent else (590,[12,1,12,4])),("汗象交接改变",counts))
        print("相邻" if adjacent else "同案所有先后",sum(counts.values()),dict(counts),
              "相反所在案",dict(flips),"途经存疑诊次",uncertain)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail",action="store_true",help="逐路径给出分项、原子、时点和另外前提")
    parser.add_argument("--boundaries",action="store_true",help="从头重算第208条两种读法的全域极小输入")
    args=parser.parse_args()
    g,full,roots,rows=subtable()
    p=g["program"]
    witness_tests(g,full,roots,rows,args.detail)
    ordered_dose(p,full)
    eye_trial(p,full)
    two_onsets(p,full,rows)
    forecast_trial(p,full,rows,g)
    records()
    if args.boundaries:
        for last in (53442,53445):
            rebuild(g,full,local_reading(p,full,last),last==53445)


if __name__=="__main__":
    main()
