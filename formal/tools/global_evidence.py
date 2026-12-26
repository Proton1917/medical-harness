"""与新增对应直接相关的原文、传本和注释。书页只从项目已有存档回查。"""
from outline import FORMAL
from global_ledger import require
from witnesses import normalize,index
from global_fragments import entries as fragment_entries
from global_history import entries as count_entries, check_sections
from global_books import sw_pulse,sw_scope,sw_limits,sw_classes,sw_causes,sw_episodes,jg_focus
from global_books import sw_patient,jg_patient,wb_patient
from global_books import sw_senses,jg_senses

EXCERPTS = [
    ("guadi","本草崇原","瓜蒂","苦能上湧，又主下泄，故食諸果病在胸腹中者，皆可吐下之也。",
     "末句近承食诸果病在胸腹中者。保留底本另有的不消。"),
    ("guadi","本草乘雅半偈","瓜蒂","故主大水在胸腹中，外溢而為身面四肢浮腫，或蠱毒，或咳逆上氣，或食諸果病在胸腹中者，皆可湧而吐之，泄而下之。湧者近中以上，泄者近中以下，謂其從樞，故湧泄咸宜。",
     "注家连读前列诸项，并按上下区别语义。两种指称域分别试算。"),
    ("stop","金匱要略心典","呕吐哕下利病脉证治第十七","日三夜一。嘔止。停後服。",
     "生姜半夏汤的先行条件为呕止。"),
    ("stop","金匱要略心典","呕吐哕下利病脉证治第十七","若一服汗出病瘥。停後服。",
     "桂枝汤承一服汗出病瘥。"),
    ("stop","金匱玉函要略輯義","呕吐哕下利病","不可令如水淋漓。若一服汗出病瘥。停後服。",
     "同一句另有见证，不把两处相同后件互换。"),
    ("damp","金匱玉函經","湿病","濕家身煩疼，可與麻黃湯加朮四兩，發其汗為宜，慎不可以火攻之。",
     "平行文本保留宜与慎禁火攻，药量限此本。"),
    ("damp","金匱要略心典","痉湿暍病","身煩疼者。濕兼寒而在表也。",
     "把本条身烦疼解释为兼寒。"),
    ("damp","金匱玉函要略述義","痉湿暍病","又黎居士簡易方。以此證為寒濕。恐不然。",
     "不同意寒湿说。因此不把身烦疼必兼寒写成共有前件。"),
    ("damp","金匱要略廣註","痉湿暍病","所謂微微似欲汗出者，風濕俱去之意也",
     "另查发汗的程度，微汗不自动与一切禁汗同指。"),
    ("damp","溫病條辨_1","卷六六气当汗不当汗论","濕門亦有汗之條，兼寒者也",
     "只作兼寒的限定，不从兼寒直接推许可。"),
    ("pulse","古本康平傷寒論","辨太阳病脉证并治中","脈浮者。病在表。可發汗。宜麻黃湯。",
     "第51条可汗的异本对应。"),
    ("pulse","古本康平傷寒論","辨太阳病脉证并治中","假令尺中遲者。不可發汗。",
     "第50条保留尺中迟。"),
    ("pulse","古本康平傷寒論","辨太阳病脉证并治中","咽喉乾燥者。不可發汗。",
     "第83条仍为禁止。"),
    ("pulse","註解傷寒論","辨太阳病脉证并治法第六","然以津液不足，則不可發汗，須裡氣實、津液足，便自汗出而愈。",
     "第49条下后津液与自行汗出的时序分开。"),
    ("pulse","註解傷寒論","辨太阳病脉证并治法第六","尺脈遲者，為榮血不足，故不可發汗。",
     "第50条另有荣血不足之释。"),
    ("pulse","醫宗金鑑·訂正仲景全書傷寒論註","辨太阳病脉证并治中","而皆曰可發汗，則有商量斟酌之意焉。",
     "第51、52条可另按一般指征读，不能把可当作已经发汗。"),
    ("pulse","醫宗金鑑·訂正仲景全書傷寒論註","辨太阳病脉证并治中","人雖有可汗之證，亦不可發汗也。",
     "第83条注明一般指征与最终禁令可分层，未改动正文直读试验。"),
    ("wind","溫病條辨_1","卷一","傷寒非汗不解，最喜發汗，傷風亦非汗不解，最忌發汗",
     "伤寒、伤风分述。"),
    ("wind","溫病條辨_1","卷四汗论","此傷寒所以不可不發汗，溫熱病斷不可發汗之大數也。",
     "承前论大略，不能自行用以取消兼风自汗分支。"),
    ("wind","溫病條辨_1","卷六六气当汗不当汗论","傷寒門中，兼風而自汗者，即禁汗",
     "依 WBBEnd.displaced 确定句界。"),
    ("case","金匱要略心典","百合狐惑阴阳毒病","病者脈數無熱。微煩。默默但欲臥。汗出。初得之三四日。目赤如鳩眼。七八日。目四眥黑。",
     "第3.13条一例先后，不通用于所有病者。"),
    ("taste","黃帝內經太素","调食","五走：酸走筋，辛走氣，苦走血，咸走骨，甘走肉",
     "与九针论同，另见 LSC.2848.3 的注文和论文摘要。"),
]
# 只保存可核对的书目信息与实际限度。摘要没有回答的文字问题不得据此裁定。
LITERATURE = [
    dict(scope="pulse", year=2009, doi="10.3736/jcim20090215", identifier="19216863",
         url="https://europepmc.org/article/MED/19216863",
         title="Syndrome differentiation and treatment of Taiyang disease in Shanghan Lun",
         quote="hierarchical clustering analysis", evidence="摘要",
         limit="研究症候和方药频率，未把浮脉作为压倒全部禁例的充分条件。"),
    dict(scope="damp",year=2018,doi="10.19540/j.cnki.cjcmm.2018.0074",identifier="29950055",
         url="https://europepmc.org/article/MED/29950055",
         title="Chinese classical formulas Ephedra associated prescriptions for treatment of skin diseases",
         quote="Mahuang Jiazhu decoction", evidence="摘要",
         limit="列及此方，不能裁定湿家在两处的外延或古文必有兼寒。"),
]


def sources():
    names={"本草崇原":"本草崇原","本草乘雅半偈":"本草乘雅半偈",
           "金匱要略心典":"金匮要略心典","金匱玉函要略輯義":"金匮玉函要略辑义","金匱玉函經":"金匮玉函经",
           "金匱玉函要略述義":"金匮玉函要略述义","金匱要略廣註":"金匮要略广注","溫病條辨_1":"温病条辨（CM069）",
           "古本康平傷寒論":"古本康平伤寒论","註解傷寒論":"注解伤寒论",
           "醫宗金鑑·訂正仲景全書傷寒論註":"医宗金鉴·订正仲景全书伤寒论注","黃帝內經太素":"黄帝内经太素"}
    return [dict(scope=code,archive=book,title=names[book],section=part,quote=q,
                 url="https://jicheng.tw/tcm/book/"+book.replace("·","/")+"/index.html",
                 reading=why) for code,book,part,q,why in EXCERPTS] + list(fragment_entries()) + list(count_entries()) + [
                     e for module in (sw_pulse,sw_scope,sw_limits,sw_classes,sw_causes,sw_episodes,jg_focus,
                                      sw_patient,jg_patient,wb_patient,sw_senses,jg_senses)
                     for e in module.entries()]


def verify_sources(rows):
    base=FORMAL/".lake"/"tmp"/"library"
    cache={}
    urls=index(base.parent)
    check_sections(base.parent)
    require(rows==sources(),"新增文献目录")
    for row in rows:
        name=row["archive"]
        require(row["url"] in urls,name)
        if name not in cache:
            cache[name]=normalize(urls[row["url"]].read_text(encoding="utf-8"))
        require(normalize(row["quote"]) in cache[name],row["quote"])
    return len(rows)
