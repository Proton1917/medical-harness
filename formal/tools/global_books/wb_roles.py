"""《温病条辨》主体与所见。只使逐项核定的临床所见参与同次观察匹配。"""
from global_ledger import require
from global_books.wb_limits import _group

# 词组用于说明为何保留范围，不能直接产生替换。分项以本轮既有简体释义定位。
# 同一主体在两条中可有不同处理，如小便不通的一般辨因和久痢条注文。
_LIMITS={
"方药":("方剂、药味、药性或配伍。方论可以解说主治，未说病者已服或具备全部所治之症。",
    "白虎汤 白虎加人参汤 瓜蒂散 栀子豉汤 桂枝汤 大承气汤 调胃承气汤 栀子柏皮汤 茵陈蒿汤 五苓散 四逆汤 半夏泻心汤 小柴胡汤 黄连阿胶汤 抵当汤 小建中汤 小青龙汤 乌梅丸 桃花汤 白头翁汤 葛根汤 干姜 硝 微苦 滑"),
"部位":("脏腑、经脉、所主或方位。肾脉有循行义，不等于此时诊得一种脉象；同名的病类另辨。",
    "手太阳 厥阴 手少阳 少阴 足少阳 阳明 肾脉 中焦 下焦 督脉 足太阳"),
"比类":("论医理、时令、物类或文献的用语。汗为心液不同于正见汗出，血与精也不表示见血、遗精。",
    "汗 血 精 离 土 土中 春 冲风 夏伤暑 五谷 伤寒论"),
"病因":("外邪、气候、药性与病名交错。暑不总指暑病，寒不总指病者恶寒，热不总指发热。",
    "暑 温 寒 热 燥 秽浊 寒邪 风寒 风湿 湿热 外感"),
"人群":("年龄、性别、习惯或身份须先落实到受诊者。儿、母可以同句出现；酒客不能从这一次饮酒推出。",
    "老人 婴儿 男子 女子 小儿 孕妇 酒客"),
"病程":("阶段、干预史或已解、将发之变。下后先有下，误汗先辨所施是否为误，不能据有汗推出误汗。",
    "误汗 误下 误治 温病误汗 温病误表 暑邪误治 不下 再下 下后 应下失下 下后汗出 发汗 恶寒已解 温病愈后 温病解后 欲作滞下 产后 产难 每三月殒胎 饮食不节 亡血"),
"病名":("此处以病名或分类为讨论对象。只有已具相应归类依据才可用，不能把一般同名所见当作已经辨明该病。",
    "病温 病 暑病 中热 伏暑 阴阳交 霍乱 疸病 温痘 杨梅疮 痘证 斑疹 厥 痉 卒得痉病 刚痉 柔痉 风温致痉 客忤痉 下焦温病 少阴温病 伤寒发热 温病耳聋 妇女温病 热入血室 燥证"),
"分型":("病种下的部位、时日、兼证及损伤分型。须分别辨因和定阶段，同有下利或发疟不能推出全部分型。",
    "疟母 疟伤胃阳 疟伤胃阴 太阴脾疟 中焦疟 少阳疟 劳疟 太阴三疟 少阴三疟 厥阴三疟 滞下 噤口痢 湿温下利 久痢 久痢伤肾 久痢伤阴 气虚下陷 内虚下陷 湿温久羁 湿久不治 湿久 湿久伤阳 小肠寒湿 支饮 饮家阴吹 悬饮 寒疝"),
"传变":("病势、邪所及与传变论断，不能直接认作同名症状。未从热化与已从热化尤须核同一次转化。",
    "病浅 未从热化 已从热化 内陷 邪久羁 邪入心包 燥气延入下焦 燥伤胃阴 三焦均受 热邪深入 热邪久羁 暑邪入厥阴 暑邪久热 热自阴来"),
"辨机":("机理或证候判断。由某组症状作判断须依据该条，不因解释中有同词就倒推机理或外候。",
    "阳盛 阴盛 热争 气逆 髓热 内热外寒 气血两燔 心液伤 湿重 气化 伤脾阳 寒胜 上盛 里虚 胃液干燥 瘀血 蓄血 中寒饮聚 胃和 肺实 通 湿凝气阻 血虚 液短 虚者 血足 土虚"),
"比拟":("形似、如某证及举例没有把所比病名或任一例示变为病例。清窍不利所举诸例不能全部反推。",
    "形似伤寒 如伤寒太阳证 清窍不利"),
"明否":("有明否、程度或转折。反不渴含出乎常例之意，不能作渴；不浮还要核脉位，不食须别不能食与不欲食。",
    "反不渴 不浮 不食 不寐 不得卧 不可俯仰 身不甚热 身热不恶寒 舌白不渴"),
"脉诊":("先核尺肤与脉、部位、程度及同诊次。浮洪不自动等于但浮，尚躁盛承前一处置后仍见。",
    "尺肤热甚 脉盛躁 呼吸各三动 尺部肌肉热 脉躁 两寸独大 尺肤热 脉浮洪 弱 紧 脉弦 脉浮 脉迟 寒甚脉紧 脉缓身痛 脉尚躁盛 脉细 自汗脉数 脉紧"),
"时相":("当日时段、持续或间歇、先后尚须一致。时有与时时在吴注中有明辨；愈后不能直接移作病中。",
    "午后热甚 久咳 夜寐不安 时有谵语 时时谵语 目常开不闭 暮微寒热 纳谷运迟"),
"所指":("单字另有字义、对象或辨证分歧。黄、黑须知所察何物；嗌寒与嗌塞、哕与俗称、滞与利均待逐处定指。",
    "黄 色黑 嗌塞 滞 利 哕 烦 头痛 气逆欲呕 心痛 寒热 痛 泄"),
"合证":("若干表现合言。同一病者须逐一核全，且在原条病种与阶段内。不能由其中一项独立推出其余项或原条处方。",
    "痰涎壅盛 神昏谵语 头痛恶寒 胸闷不饥 咳嗽稀痰 泄泻腹满 声重浊 呼吸俱粗 口燥渴 苔老黄 饮不解渴 虚烦不眠 痞结胸满 吐利 寒战热炽 舌白脘闷 口燥咽干 神昏欲眠 痉厥神昏 形寒嗜卧 食滑便溏 厌食欲呕 肛坠尻酸 积少痛缓"),
"诊次":("症状本身可以观察，但此条在特定本证中解释病机、加减、后果或部位。直接取消该病种或阶段会把本证判断泛化。",
    "溲血 喘 耳聋 目不明 腹满 呕 下血 舌本烂 手足躁 面赤 烦心 腰痛 恶风寒 舌黄 咳 汗出 恶寒 足下热 渴 微渴 渴甚 大汗 恶热 血从上溢 发斑 咽痛 喉阻 鼻塞 胸痛 腹痛 胁痛 转筋入腹 小便涩 但恶热 汗多 谵语 发黄 小便不通 大便窒塞 发热 四肢拘急 手足厥冷 转筋 腹绞痛 语乱 便溏 身痛 自利 劳倦 寒起四末 小便短 心烦 肌肤甲错 大便闭 完谷不化 胁下偏痛 下痢无度 肠腻滑下 肛坠 舌白 紫闷"),
}

# 这些分项已有独立的诊察判断或完整限定；直接接合的是左侧所见，不是其后件。
DIRECT=_group("""
00C.25@1 呼吸各三动 释一呼与一吸的脉动数，限同一次计数。保留六七至原说，不自行作精确等式。
00C.25@6 尺部肌肉热 明指尺部肌肉非尺脉，另须呼吸俱三动而躁，不以热一字断病温。
02A.4@6 呼吸俱粗 吴注即以鼻息来去俱粗解释，并要求粗的程度相等。不含单向粗。
02A.4@29 脉浮 按字面取本次明给的脉浮。另试限首条证齐且浮洪躁甚邪近表，不得由任何含浮的合名或单一浮特征代填。
02B.20@4 脉浮 下后里通欲汗未能，明言以脉浮验之。只接本次未分部的脉浮。
02B.20@9 脉浮洪 此次下后无汗且脉浮而且洪。两种脉质同诊，不把此前脉象移来。
02D.2@1 小便不通 大凡所领的一般辨因；所列可能有别，不由本项独断其一。
02F.32@9 痛 吴注明说凡痛及后仿此。限其邪正相争之说，不把下个交代读法的分项一并转作病例。
02H.52@1,2 脉缓身痛 本次脉缓兼身痛，另核不浮、舌滑不渴饮。相似判断本身不是已患中风。
02K.48@1 自利 自利不渴者属太阴，正面只接自利，不渴须明确。原分项已经同列两条件。
02K.48@6 自利 甚则哕、冲气逆，附子粳米汤支已有自利不渴与另二证，仍保留整组。
03B.32@1 痉厥神昏 统言厥阴的前件明列痉厥神昏、舌蹇烦躁，不能单凭痉字取证。
03C.26@2,3,4 完谷不化 完谷辨因须核脉之虚实和兼证。此项仅要求辨察，未推定脾阳下陷或必有邪热。
03H.26@3,4 纳谷运迟 第六十九条正文纳谷运迟与注中纳运谷迟相承，仍在久痢之后，不移到平素。
""")
BIND={k:s.split()[0] for k,s in DIRECT.items()}

# 两处旧主体已在正文、注文对读时移入观察条件，不重接两次。
EXPLICIT={"WB01D.42@10":"舌白滑","WB01D.42@13":"舌白滑","WB02B.20@10":"脉浮洪"}
CAUTION=_group("""
00B.17@4 底本尺膚熱脈有异读，不能径作此时尺部肌肉热甚。
00C.25@7 尺不热脉兼滑之外，上文还有一呼一吸各三动而躁。单以脉躁不能替代频次条件。
01B.49@1 渴乃温之本病用于引出今反不渴，不能作为该患者本次渴的观察。
01B.10@1 此处太阴温病浮洪的解释不能直接套到下后无汗。两支另有不同方证。
01D.42@3 时有与下条时时有别，需手厥阴暑温诊断中的发作频度。
01D.47@2 注文明说不比上条时有谵语。
01I.8@11 注用嗌寒，症状名作嗌塞，需先决定异文。
02A.19@3 结粪致谵语者与不因燥屎者异。前者仍承阳明温病汗多证。
02A.21@4 不因燥屎须明证，且承本条无汗小便不利。不能由谵语一项先投牛黄。
02I.17@19,20 汗多加黄耆、炙甘草是本方加味，不由他证汗多直接推出。
02K.48@2,4,5 甚承自利不渴，不能据自利与程度而省不渴。
03A.16@4 正文神倦欲眠、注文神昏欲眠有别，不能只按欲眠对齐。
03C.22@4,5 完谷不化在本条另具脾阳下陷的背景；后注指出邪热亦可见此证。
03C.4@8 血色黑与便色黑所指不同。
03F.27@8 自汗脉数在饮邪上冲肺气之数的解释中，不泛作脉数非火。
05B.2@43,44 产后腹痛且拒按，另按轻重分方。原分项只写腹痛，脱离本段会丢失产后。
06C.6@12 亡血禁汗。待核亡血的时间与所指病类，不从伤亡、便血、下血之一直接推出。
""")


def _pulse_trials(read):
    from global_books.wb_limits import _case_valid,_refuted
    broad,local=read("WB02A.4@29"),read("WB02A.3@4")
    full=local["when"][1:]
    excluded=local["unless"][1:]
    require(full[-1]=="脉浮洪躁甚" and excluded==["暑温","湿温","温疟"],"中焦首条分支")
    rows=[]
    # 明给脉浮与浮洪躁甚；不由脉名的字面相似生成脉候间蕴含。
    for yes,no in ((["脉浮"],[]),(["脉浮",*full],excluded[:-1]),
                   (["脉浮",*full],excluded),(["脉浮",*full[:-1]],excluded)):
        plain=broad["subject"][1] in yes and _case_valid(broad["when"],yes,no)
        within=plain and _case_valid(local["when"],yes,no) and _refuted(local["unless"],yes,no)
        rows.append(dict(present=yes,absent=no,literal=plain,local=within))
    return rows


def generate(research,read,overrides):
    terms={}
    for group,(_,words) in _LIMITS.items():
        for s in words.split():
            require(s not in terms,s)
            terms[s]=group
    terms["舌白滑"]="已在前件"
    groups={k:reason for k,(reason,_) in _LIMITS.items()}
    groups["已在前件"]="已按所在条的病类作主体，所见在观察条件内，不能再作为独立主体。"
    # 同词的方文、例证、诊断前件等也留地址供比对，但从不按词自动生成绑定。
    addresses={s:[] for s in terms}
    details={}
    for v in research["locations"]:
        if v["book"]!="温病条辨":continue
        for x in v["items"]:
            k=x["id"]
            f=read(k)
            s=EXPLICIT.get(k,f["subject"][1])
            if s not in terms:continue
            addresses[s].append(k)
            if k not in DIRECT and k not in CAUTION and k not in EXPLICIT:continue
            require(x["quote"] and x["quote"] in v["text"],k)
            if k in DIRECT:
                require(f["subject"][1]==s==BIND[k],k)
                how="直接观察"
                reason=DIRECT[k].split(maxsplit=1)[1]
            elif k in EXPLICIT:
                require(s in f["when"][1:] and s!=f["subject"][1],k)
                how="已在前件"
                reason=groups[how]
            else:
                how="另核限定"
                reason=CAUTION[k]
            details[k]=dict(subject=f["subject"],observation=s,decision=how,reason=reason,
                when=f["when"],unless=f["unless"],time=f["time"],time_role=f["time_role"],
                chapter=v["chapter"],clause=v["clause"],line=v["line"],layer=x["layer"],quote=x["quote"])
    return dict(bindings=dict(BIND),details=details,groups=groups,terms=terms,addresses=addresses,
        pulse=dict(item="WB02A.4@29",scope="卷二第一条注",branch="WB02A.3@4",tests=_pulse_trials(read),
                   literal="凡脉浮者禁下。只取脉浮的明证，不能由未见脉沉推出。",
                   local="前文浮洪躁甚而取白虎，注以其邪近表说明。另需首条共同证、例外已排及相应脉支。",
                   witness="仅给同次脉浮，未给首条其余证。字面读有禁令，限首条读证据不足。这里并未证明可下。"))


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"温病条辨主体复核读回")
    require(len(data["terms"])==318 and all(data["addresses"].values()),"温病条辨同词范围")
    require(set(data["details"])==DIRECT.keys()|CAUTION.keys()|EXPLICIT.keys(),"分项依据缺失")
    require(len(BIND)==18 and not BIND.keys()&(CAUTION.keys()|EXPLICIT.keys()),"观察绑定范围")
    for k,s in data["bindings"].items():
        require(s==read(k)["subject"][1] and k in data["addresses"][s],k)
        for alt in overrides.get(k,{}).values():
            require(alt["subject"][1]==s,k)
    for k,tests in {
        "WB00C.25@6":["呼吸俱三动而躁"],"WB02A.4@6":["鼻息来去同粗"],
        "WB02B.20@4":["里通欲汗未能"],"WB02B.20@9":["下后","无汗"],
        "WB02H.52@2":["不浮","舌滑不渴饮"],"WB02K.48@1":["自利","不渴"],
        "WB02K.48@6":["自利不渴","哕","冲气逆"],"WB03B.32@1":["痉厥神昏","舌蹇烦躁"],
    }.items():
        require(read(k)["when"]==["and",*tests],k)
    for k,event in (("WB02B.20@4","下"),("WB02B.20@9","下"),("WB03H.26@3","久痢"),("WB03H.26@4","久痢")):
        require(read(k)["time"]==dict(op="after",event=event,scope="course"),k)
    require(read("WB02B.20@10")["subject"][1]=="温病" and
            read("WB02B.20@10")["when"]==read("WB02B.19@2")["when"]==["and","下后","无汗","脉浮洪"],
            "正文和注共用脉浮洪")
    require(read("WB01D.42@13")["subject"][1]=="手厥阴暑温" and
            read("WB01D.42@13")["when"]==["and","舌白滑"],"暑温注中舌白滑")
    require(read("WB02A.4@29")["mode"]=="禁" and BIND["WB02A.4@29"]=="脉浮" and
            read("WB02A.4@29")["when"]==["and"] and "WB01B.49@1" not in BIND and
            "WB02F.32@10" not in BIND,"保留禁下直读，不擅自扩充渴和痛")
    require([(x["literal"],x["local"]) for x in data["pulse"]["tests"]]==
            [(True,False),(True,False),(True,True),(True,False)],"脉浮禁下两读与例外")
