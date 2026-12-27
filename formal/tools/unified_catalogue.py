"""按原题、学说问题、书证和分项回查统一研究的材料总目。默认核对，不写入。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
from itertools import combinations, product
import json
import re

from lookup import read_document
from outline import BOOKS, FORMAL, ROOT, TITLES

HERE = ROOT / "docs" / "统一理论"
TABLE = HERE / "学说与文献.tsv"
AREAS = {
    "1": "人体、生理与整体关系",
    "2": "阴阳、五行、气化与时令",
    "3": "四诊与辨证",
    "4": "病因、病机与分类",
    "5": "发病、传变与预后",
    "6": "治未病、治则与治法",
    "7": "方剂、本草与配伍",
    "8": "专科、体质与人群差异",
    "0": "文献与方法",
}

# 依原题标记研究问题。相邻条文和同一分书不继承本题结论。没有标号的后缀沿用上一组。
# 格式是批号、问题简名、题域编号及对应题号后缀。分组只供导航，不进入任何医学谓词。
STUDIES = """
SW00 序文与校订 0 layers volumes editing preface
SW01 天癸与寿夭 18 person intervals longevity
SW02 四时调神与治未病 25 cycle 6 scope 26 routines
SW03 生气通天与冬伤 2 positions 25 winter quarters 24 yinYang
SW05 阴阳应象、离合与脉 23 axes roots 25 course 27 substances 24 climate
SW08 官职、藏象与色候 1 official 12 counts 23 cycles 3 colours 16 application
SW12 异法方宜与刺候 68 region 16 subjects 567 eras 26 seasons
SW17 平旦诊法与脉色 3 time breath movement combination
SW19 三部九候与脏脉 13 positions 35 pulse response 23 pulses 5 prognosis
SW21 藏气法时与五味 25 hours 16 roles columns 13 routes 126 taste
SW25 虚实与针时 34 state 23 where 26 sequence 3 paired analogy
SW29 太阴阳明的病位与病名 14 pulse movement 4 name
SW31 热病、两感与遗复 5 course remainder 35 conditions fever 05 later
SW35 疟发与病邪相移 45 order recurrence passage 5 gap
SW39 举痛、按压与九气 3 press variants cases 14 responses
SW42 风痹痿厥与分型 4 inputs axes 48 wind 14 limbs
SW46 奇病与脉解 235 cases 345 pulse 568 similar 38 odd 03 rest
SW50 刺禁、浅深与针解 56 ban levels 16 relations 26 methods
SW56 皮部、经络与气穴气府 135 layers 1 counts skin branches 01 duplicated preceding
SW60 骨空、水热穴与本末 18 sites 16 water heat origin 26 source 016 parallel
SW62 气血有余不足 14 subjects confluence 15 time 6 regulation
SW63 缪刺、四时与经脉 16 side 26 season 15 crossing 136 channels
SW65 标本病传 56 branch 25 transfer 16 locations
SW66 天元纪与五运行 2 stem faces years heaven directions
SW68 六微旨与升降出入 2 arrival face clock meeting updown
SW69 五运太过不及与胜复 2 degree fields returning
SW70A 五常政纪的平气与从化 2 epochs qi normal changes
SW70B 地势、气立与药毒 28 position 67 tenths 12 governing root
SW71A 六元正纪的年位与气次 2 schedule timing
SW71B 六十岁与上中下位 2 same years regularity lateYears 27 calendar 02 restored
SW71C 迟早、五郁与寒热例外 2 delay sixChanges 26 exception 24 constant
SW72 遗编刺法与失守 2 direction migrate examples 12 offices
SW73 遗编本病与迁正退位 2 move upstream years 24 conditions
SW74A 司天在泉与脉应 2 seats 23 pulse 237 materials
SW74B 淫胜与复 26 contrast 2 stages 234 disease
SW74C 客主、奇偶与制方 267 source order 2 time 7 parity 24 hosts 23 rhythm
SW74D 病机十九条与治法 4 classify directions 6 order 7 roles 56 inside
SW75 比类、诊法与医误 03 teaching errors learning
SW79 阴阳脉解与泣下 23 name lead 38 subject 34 tears 14 grief
LS01 九针、十二原与本输 16 count transport 6 order needleScope
LS04 邪气、脏脉与寿夭刚柔 1 endpoint 58 population 6 technique 3 pulseSigns heartPulse lungPulse liverPulse spleenPulse kidneyPulse inverse 36 fuAndPulse 13 gates 568 bodyOrder
LS08 本神、终始与脉度 14 hurt spirit 56 first ending 3 level
LS10 经脉、络脉与气绝 1 paths 13 collaterals 15 exhaustion
LS11 经别、经水与刺度 1 water 16 scales 18 measureDomain
LS13 经筋与骨度 14 sinews 1 measures widths forearm
LS15 五十营、脉度与营卫 1 counts 2 solar reckoning 12 cycle 18 orifices
LS19 四时、热病与刺禁 35 timing 06 citation 36 sequence 26 fourSeasons 134 fiveEvils 356 mania feverBans 6 marks perturbation margin
LS25 标本先后与缓急 56 order scope priority stool
LS26 杂病、周痹与口问 34 answers correction location reasoning 356 mixedSymptoms
LS30 决气、肠胃与绝谷 13 names 1 length capacity alternateFilling 15 days 01 parallel
LS33 海论、五乱与胀 1 sea 34 water site 16 disturbance 14 distention
LS37 月令、体形与血络 26 month 68 profiles 36 blood 1 orientation
LS42 病传、梦候与五变 5 routes 25 day 34 clues fullDreams lodgedDreams 248 seasonalForms
LS47 本藏外应、五色与禁服 35 face 1 all 3 pulse pulseDirection 13 heartForm lungForm liverForm spleenForm kidneyForm viscera skin
LS50 论勇、论痛、背俞与天年 8 bravery ages constitution 16 back
LS55 逆顺与针刺时机 56 sequence windows 36 action
LS56 五味、卫气与贼风 16 taste 3 silence 8 age 136 guardQi
LS60 味、夺、动输与五禁 14 flavors 36 loss 13 breath 56 engraving 126 calendar
LS64 阴阳二十五人与五音 28 names pair ages 138 hairAndPulse handsAndSigns
LS66 百病始生、行针与积 45 spread 68 exception sequenceNeedle 4 causes 3 red 34 deposits
LS71 邪客与通天五态 8 people instruction 14 wake 13 guestPaths
LS74 卫气行、诊尺与刺节 12 cycles clock remainders 3 diagnosis 23 inspection 6 techniques
LS77 九宫八风与太一 2 boards stays winds omens calendar
LS78 九针、血气、岁露与惑 16 needle 1 taste amounts 24 season 34 sleep vision 12 bodyCalendar 25 annualWind 14 awake
LS81 痈疽部位与分期 134 site 5 progress 34 distinguish 15 channelOrder
NJ01 寸口、呼吸与分界 13 site cycle unit measure limits
NJ04 脉位、轻重与阴阳 23 qualities periods 3 weight depth
NJ08 生气、绝候与脉色 13 origin stop 34 speed 3 changes 6 inverse 23 color
NJ14 损至、四时脉与胃气 356 loss 3 paired rate ability splitCount sight 235 seasons portraits portraitLink 23 imagery spleen 05 reversal endpoints separateVariants
NJ16 得脉假令与三部九候 35 opposite 13 sections 3 knots patterns
NJ19 男女、乘伏与形脉 38 groups 3 hidden shape
NJ22 一脉二病、经络与终始 45 order 1 ends length extra luo 15 signs
NJ27 奇经八脉 1 overflow routes 34 symptoms
NJ30 营卫、三焦与脏腑 1 flow chest features offices 16 burners 12 water
NJ36 肾命门、窍与脏腑数 1 sides openings six paired organs 12 leaves
NJ42 肠胃、冲门、八会与老壮 1 gates face distance volume weight dimensions rearWater extraBase bore curves parallelWater 16 meetings 18 sleep 15 reserve
NJ48 虚实、五邪与脏腑病 34 axes causes wishes 24 relations 45 motion
NJ53 七传、积聚与留结 5 transfer ease steps successive explicitLimit reinjury seventh 14 masses 45 blocked return 25 season
NJ57 五泄、伤寒、狂癫与四诊 4 diarrhea overlap 34 pulses attachment 56 course 35 onset pain 3 methods
NJ62 井荥输经合与原穴 16 additional first direction sources locations roles 26 pairs
NJ69 补泻、迎随与四时 26 mother depth well times 6 avoid follow
NJ75 母子、泻南补北与治序 26 balance sequence tending purpose realization family adopted outcome minimum
NJ77 治未病与传脾 56 contrast forecast
NJ78 得气、补泻与迎随 6 action entry 26 meet 3 disease
SH00 序文的归属、方数与分母 08 share 0 source lineage 07 roster
SH01 辨脉、结名与异文 34 eating conditions 13 sequence 03 words
SH02 平脉与医患问答 3 direction conditions 03 sequence
SH03 时行、两感与病衰 24 climate 45 conditions sequence double
SH04 痓湿暍与湿家 35 variant 34 conditions soft scope sequence 56 thirst wind
SH05A 太阳、温病与风温 34 fever conditions 45 sequence
SH05B 桂枝汤、停服与坏病 7 changes formulas 67 after 36 conditions 57 stopOnce afterword 45 sequence
SH06A 太阳中篇的兼候、脉迟与汗解 3 options 36 late conditions 7 formulas 57 afterword 5 sequence 45 joint
SH06B 五苓散与发汗后 57 scope afterword 36 conditions 7 formulas 45 sequence
SH06C 禁汗与柴胡证 56 event sequence 36 one conditions 7 formulas 57 afterword
SH06D 火劫、反下与大柴胡汤 45 fire sequence 36 conditions 7 formulas extraDrug 57 afterword
SH07A 结胸、并病与下后 56 now 36 conditions 7 formulas 57 afterword 07 sixth 458 sequence
SH07B 泻心汤、复下与烧针 56 again sequence 36 conditions 7 formulas sameBody 57 afterword
SH07C 白虎汤禁例、脉代与去桂 6 surface 35 returning 36 conditions 7 formulas twoMethods 57 afterword 37 sequence inherit
SH08A 阳明三名与转属 4 scope 45 lesser transfer sequence 35 stage questions
SH08B 阳明汗出、能食与固瘕 34 sweat conditions 5 sequence
SH08C 承气汤与试后判断 7 rhubarb formulas 56 test sequence 36 conditions 57 afterword
SH08D 猪苓汤禁宜与柴胡汤 367 omit pig 36 conditions 7 formulas 57 sequence
SH08E 发黄、汗出与便候 35 yellow sequence 36 conditions 7 formulas 57 afterword
SH09 少阳与三阴受邪 5 receive 36 conditions 56 sequence
SH10 太阴与下利 37 limits 36 conditions 7 formulas 5 sequence
SH11A 少阴渴、谵语与死候 35 course 36 conditions 4 sequence
SH11B 少阴诸方及方后加减 37 links 36 conditions 7 formulas powder inherited 57 afterword sequence
SH12A 厥阴寒热与日数 34 cold 5 days sequence persist 36 conditions 7 formulas 57 afterword
SH12B 厥、呕与下利后 35 vomit returning 36 conditions 7 formulas swapName units 57 afterword 56 sequence
SH13 霍乱、吐利与转入阴 45 order sequence 36 conditions 7 formulas 57 afterword
SH14 差后、食复与劳复 34 food 36 conditions 7 formulas 57 afterword 56 sequence
SH15 可汗、禁汗与时令 26 season 36 conditions sequence
SH17 汗吐诸门的回指与计数 06 reference references 36 conditions
SH20 下法例外与误治 26 exception 36 conditions 56 sequence
SH22 卷末方与原方异量 7 appendix formulas rebuild quantities scale ginger shared 57 afterword
JG00 校序与除重 0 edition fragments 07 dedup
JG01A 治未病、实脾与传脾 6 near far otherOrgans 5 forecast 45 sequence
JG01B 脏腑经络病与表里 34 branches 7 formulae 4 tallies
JG02A 刚柔痓 34 branches 7 formulae
JG02B 湿痹脉候 34 branches 7 formulae
JG03 百合病与治后分支 56 branches 7 formulae
JG04 疟脉与疟母 345 branches 34 reverse 7 formulae
JG05 中风、历节与脚气附方 3 branches arm 7 formulae sameName
JG06 虚劳、脉候与诸伤 38 branches scope 7 formulae 4 injuries
JG07 肺痿与肺痈 34 branches nonUnique 7 formulae
JG08 奔豚发作与预断 5 branches future 7 formulae
JG09 胸痹与心背痛 3 branches direction 7 formulae
JG10 腹满与法当 35 branches actual 7 formulae
JG11 积聚与病位 14 branches motion 7 formulae
JG12A 四饮与留饮 4 branches roster 7 formulae 3 coughReading
JG12B 渴呕先后与五苓散 35 branches 7 five formulae 57 exception
JG13 消渴、淋家与汗禁 34 branches 56 prohibition 7 formulae
JG14A 水气五类与五脏水 46 branches 4 contrast 7 formulae
JG14B 水肿部位、先后与处置 356 branches 36 contrast 7 formulae
JG15 黄疸、渴与预后 35 branches contrast 7 formulae
JG16 出血先后与发汗禁忌 35 branches 6 contrast 7 formulae
JG17A 呕、吐与停服条件 67 branches 6 contrast 7 formulae
JG17B 下利、攻表与温里 56 branches contrast 7 formulae samePost
JG18 疮痈、流向与缺方 358 branches 07 contrast localSilence 7 formulae
JG19 转筋、蛔厥与乌梅丸 34 branches 7 contrast formulae lists
JG20 妊娠与既往病史 358 branches intervals 78 formulae
JG21 产后三病与郁冒 48 branches cold 78 formulae addendum
JG22 热入血室与经水 458 branches onset 78 formulae
JG23 杂疗与时令限制 07 paragraphs 27 seasons 5 night 7 formulae 6 turn
JG24 禽兽鱼虫饮食禁宜 6 pairs crab event also 7 formulae
JG25 果实菜谷饮食禁忌 26 months 6 amount orScope 56 sequence 7 formulae
WB00A 凡例、病类与治法 46 branches 0 directory 56 histories 67 principles measure
WB00B 原病篇的冬伤、岁气与禁刺 25 branches 24 commentary climate 568 needling
WB00C 原病篇的脉动与食复 3 branches 4 commentary 56 recurrence
WB01A 上焦九类与初起治法 46 scope kindNotes 7 portions recipes commentary 4 yinqiao
WB01B 上焦风温与方证 37 branches commentary 7 recipes changes 07 references
WB01C 误汗、斑疹与温毒 56 branches 7 recipes changes commentary 45 sweat
WB01D 上焦暑温与暑痫 57 branches 7 recipes changes substitute 348 commentary 4 damp
WB01E 伏暑、湿热与时令 245 branches 7 recipes changes 4 commentary 46 equalMix
WB01F 湿温、气分与闭阻 4 branches 7 recipes choice 34 commentary
WB01G 温疟、瘅疟与胃阴 47 branches 7 recipes assistant 06 commentary
WB01H 秋燥、伏气与清燥救肺汤 47 branches 7 recipes omittedDrugs 4 commentary
WB01I 补论的燥证与方禁 67 branches commentary victory coldSigns 7 recipes count 5 relief 3 optional minimum
WB02A 中焦阳明脉证与承气 37 branches 7 recipes 3 commentary
WB02B 下之不通、复查与复服 4 branches 7 recipes changes 46 commentary 57 review 07 fiveCauses 03 pulseReading
WB02C 湿温、温毒与发黄 34 branches 7 recipes changes 45 commentary
WB02D 禁淡渗与下后食禁 5 branches 7 recipes 46 commentary
WB02E 水逆与气血病位 34 branches commentary 7 recipes changes
WB02F 中焦湿的来路与寒湿 47 branches 7 recipes 4 commentary combined 3 orScope
WB02G 霍乱、转筋与附方异本 34 branches 7 recipes changes unit 67 commentary 07 experience versions
WB02H 湿热、内陷与中阳 3 branches 7 recipes 46 commentary 4 sinking
WB02I 痹、湿胜与阴黄 5 branches 7 recipes sameTitle 34 commentary 45 jaundice
WB02J 少阳疟与胃气 4 branches 7 recipes changes drugPair 45 commentary
WB02K 滞下与禁忌 35 branches 7 recipes changes 34 commentary 6 proverb
WB02L 秋燥与牛乳饮 7 branches recipes commentary
WB03A 阳明久羁、复脉与地黄 57 branches 7 recipes changes preparation 36 commentary
WB03B 开窍、存阴与搜邪 56 branches priority 7 recipes changes commentary
WB03C 少阴咽痛、战汗与蓄血 37 branches throat 7 recipes 56 commentary
WB03D 血室与病后调护 58 branches 7 recipes changes 678 commentary fiveMethods 6 convalescence
WB03E 暑伤与护阳 3 branches 7 recipes 4 commentary 56 newDrink
WB03F 寒湿、饮家与寒疝 57 branches 7 recipes root 17 commentary 6 exceptions
WB03G 湿郁、疟母与三疟 5 branches 7 recipes 46 commentary 3 thirst
WB03H 久痢、老年与酒客 78 branches 7 recipes 34 commentary 56 recurrent
WB03I 下焦燥证与内外病因 37 branches 7 recipes 47 sourceOfDryness
WB04A 杂说之六气、风与汗 02 branches 36 commentary
WB04B 温病与伤寒起病部位 14 branches 02 commentary
WB04C 苦寒化燥与三焦治法 67 branches 47 commentary 6 figures
WB05A 产后三论与方数 78 branches 48 commentary
WB05B 产后白芍与瘀血 78 branches commentary
WB05C 保胎、产后与剂次 78 branches recipes 578 thirdCup
WB06A 纯阳、小儿与痉因 48 branches 68 commentary 08 pediatrics
WB06B 痉证分纲、给药与预防 48 branches commentary 578 childOrder 68 prevent
WB06C 小儿汗法与疳疾 68 branches displacement 48 commentary 458 gan 58 fewer
WB06D 痘证、年龄与行浆 58 branches 248 commentary
WB06E 疹候与药性 7 branches 58 commentary
BC000 三品、君臣佐使与七情 7 directory roles grade permission seven otherwise 57 stop
BC001 久服、制法与药用部位 7 table changpu punctuation stem readings longevity
BC011 功效的分读与别名地域 7 table plantain dialect silence readings order
BC031 六芝的名称与属性 7 table zhi red boundaries
BC046 旋花根、主治与功效 7 table root role readings
BC064 茯苓久服与同名桂 7 table fuling gui readings
BC079 胡麻叶与枣叶 7 table sesame jujube readings
BC090 余粮、石脂与石英 7 table grain colour crystal readings
BC111 龙齿、蜂子与附药 7 table dragon bee readings
BC121 干姜性味、根名与百合 7 table ginger rootTitle lily readings
BC141 根、苗、实与水道 7 fruit table shoot path glyph readings
BC161 用量、久服与小毒 7 table wordOrder duration bellflower readings
BC181 猪苓、茯苓与苦味 7 table polypore bitter identifiers readings
BC201 葱实、陈粟与麻子 7 table scallion aged seed readings
BC216 磁石、石膏与同名 7 table magnet gypsum readings sharedNames
BC224 牛黄、牛角与产地 7 table ox clam readings
BC241 下品毒性与同名 7 table rhubarb homonym readings
BC261 主治对象与别名 7 table poison waterName readings
BC281 毒性程度与用法 7 table target degree ointment readings
BC305 豆类的制品与名称 7 table beans shortTitle readings
BC311 铁类、盐与治毒 7 table iron salts title readings
BC327 兽类、药用部位与未记 7 table camel silence readings
BC346 石蚕肉与主附条计数 7 table insect last coverage readings
X01 实脾、勿补与回指 6 reference fixed transfer minimum
X02 未病对象与预见 56 target forecast
X03 标本与先后 56 bridge order
X04 湿温的五类九类与禁宜 4 levels minimum 46 exclusion
X05 冬伤与藏精 25 spring exception minimum
X06 痉兼项强与风湿病因 4 scope causes minimum
X07 脉行与气行 1 length reference
X08 品级与方内职责 7 roles
X09 大黄、酒洗与方证 7 reference scope
X10 五苓散、汗后与利水 7 formulas drugs 57 scope
X11 淋家、禁汗与后果 56 action 46 subject
X12 桂枝汤与银翘散的初起条件 67 citation 57 timing
X13 少阴咽痛与续方 47 skin 57 order
X14 产后三病的转引与病因 48 quotation cause
X15 肠胃计量、括注与异读 1 annotation capacity precision length emended fraction
X16 热病第五禁刺与汗候 36 minimum adopted
X17 岁名与干支异文 2 branches
X18 病传七路与冬夏时刻 25 days hours
X19 六经血气多寡与异读 1 conflict selection
X20 十枣汤原量与再服 7 measures 57 repeat
"""


def study_topics():
    topics = {}
    for row in STUDIES.strip().splitlines():
        batch, topic, areas, *entries = row.split()
        for entry in entries:
            if entry.isdecimal():
                areas = entry
                continue
            key = batch + "." + entry
            if key in topics or not set(areas) <= AREAS.keys():
                raise ValueError(f"重复题号或未知题域 {row}")
            topics[key] = (areas, topic)
    return topics


# 新题按所研究的专章给出入口。章内具体的假设与适用范围仍按各条原题回查。
CHAPTERS = {
    "病传异读":"125", "病传分支与相乘":"125", "起病与相乘":"1345",
    "补证与分类":"346", "分类与后续问题":"03457", "共同病史的逐诊更新":"035",
    "分书的扩充与补证":"03467", "同一次下法的续诊":"356", "五味的共同分类":"1267",
    "方名与复察的共同读数":"567", "隐项与医学判断":"0456", "同诊身份与兼脉的检验":"0356",
    "医案能区分哪些读法":"3456", "五书医案的追加检验":"3456", "从病例相容到临床效应":"368",
    "多层单后件律的联合下界":"0", "不可达前件与拒绝律":"0",
    "固定显项与隐闭包": "0",
    "多层规则的上下界": "0367", "多层规则的剩余问题": "0", "候选合读与原表": "0134567", "未决文字与可确定的采说": "0167",
    "总论": "0", "证明导读": "0", "厥阴血气的原文与异读": "016", "三书共同观察与张量": "036",
    "传本源流与外部书目": "0", "一份病历怎样求解": "34567",
    "三支可达性": "367", "五行机制的可逆与信息损失": "245", "例外与判断撤回": "6",
    "六经三焦与脏腑": "345", "内伤外感与八纲": "34", "分类的共同读数": "45",
    "卫气营血与三焦": "34", "卫气营血的病程": "45", "原说与转引": "02567",
    "取穴与量度": "16", "地域体质与人群": "48", "异读与共同参数": "01367",
    "形量与容量": "18", "新理论的接入与无穷拼合": "0367", "方药组合的可分性": "7",
    "方药配伍与剂次": "57", "本草与方书外推": "678", "检验范围": "0",
    "治则与禁忌": "6", "治未病与实际预后": "56", "生命历程与妇儿": "18",
    "疫病与病位": "3456", "病传路径与病程拼合": "125", "病史与后续选择": "5",
    "病史的可见信息": "35", "病因与气机": "1245", "病机与可识别性": "245",
    "经验检验": "368", "缺文与回指": "067", "背景与新增证据": "345",
    "脉名与特征": "36", "脉象的分解代价": "36", "观察与最少补证": "3",
    "观察精度与最强共同尺度": "16", "计量共享的局部与整体": "16",
    "诊察一致与局部换码": "38", "跨书推论与独有证据": "346", "跨人群与量表": "38",
    "边际与共同取值": "8", "连续医案留出检验": "3567", "金元诸家病机": "456",
    "针灸经脉与计量": "16", "跨读法同模重验": "346", "制法与药位": "7",
    "共同结构的本质唯一性": "0357", "当代辨证与经典": "348",
    "脉家异说与同位标准": "36", "舌候与禁下的作用域": "3467",
    "脉证医案的独立对照": "356", "跨书联系的医学条件": "34567",
    "纪年与时令的共同尺度": "25", "病史恢复的维数证书": "35",
    "共存实例中的固定参数": "01", "处置次序与病程保持": "56", "七分书的共同坐标": "03",
    "学说扩展与保守性": "016", "撤去规范仍有的障碍": "46", "方药量比与替换": "7",
    "四诊合参与异议": "345", "病证分类标准与原词": "34", "开放量词与病程语言": "056",
}
# 同篇可收多个已审阅的模块。用明确登记的模块名纳入后续题目，不从题名猜测。
MODULES = {
    "LayerCosts":"0", "OnlineHistory":"035", "ClinicalBounds":"368",
    "EvidenceComparison":"0346", "Supplement":"03467",
    "Core": "0", "Interface": "36", "Tensor": "03", "TensorLower": "03",
    "Coexistence": "45", "Elimination": "036", "LabelOrder": "34", "Residual": "046",
    "Testimony": "06", "Typology": "18", "Rounds": "036", "Multiplicity": "34",
    "Necessary": "045", "MaximalInputs": "036", "Grounded": "036", "PrescriptionSynthesis": "567",
    "Safety": "78", "HerbAction": "7", "BodyFunction": "1", "Spirit": "1",
    "Constellation": "036", "Prognosis": "5", "Reuse": "0367", "Compact": "05",
    "SliceBound": "03", "PulseMonograph": "36", "LocalWires": "03", "Reporting": "358",
    "InterpretationFamily": "0346", "Irredundance": "036", "TrialEvidence": "368",
    "HistoryQuery": "3567", "InputVolume": "036", "ObservationalLanguage": "35",
    "Dampness": "346", "CorpusBoundary": "03", "ClinicalHistory": "3567", "OrganModel": "14",
    "ActionSequence": "56", "Chronology": "25", "Expansion": "016", "ExternalCases": "356",
    "FormulaScale": "7", "FourExams": "34", "HistoryCertificate": "35", "Language": "056",
    "NormFree": "6", "OverlapTree": "0", "Projection": "0", "SharedParameters": "0",
    "ChronologicalLink": "35", "Coding": "34", "MaskSelection": "03", "PhaseSynthesis": "2456",
    "Protocol": "38", "PulseSynthesis": "36", "Reference": "03", "Unification": "05",
    "WarmSynthesis": "3456", "EventClock": "5",
}
# 同一专章内，读法、一般方法、方后剂次等另按所问问题分域。
# 用模块和条目列首的定理作定位。若同一证明复用于不同问题，按原题区分。
NARROW = """
ActionSequence 57 Visits.response_open
Coding 04 three_enough slash_open 034 agree_iff 345 episode_minimum
Expansion 0 original_language compelled tests_iff finite_support 04 Limits.trial 12 Tastes.existing Tastes.forward_only Tastes.separating Tastes.swaps 16 Tastes.go_sources Columns.interval Tastes.response_iff Decisions.maximal_sides 13 Guards.align_iff 136 Guards.vary
FourExams 123 transpose 3 sources questions_iff encoding grouped_minimum 34 candidates exclusive_checks attainable pulse_sources unasked 134 transfer_exact eye_iff 35 forecast_iff
FormulaScale 57 thirst_iff half_batch every_prefix
SharedParameters 0 projection_iff restrict capacity_iff 1 silent_sites 56 one_window
NormFree 06 persistent greatest relax 4 opposed 5 outcome_windows
Branches 37 impossible_guard 6 compatible_iff priority_projection 0 relax_extension 67 common_proof
JointTrials 0 greatest boundary pullback 34 local_exact
Classification 34 consistent opposed_and_unknown same_review_conflict all_menus_possible transfer_face 45 ordered_transfer 346 inherited_ban
LabelTensor 345 all_proper
Chronology 2 distinct_triples same_support positions alternatives two_layouts elapsed 12 clock_periods breathing_open 245 separate 248 clinical_limits
Validation 3 floating_denominators joint_iff width_bound rate_equivalence 56 harm_iff
TongueScope 0367 addition_iff 6 separation_iff 36 fixed_source plain_rapid_iff commentary_iff 056 stool_iff 67 realization_iff 35 return_sources 57 stop_sources 34 sites_iff 367 substitute
Standard 348 pair_table 34 history_free exact_labels two_directions mouth_open three_way first_clause
Modality 36 obstruct 67 sweat_extension Wet.wet_iff 56 Liver.restored Fifth.open_outcomes
Priority 06 recover shorter trace_bounds Expansion.outside Cores.sub 67 Moist.projection Substitute.options 56 Urgent.locations Urgent.schedule_iff
PreventionTransfer 25 Spring.readings 256 Spring.changed_storage Common.joint_iff 5 Check.failed_forecasts 57 Check.attributed
VolumeGeometry 1 source_rows match_length fit_iff lower_le total_range initial_stock missing_water 15 trajectory all_supplies
Measurement 1 finest_amount capacity_core split_iff grouped_iff 56 forced_count repeat_iff
Precision 1 written prefix_extension
Mechanism 24 basis no_simultaneous step 2 incompatible_rise 145 eye_table
Influence 4 separable_iff strict_count relative_strength 14 reversal inverted_axes 48 both_routes 124 net_fibre 248 comparison 45 time_minimum
Cycles 2 coset 25 targets recurrence_link 02 splice two_routes_not_affine
Medication 7 substitute_iff root_required two_requirements scale_anchor
Materia 7 names_agree lists 67 maximal_iff cooccurrences more_pairs 567 tomorrow_answers
CaseSeries 367 wu_iff restricted_iff 3 sweat_site 35 denominators observed_floor drop_cost other_books 03 episode_guards
Observation 03 Trial.decoder_iff paired_exact windows_iff Extent.order 34 reported_full Abdomen.chart_iff Water.source 35 Abdomen.projection
CrossInference 0 gain_iff global_gain 56 Liver.independent 245 Data.open_iff 3 site_erasure
TransferScope 03 retained parallel_evidence 3 site_iff 036 false_gain_iff 036 opposite_iff one_support
ExternalCases 36 necessary three_cases missing_judgment 37 separated_reports three_workers 3 exact_counts named_tight
Population 38 historyMatters
Constitution 8 regionalTable sharpBounds inInterval 348 openNotLoose pulseLayers
Pulse 3 contrast_eq_iff 346 independent_permission
PulseTradition 3 necessary separated_witnesses one_crossing common_interval position_failure layers_exact rate_agreement
Readings 0 reading_fibre 01 measured_iff 07 counting_fibre 03 pain_iff 06 title_iff
Lacuna 06 previous_iff omissions_iff overlap four_limit 67 guard_iff 07 paired_image
Schools 4 represented shared_surface 35 paired_reports 345 common_case
FourSchools 56 late_open original_rows action_open 6 exact_boundary 67 named_cost
Transmission 0 grounded omitted_conclusion 06 coverage two_sites wet_switch 025 winter_switch 036 fifth_domain 07 peony
Symmetry 0 diagonal iso_iff correlated redundant invariant 37 four 57 dose_iff
Trajectories 05 report_cases Separation.same_marginals Timed.time_and_order 35 EpisodeLog.consistent 45 EpisodeLog.reverse_loss
CourseMatching 5 align_iff 135 time_code 15 ambiguous Identification.table held_out_text
TreeExtension 0 all_projections_iff extend_from_root outward_only largest_stable running_iff_binary join_possible finite_choice triangle retrace 05 prefix_iff 37 Wuling.running 35 Wuling.shared_answers 36 Wuling.action_iff Wuling.remaining_clash 67 Wuling.joint_targets
Probe 03 increments jointly_needed
Epidemic 4 project 45 full_iff 14 no_collapse 34 annotation_controls 6 method_iff
"""


def new_topics():
    result = {}
    for row in NARROW.strip().splitlines():
        module, group, *tags = row.split()
        for key in tags:
            if key.isdecimal():
                group = key
                continue
            require((module, key) not in result and set(group) <= AREAS.keys(), row)
            result[module, key] = group
    return result


ARITHMETIC = {
    "肠胃容量和长度": "1", "《难经》五十三难的七传": "5", "《灵枢·五十营》日行数": "12",
    "《灵枢·卫气行》的余分": "12", "两种五十九": "16", "气穴、气府的三百六十五": "1",
    "《灵枢·九宫八风》第七十七": "2", "六元正纪的六十岁": "2",
}
SUPPLEMENTS = {
    "guadi": ("7", "瓜蒂主治范围"), "stop": ("57", "停后服"), "damp": ("46", "湿家与兼寒"),
    "pulse": ("36", "脉象与汗法"), "wind": ("46", "伤风与自汗"), "case": ("35", "百合病"),
    "taste": ("16", "五味"), "fragment": ("06", "针石缺文"), "counts": ("06", "汗吐下条数"),
    "sw_scope": ("0", "素问条件范围"), "sw_limits": ("0", "素问语句范围"),
    "sw_classes": ("4", "素问病类"), "sw_causes": ("4", "素问病因"),
    "sw_episodes": ("5", "素问病程"), "jg_focus": ("34", "金匮诊候与所指"),
    "sw_patient": ("3", "素问诊察对象"), "jg_patient": ("67", "金匮食禁"),
    "温病下后无汗脉浮": ("36", "温病下后无汗脉浮"),
    "sw_senses": ("0", "素问词义"), "jg_senses": ("0", "金匮词义"),
}
HEAD = ["类别", "标识", "问题域", "分书", "题组", "原题或定位文字", "处理", "出处", "关联", "书证或式号与量词"]
MATH = {"reference": "回查", "bound": "绑定", "variable": "未定量"}
URL = re.compile(r"\[([^\]]+)\]\((https?://[^)]+)\)")
MODERN = ROOT / "docs" / "建模复核" / "现代研究"
JICHENG = re.compile(r"https://jicheng\.tw/tcm/book/([^\s?#]+?)/index\.html")
# 按电子页单设检索名。原校读、补证中已有的书名沿用原登记。括注只对应所列电子本。
EDITIONS = """
傷寒論（宋本） 伤寒论（宋本）
八十一難經 八十一难经
神農本草經_1 神农本草经（CM096）
金匱要略方論 金匮要略方论
針灸甲乙經 针灸甲乙经（文渊阁本）
針灸甲乙經_1 针灸甲乙经（CM042）
醫學綱目 楼英《医学纲目》
難經懸解 难经悬解
丁甘仁醫案 丁甘仁医案（页面标1927年）
三指禪 周学霆《三指禅》（道光七年本）
丹溪心法 丹溪心法（嘉靖十八年及万历二十九年本）
傅青主女科 傅青主女科（CM102）
傷寒九十論 许叔微《伤寒九十论》（北大扫描本）
儒門事親 张从正《儒门事亲》（大东书局等本）
儒門事親_1 张从正《儒门事亲》（CM026）
內外傷辨惑論 李杲《内外伤辨惑论》（万历十一年周氏本）
內外傷辨惑論_1 李杲《内外伤辨惑论》（CM027）
吳又可溫疫論歌括 王旭高《吴又可温疫论歌括》
吳鞠通醫案 吴鞠通医案（1936年大东书局本）
回春錄 回春录
外科正宗 陈实功《外科正宗》（万历四十五年本）
孫文垣醫案 孙一奎《孙文垣医案》（1936年大东书局本）
寓意草 喻昌《寓意草》（文渊阁本及日刊本）
廣瘟疫論 戴天章《广瘟疫论》（北大扫描本）
廣瘟疫論_1 戴天章《广瘟疫论》（CM072）
張聿青醫案 张聿青医案（戊午江阴吴氏本）
景岳全書 张介宾《景岳全书》（文渊阁本）
格致餘論 朱震亨《格致余论》（日本钞本及文渊阁本）
格致餘論_1 朱震亨《格致余论》（CM033）
洄溪醫案 徐大椿《洄溪医案》（咸丰及光绪刊本）
溫熱論箋正 温热论笺正（1936年世界书局本）
溫疫論 吴有性《温疫论》（国图旧钞本）
溫疫論_1 吴有性《温疫论》（CM070）
溫疫論私評 秋吉质《温疫论私评》（1936年世界书局本）
瀕湖脈學 李时珍《濒湖脉学》（明万历刊本及文渊阁本）
王旭高臨證醫案 王旭高临证医案（1936年世界书局本）
神應經 陈会、刘瑾《神应经》（早稻田本）
程杏軒醫案 程文囿《程杏轩医案》（1936年世界书局本）
素問玄機原病式 刘完素《素问玄机原病式》（吴勉学等本）
素問玄機原病式_1 刘完素《素问玄机原病式》（CM019）
經方實驗錄 经方实验录（永诸藏书修订电子本）
脈學輯要 丹波元简《脉学辑要》（聿修堂刊本等）
脈理求真 黄宫绣《脉理求真》
脈簡補義 周学海《脉简补义》（周氏医学丛书本）
脈義簡摩 周学海《脉义简摩》
脈訣 崔嘉彦《脉诀》（明万历癸未年金陵周氏本）
脈訣刊誤 戴起宗、汪机《脉诀刊误》（明嘉靖汪氏本）
脾胃論 李杲《脾胃论》（梅南书屋等本）
脾胃論_1 李杲《脾胃论》（CM028）
蘭室秘藏 兰室秘藏（明初叶刊巾箱本）
診宗三昧 张璐《诊宗三昧》（京都大学扫描本）
診家樞要 滑寿《诊家枢要》（周氏医学丛书本）
診家正眼 李中梓《诊家正眼》（北大扫描本）
醫學心悟 程国彭《医学心悟》（经纶堂本）
針灸大成 杨继洲《针灸大成》（清康熙李月桂刻本等）
類經圖翼 张介宾《类经图翼》（天启四年及文渊阁本）
"""


def book_pages(doc):
    pages = defaultdict(set)
    for case in doc["research"]["readings"]:
        for s in case["sources"]:
            if m := JICHENG.fullmatch(s["url"]):
                pages[m[1]].add(s["book"])
    for s in doc["global"]["additional_sources"]:
        if m := JICHENG.fullmatch(s["url"]):
            pages[m[1]].add(s["title"])
    for line in EDITIONS.strip().splitlines():
        slug, title = line.split(maxsplit=1)
        pages[slug].add(title)
    return {slug: "、".join(sorted(titles)) for slug, titles in pages.items()}


def require(ok, where):
    if not ok:
        raise ValueError(f"总目核对失败　{where}")


def areas(values):
    return "".join(sorted(set("".join(values))))


def book_names(keys):
    codes = {k[:2] for k in keys}
    require(codes <= TITLES.keys(), codes)
    return "、".join(title for code, title in TITLES.items() if code in codes)


def local_source(row):
    return f"corpus/{BOOKS[row['key'][:2]]}.txt#L{row['line']}"


def local_data(doc):
    """核底本、切分、四配置用途及公式。只用原有归属和校读，不把引文条数当作证据权重。"""
    g = doc["global"]
    require(list(g["configurations"]) == ["original", "adopted", "joint", "strict"], "配置顺序")
    texts = {t: (ROOT / "corpus" / (t + ".txt")).read_text(encoding="utf8").splitlines()
             for t in set(BOOKS.values())}
    rows, items = {}, {}
    for row in doc["research"]["locations"]:
        key = row["key"]
        book = texts[BOOKS[key[:2]]]
        require(key not in rows and row["book"] == TITLES[key[:2]] and
                book[row["line"]-1] == row["text"], key)
        rows[key] = row
        for n, item in enumerate(row["items"], 1):
            k = item["id"]
            require(k == f"{key}@{n}" and k not in items and
                    row["text"][item["start"]:item["end"]] == item["quote"], k)
            items[k] = item
    require(len(rows) == 7504 and len(items) == 58051 and items.keys() == g["citations"].keys(), "分项")
    require(Counter(x["math"] for x in g["citations"].values()) ==
            {"bound": 55241, "reference": 2780, "variable": 30}, "分项口径")
    for k, c in g["citations"].items():
        f = g["formulae"][c["formula"]]
        require(c["formula"] >= 0 and f["predicate"] and f["quantifier"] and
                f["subject"] and f["object"] and f["when"] and f["unless"] and "time" in f, k)
        if c["math"] == "variable":
            require(c["variable"] == g["open_models"]["items"][k]["case"], k)
        if "source_span" in c:
            x = c["source_span"]
            require(rows[x["location"]]["text"][x["start"]:x["end"]] == x["quote"], k)
    return rows, items


def questions(doc, rows, items, topics):
    """逐个重找题引在原行的全部位置。重复短引不能任拣一处，整行用表与短引分开。"""
    links = defaultdict(list)
    findings = {}
    for study in doc["research"]["studies"]:
        batch = study["batch"]
        path = ROOT / "docs" / "研究" / (batch + ".md")
        lines = {line[3:]: n for n, line in enumerate(path.read_text(encoding="utf8").splitlines(), 1)
                 if line.startswith("## ")}
        for f in study["findings"]:
            k = f["id"]
            verified = doc["global"]["questions"][k]
            require(k not in findings and k.startswith(batch + ".") and f["question"] in lines, k)
            require(f["status"] == verified["status"] and f["proofs"] == verified["theorem_signatures"], k)
            keys = set(f["table_sources"])
            hits = []
            for e in f["evidence"]:
                key, quote = e["key"], e["quote"]
                keys.add(key)
                row = rows[key]
                where = []
                start = row["text"].find(quote)
                while start >= 0:
                    end = start + len(quote)
                    overlap = [x["id"] for x in row["items"] if start < x["end"] and x["start"] < end]
                    where.append([start, end, overlap])
                    for part in overlap:
                        if k not in links[part]:
                            links[part].append(k)
                    start = row["text"].find(quote, start + 1)
                require(where, k)
                hits.append(where)
            require(hits == verified["evidence_hits"] and keys == set(verified["locations"]) and
                    keys <= rows.keys(), k)
            findings[k] = (f, f"{path.relative_to(ROOT)}#L{lines[f['question']]}")
    require(topics.keys() == findings.keys() == doc["global"]["questions"].keys(),
            topics.keys() ^ findings.keys())
    require(links.keys() == items.keys(), "原题短引相交未覆盖分项")
    return findings, links


def readings(doc, rows, items):
    g = doc["global"]
    cases = {}
    for r in doc["research"]["readings"]:
        k = r["id"]
        applied = g["reading_map"]["cases"][k]
        hits = sorted({i for hit in r["anchor_hits"] for i in hit["items"]})
        require(k not in cases and set(r["keys"]) <= rows.keys() and
                hits == g["readings"][k]["intersections"] and set(applied["items"]) <= items.keys(), k)
        require((r["decision"] == "未决") == (k in g["open_models"]["cases"]), k)
        require(r["sources"] and all(s["url"] and s["quote"] and s["book"] for s in r["sources"]), k)
        cases[k] = r
    require(len(cases) == 927 and cases.keys() == g["reading_map"]["cases"].keys() ==
            g["readings"].keys(), "校读案数")
    # 校读所及和题引相交分别核对。太阳不退位一案没有对应的明文待考分项。
    inverse = defaultdict(set)
    for k in cases:
        for i in g["reading_map"]["cases"][k]["items"]:
            inverse[i].add(k)
    require(inverse == {i: set(v) for i,v in g["reading_map"]["items"].items()}, "校读反查")
    return cases


def usage(cite):
    use = cite["use"]
    return use if isinstance(use, list) else [use] * 4


def actual_forms(g):
    """只按完整 JSON 字段相同重新分组。对象键序无关，实参列序、原词、条件与语气保持。"""
    def exact(f):
        return json.dumps(f, ensure_ascii=False, sort_keys=True, separators=(",",":"))
    seen = {exact(f): i for i,f in enumerate(g["formulae"])}
    require(len(seen) == len(g["formulae"]), "主式有逐字段重复")
    out = {}
    for reading in ("original", "selected"):
        changes = {}
        quantifiers = 0
        for k, alternatives in g["parameters"].items():
            if reading not in alternatives:
                continue
            formula = alternatives[reading]
            changes[k] = seen.setdefault(exact(formula), len(seen))
            base = g["formulae"][g["citations"][k]["formula"]]
            quantifiers += base["quantifier"] != formula["quantifier"]
        print(reading, "另有读法式", len(changes), "量词改变", quantifiers)
        out[reading] = changes
    return out


def source_layers(items, citations, changes, show):
    """已知式号，判断四种用途能否同时由一个分层标记复原。"""
    layers = sorted({item["layer"] for item in items.values()})
    roles = {k: tuple(usage(x)) for k,x in citations.items()}
    groups = defaultdict(list)
    for k,x in citations.items():
        groups[changes.get(k,x["formula"])].append(k)
    mixed = {f:ks for f,ks in groups.items() if len({roles[k] for k in ks}) > 1}
    where = {k:items[k]["layer"] for ks in mixed.values() for k in ks}
    edges = Counter()
    for f,ks in mixed.items():
        edges.update({tuple(sorted((where[a],where[b]))) for a,b in combinations(ks,2)
                      if roles[a] != roles[b]})

    def errors(mark):
        cells = defaultdict(Counter)
        for f,ks in mixed.items():
            for k in ks:
                cells[f, mark(k)][roles[k]] += 1
        return sum(sum(v.values()) - max(v.values()) for v in cells.values())

    tests = [lambda k: None, lambda k: k[:2], lambda k: k.split("@")[0],
             lambda k: items[k]["mode"], lambda k: items[k]["speaker"],
             lambda k: where[k] == "正文", lambda k: where[k] == "引文"]
    rates = [errors(mark) for mark in tests]
    exact = 0
    for colors in product((0,1), repeat=len(layers)):
        bit = dict(zip(layers,colors))
        valid = errors(lambda k: bit[where[k]]) == 0
        require(valid == all(bit[x] != bit[y] for x,y in edges), "分层判据")
        exact += valid
    require(len(layers) == 8 and exact == 64 and rates[-3:] == [0,7,0], "分层标记")
    print("用途不同的同式组", len(mixed), "分项", len(where), "组内不同层", dict(edges))
    print("最少误分项（无、分书、原行、语气、说话者、是否正文、是否引文）", *rates,
          "合格二分", exact, "/", 2**len(layers))
    if show:
        for f,ks in mixed.items():
            if any(a.split("@")[0] == b.split("@")[0] and roles[a] != roles[b]
                   for a,b in combinations(ks,2)):
                print("同一行、同式而用途不同", f, ks)


def attribution(citations, profile, show, resolved=None):
    """固定式号与分书、式号与用途两张计数表，穷尽余下的可选归属。"""
    use_original = resolved is not None and profile == 0
    changes = resolved if resolved is not None else {}
    counts = Counter((changes.get(k,x["formula"]), k[:2], usage(x)[profile]) for k,x in citations.items())
    books, uses = defaultdict(Counter), defaultdict(Counter)
    totals = Counter()
    for (f, b, u), n in counts.items():
        books[f][b] += n
        uses[f][u] += n
        totals[b, u] += n
    spurious = {(f,b,u) for f in books for b in books[f] for u in uses[f]
                if (b,u) in totals and (f,b,u) not in counts}
    choices = {}
    for f, by_book in books.items():
        by_use = uses[f]
        if len(by_book) == 1 or len(by_use) == 1:
            continue
        require(len(by_book) == len(by_use) == 2, ("须改用多行列枚举", f))
        a,b = sorted(by_book)
        x,y = sorted(by_use)
        options = []
        # 第一格为 t 时，其余三格由行列总数确定。这里只保留非负整数。
        for t in range(min(by_book[a], by_use[x])+1):
            candidate = {(a,x): t, (a,y): by_book[a]-t, (b,x): by_use[x]-t,
                         (b,y): by_book[b]-by_use[x]+t}
            if min(candidate.values()) >= 0:
                options.append({cell: n-counts[(f,*cell)] for cell,n in candidate.items()})
        require(any(not any(d.values()) for d in options), f)
        choices[f] = options
    cells = sorted({cell for options in choices.values() for cell in options[0]})
    shifts = [[tuple(d.get(cell,0) for cell in cells) for d in options] for options in choices.values()]
    remaining = Counter()
    for setting in product(*shifts):
        delta = tuple(map(sum, zip(*setting)))
        require(all(totals[cell]+v > 0 for cell,v in zip(cells,delta)), "两两出现关系有变")
        remaining[delta] += 1
    require(remaining[(0,)*len(cells)] == 1, "全部计数不能唯一恢复本表")
    # 每组查询均只准读一格“分书 × 用途”计数。按包含关系保留所有极小组。
    minimal = []
    for size in range(len(cells)+1):
        for selection in combinations(range(len(cells)), size):
            if any(set(a) <= set(selection) for a in minimal):
                continue
            if sum(n for d,n in remaining.items() if all(d[j] == 0 for j in selection)) == 1:
                minimal.append(selection)
    observed = (len(books), len(counts), len(spurious), len(choices), sum(remaining.values()))
    expected = (57484,57587,26,13,8192) if use_original else (57491,57595,28,14,16384)
    require(observed == expected and len(minimal) == 16 and
            all(len(a) == 2 for a in minimal), "式号、分书和用途的投影结果已变")
    print("式", len(books), "三元组", len(counts), "两两出现拼合多出", len(spurious),
          "可换式", len(choices), "计数候选", sum(remaining.values()),
          "补验最少格数", min(map(len,minimal)), "极小组", len(minimal))
    if show:
        for f in choices:
            print("式", f, "实见", [(k,usage(x)[profile]) for k,x in citations.items() if x["formula"] == f],
                  "误加", sorted((b,u) for j,b,u in spurious if j == f))
        for j,cell in enumerate(cells):
            print("仅补", cell, totals[cell], "剩余表数", sum(n for d,n in remaining.items() if d[j] == 0))
        for a in minimal:
            print("极小组", *(cells[j] for j in a))
        print("每个三元组的分项数分布", dict(sorted(Counter(counts.values()).items())))
    return set(choices)


def records(doc):
    """生成轻量索引。计算涉及的条件树、读法域和完整引句仍按原键取回。"""
    g = doc["global"]
    topics = study_topics()
    rows, items = local_data(doc)
    findings, links = questions(doc, rows, items, topics)
    cases = readings(doc, rows, items)
    by_proof = new_topics()
    titles = book_pages(doc)
    by_page = defaultdict(list)
    by_item = {k: areas(topics[q][0] for q in related) for k,related in links.items()}
    table, extra = {}, {}

    def add(kind, key, group, books, topic, question, status, path, refs=(), source="", detail=None):
        if source and kind not in ("分项", "电子本"):
            for slug in dict.fromkeys(JICHENG.findall(source)):
                by_page[slug].append(key)
                if slug in titles and titles[slug] not in source:
                    source += " ｜ 检索名 " + titles[slug]
        record = [kind, key, group, books, topic, question, status, path, ",".join(refs), source]
        require(key not in table and group and all(isinstance(s, str) and "\n" not in s and
                "\t" not in s and "\r" not in s for s in record), key)
        table[key] = record
        if detail is not None:
            extra[key] = detail

    for k in sorted(findings):
        f, path = findings[k]
        group, topic = topics[k]
        where = g["questions"][k]["locations"]
        add("原题", k, group, book_names(where), topic, f["question"], f["status"], path,
            [*where, *f["reading_cases"]], detail={name: v for name,v in f.items() if name != "data"})
    for n, x in enumerate(doc["research"]["arithmetic"]):
        linked = x["originals"] + [x["reading"]]
        group = areas(topics[q][0] for q in linked)
        books = book_names(key for q in linked for key in g["questions"][q]["locations"])
        add("算术校读", f"算术/{n}", group, books, x["topic"], findings[x["reading"]][0]["question"],
            x["decision"], f"data/medical-harness.json research.arithmetic[{n}]", linked, detail=x)
    anchors = {}
    for b in TITLES.values():
        path = ROOT / "docs" / "校读" / (b + ".md")
        anchors[b] = set(re.findall(r'<a id="([^"]+)"></a>', path.read_text(encoding="utf8")))
    for k, case in cases.items():
        book = book_names(case["keys"])
        anchor = "case-" + k.lower().replace(".", "-")
        require(anchor in anchors[book], k)
        path = f"docs/校读/{book}.md#{anchor}"
        affected = g["reading_map"]["cases"][k]["items"]
        group = areas(by_item[i] for i in affected)
        # 一案多个版本逐处列出，不把同书异名或异本合并为独立来源。
        add("校读", k, group, book, case["issue"], case["anchor"], case["decision"], path,
            case["keys"] + affected, detail=case)
        for n, s in enumerate(case["sources"], 1):
            add("校读书证", f"{k}/{n}", group, book, case["issue"], s["quote"], s["evidence"],
                path, [k, *case["keys"]], f"{s['book']} · {s['section']} · {s['url']}", s)

    from unified_bibliography import variants
    covered = set()
    for ident, path, row in variants():
        k, book, speaker, phrase, url, where, limit = row
        require(k in cases and k in table, ident)
        covered.add(k)
        add("校读补证", ident, table[k][2], table[k][3], book, phrase, speaker, path, [k],
            book + " · " + url, dict(校读案=k, 书名与篇次=book, 话语身份=speaker, 原句=phrase,
                                     书页=url, 摘录行=where, 所能判定与限制=limit))
    require({k for k, c in cases.items() if c["decision"] == "未决"} <= covered, "未决案的对读缺项")

    for k, alternatives in g["parameters"].items():
        ref = g["citations"][k]
        for which, f in alternatives.items():
            require(k in items and which in ("original", "selected") and f["predicate"] and
                    f["quantifier"] and f["subject"] and f["object"] and
                    f["when"] and f["unless"] and "time" in f, k)
            base = g["formulae"][ref["formula"]]
            add("读法式", f"{k}/{which}", by_item[k], TITLES[k[:2]],
                "底本原读" if which == "original" else "采用支", items[k]["quote"],
                f"{base['quantifier']} → {f['quantifier']}",
                f"data/medical-harness.json global.parameters[{k}].{which}",
                [k, *g["reading_map"]["items"].get(k, ())], detail=f)

    for family in ("additional_sources", "abstracts"):
        for n, x in enumerate(g[family]):
            group, topic = SUPPLEMENTS[x["scope"]]
            ref = " · ".join(s for s in (x["title"], x.get("section"), x.get("doi"), x["url"]) if s)
            add("补证", f"{family}/{n}", group, "", topic, x["quote"], x.get("evidence", "对读"),
                f"data/medical-harness.json global.{family}[{n}]", source=ref, detail=x)

    for path in sorted(MODERN.glob("*.tsv")):
        with path.open(encoding="utf8", newline="") as handle:
            for n, x in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
                keys = x["分项"].split(",")
                require(set(keys) <= items.keys(), (path, n))
                ref = f"{x['题名']} · https://openalex.org/{x['OpenAlex']}" if x["OpenAlex"] else ""
                add("现代对读", f"文献/{path.stem}/{n}", areas(by_item[i] for i in keys),
                    book_names(keys), x["争点"], x["短引"], x["状态"],
                    f"{path.relative_to(ROOT)}#L{n}", keys, ref, x)

    chapters = {p.name: p for p in sorted(HERE.glob("*.md")) if p.stem != "理论与文献总目"}
    chapter_questions = defaultdict(list)
    for path in sorted((FORMAL / "unified").glob("*.json")):
        for n, x in enumerate(json.loads(path.read_text(encoding="utf8")), 1):
            chapter = x["chapter"]
            key = f"新题/{path.stem}/{n}"
            refs, sources = x["local"], x["sources"]
            require(chapter in chapters and (refs or sources) and
                    all(t in rows or t in items for t in refs) and x["question"] and x["proofs"] and
                    (FORMAL / "MedicalHarness" / "Unified" / (x["module"] + ".lean")).is_file(), key)
            topic = chapters[chapter].stem
            chapter_questions[chapter].append(key)
            group = CHAPTERS.get(topic, MODULES.get(x["module"], "待分"))
            group = by_proof.get((x["module"], x["proofs"][0]), group)
            if x["module"] == "JointTrials" and x["proofs"][0] == "restrict":
                group = {"全部规定实例有模型，是否足以保证所有非空分支仍可达？": "0",
                         "能否把吴氏首条全部证候与伤寒论第109条四候当作同诊？": "34"}.get(x["question"], group)
            add("新题", key, group, book_names(refs), topic, x["question"],
                x["status"], f"{path.relative_to(ROOT)}[{n-1}]", refs, " ｜ ".join(sources), x)

    # 同章正文可能另有版本、学术史和方法来源。正文链接只记录到本行，不扩给整章每题。
    guides = [HERE.parent / f"{s}.md" for s in ("底本与整理记录", "算术校勘文献")]
    for path in [*chapters.values(), *guides]:
        name = path.name
        topic = path.stem
        lines = path.read_text(encoding="utf8").splitlines()
        known = areas(table[k][2] for k in chapter_questions[name] if table[k][2] != "待分")
        # 新章可先于逐题 JSON 入库。只用章首明链、已人工登记的证明模块作检索入口。
        if not known and not chapter_questions[name] and topic not in CHAPTERS:
            stop = next((i for i,line in enumerate(lines) if line.startswith("## ")), len(lines))
            modules = re.findall(r"/MedicalHarness/Unified/(\w+)\.lean", "\n".join(lines[:stop]))
            known = areas(MODULES[m] for m in modules if m in MODULES)
        group = CHAPTERS.get(topic, "0" if path in guides else known or "待分")
        heading = next((line[2:] for line in lines if line.startswith("# ")), topic)
        add("底本说明" if path in guides else "专章", f"章/{topic}", group, "", topic, heading,
            "正文", str(path.relative_to(ROOT)),
            chapter_questions[name])
        section = heading
        for n, line in enumerate(lines, 1):
            if line.startswith("##"):
                section = line.lstrip("# ")
                if topic == "算术校勘文献" and line.startswith("## "):
                    group = ARITHMETIC.get(section, "0")
            for j, (title, url) in enumerate(URL.findall(line), 1):
                add("正文书目", f"章/{topic}/{n}/{j}", group, "", topic, section, "链接",
                    f"{path.relative_to(ROOT)}#L{n}", [f"章/{topic}"], title + " · " + url, line)

    for slug, refs in sorted(by_page.items()):
        known = areas(table[k][2] for k in refs if table[k][2] != "待分")
        url = f"https://jicheng.tw/tcm/book/{slug}/index.html"
        title = titles.get(slug, slug)
        add("电子本", "本/" + slug, known or "待分", "", "中医笈成", title,
            "同一电子页" if slug in titles else "待核题名", url, refs, title + " · " + url,
            {kind: [r for r in refs if table[r][0] == kind] for kind in sorted({table[r][0] for r in refs})})

    for key, row in rows.items():
        if not row["items"]:
            add("结构", key, "0", row["book"], row["role"], row["text"], "定位", local_source(row),
                row["findings"])
        for item in row["items"]:
            k = item["id"]
            c = g["citations"][k]
            f = g["formulae"][c["formula"]]
            # 题引相交与校读实际所及分别反查。不给同一行中的其余分项追加这项校读。
            refs = links[k] + g["reading_map"]["items"].get(k, [])
            add("分项", k, by_item[k], row["book"], c["domain"], item["quote"],
                MATH[c["math"]] + "/" + usage(c)[2], f"{local_source(row)}[{item['start']},{item['end']})",
                refs, f"{c['formula']}/{f['quantifier']}")
    for key, entry in table.items():
        if entry[8]:
            require(all(ref in table or ref in rows for ref in entry[8].split(",")), f"{key} 的关联项")
    return table, extra, rows, items


def details(doc, record, extra, rows, items):
    g = doc["global"]
    kind, key = record[:2]
    detail = extra.get(key)
    if kind == "分项":
        row = rows[key.split("@")[0]]
        c = g["citations"][key]
        f = g["formulae"][c["formula"]]
        choice = g["reading_map"]["items"].get(key, [])
        result = {
            "篇条": [row["book"], row["chapter"], row["clause"], row["line"]],
            "分项": items[key], "原有定位与采用理由": c, "主式": f,
            "读法另式": g["parameters"].get(key, {}),
            "四种用途": dict(zip(g["configurations"].values(), usage(c))),
            "校读实际所及": choice, "另列解释": g["reading_map"]["additional"].get(key),
            "同处表引": row["table_uses"],
        }
        if c["math"] == "variable":
            result["变量"] = g["open_models"]["items"][key]
            result["未决范围"] = g["open_models"]["cases"][c["variable"]]
        return result
    if kind == "校读":
        return {"原案": detail, "实际所及": g["reading_map"]["cases"][key],
                "未决范围": g["open_models"]["cases"].get(key)}
    if kind == "原题":
        return {"原题": detail, "题引起讫与相交分项": g["questions"][key]["evidence_hits"],
                "定理位置与声明": {proof:g["signatures"][proof] for proof in detail["proofs"]}}
    if kind == "新题":
        names = ["MedicalHarness.Unified." + detail["module"] + "." + p for p in detail["proofs"]]
        return {"新题": detail, "证明文件": f"formal/MedicalHarness/Unified/{detail['module']}.lean",
                "声明所在文件": sorted({g["signatures"][p]["file"] for p in names if p in g["signatures"]}),
                "公开定理": names, "正式导出已有声明": {p:g["signatures"][p] for p in names
                                                     if p in g["signatures"]}}
    return detail


def check_table(table):
    with TABLE.open(encoding="utf8", newline="") as handle:
        reader = csv.reader(handle, delimiter="\t")
        require(next(reader) == HEAD, "总目表头")
        for n, record in enumerate(table.values(), 2):
            require(next(reader, None) == record, f"第{n}行 {record[1]}")
        require(next(reader, None) is None, "总目末行")


def summary(table, doc):
    count = Counter(x[0] for x in table.values())
    print("　".join(f"{k} {v}" for k,v in count.items()))
    print("问题域　原题　相交分项　涉及校读　新题")
    for i,title in AREAS.items():
        counts = Counter(x[0] for x in table.values() if i in x[2])
        print(i, title, *(counts[k] for k in ("原题", "分项", "校读", "新题")))
    extras = sorted(set(x[4] for x in table.values() if x[2] == "待分"))
    if extras:
        print("已保留、尚未人工分域", "、".join(extras))
    g = doc["global"]
    anchors = {k for case in g["readings"].values() for k in case["intersections"]}
    affected = g["reading_map"]["items"]
    cases = doc["research"]["readings"]
    refs = [s for case in cases for s in case["sources"]]
    counts = (len(anchors), len(affected), len(anchors & affected.keys()),
              len(anchors - affected.keys()), len(affected.keys() - anchors),
              sum(map(len, affected.values())), sum(len(v) > 1 for v in affected.values()))
    print("校读题引相交、实际所及、交集、多取、漏取、关联总数、多案所及", *counts)
    print("校读题名数、网址数", len({s["book"] for s in refs}), len({s["url"] for s in refs}),
          dict(Counter(s["evidence"] for s in refs)))
    print("分书　单书原题　绑定　未定量　回查　校读　未决")
    for b, name in TITLES.items():
        c = Counter(x["math"] for k,x in g["citations"].items() if k.startswith(b))
        decisions = [s["decision"] for s in cases if s["keys"][0].startswith(b)]
        print(name, sum(k.startswith(b) for k in g["questions"]), c["bound"], c["variable"],
              c["reference"], len(decisions), decisions.count("未决"))


def main():
    parser = ArgumentParser(description=__doc__)
    task = parser.add_mutually_exclusive_group()
    task.add_argument("--write", action="store_true", help="重建学说与文献.tsv，并逐行重读")
    task.add_argument("--check", action="store_true", help="与已存总目逐栏核对")
    parser.add_argument("--attribution", action="store_true", help="列出归属试验的相交式、分项及全部极小补验组")
    parser.add_argument("--id", help="精确标识。原行键可列该行全部分项")
    parser.add_argument("--formula", type=int, help="按既有式号查全部分项")
    parser.add_argument("--ref", help="反查关联栏中与所给标识完全相同的记录")
    parser.add_argument("--book", help="分书名或两字母代号")
    parser.add_argument("--area", choices=AREAS, help="研究计划问题域编号，另列 0 为文献与方法")
    parser.add_argument("--kind", help="原题、算术校读、校读、校读书证、校读补证、读法式、补证、现代对读、新题、专章、底本说明、正文书目、电子本、结构、分项")
    parser.add_argument("--find", help="在表内按原字检索")
    parser.add_argument("--source", help="在书证栏按原字检索")
    parser.add_argument("--edition", help="按中医笈成书页的完整目录名检索，保留 _1 等异本标记")
    parser.add_argument("--limit", type=int, default=10, help="最多显示的行数，0 表示全部")
    parser.add_argument("--detail", action="store_true", help="还原题干、前提、结论、分项公式或原校读")
    a = parser.parse_args()
    if a.limit < 0:
        parser.error("显示行数须非负")
    doc = read_document()
    table, extra, rows, items = records(doc)
    if a.write or a.check or a.attribution:
        resolved = actual_forms(doc["global"])
        for variant, changes in {"主式号": {}, **resolved}.items():
            print(variant, end="　")
            source_layers(items, doc["global"]["citations"], changes, a.attribution and not changes)
        for i, title in enumerate(doc["global"]["configurations"].values()):
            print(title, "主式号", end="　")
            original = attribution(doc["global"]["citations"], i, a.attribution and i == 2)
            print(title, "逐字段", end="　")
            specific = attribution(doc["global"]["citations"], i, False,
                                   resolved["original" if i == 0 else "selected"])
            require(original - specific == ({19496} if i == 0 else set()) and not specific - original,
                    "按读法分组后可变的式号不同")
    if a.write:
        with TABLE.open("w", encoding="utf8", newline="") as handle:
            writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
            writer.writerow(HEAD)
            writer.writerows(table.values())
    if a.write or a.check:
        check_table(table)
        print("总目逐栏相同", len(table))
    if not any([a.id, a.ref, a.kind, a.area, a.book, a.find, a.source, a.edition, a.formula is not None]):
        summary(table, doc)
        return
    book = TITLES.get(a.book, a.book)
    found = 0
    for k, rec in table.items():
        if a.id and k != a.id and not (a.id in rows and rec[0] == "分项" and k.startswith(a.id + "@")):
            continue
        if a.formula is not None and (k not in items or doc["global"]["citations"][k]["formula"] != a.formula):
            continue
        if a.ref and a.ref not in rec[8].split(","):
            continue
        if a.kind and a.kind != rec[0] or a.area and a.area not in rec[2]:
            continue
        if book and book not in rec[3].split("、"):
            continue
        if a.edition and a.edition not in JICHENG.findall(rec[9]):
            continue
        if a.find and a.find not in "\t".join(rec) or a.source and (rec[0] == "分项" or a.source not in rec[9]):
            continue
        found += 1
        if a.limit and found > a.limit:
            continue
        print("\t".join(rec))
        if a.detail:
            data = details(doc, rec, extra, rows, items)
            if data is not None:
                print(json.dumps(data, ensure_ascii=False, indent=2))
    print("命中", found, "显示", min(found, a.limit or found))


if __name__ == "__main__":
    main()
