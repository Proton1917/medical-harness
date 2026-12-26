"""存字、校注与句读选择。杨注的数字按其本身的解释保留，绝不替换项目正文。"""
from itertools import product
from global_ledger import require

# 切分沿用版本 3 的十六个区间。各元组依次为《太素》正文、注、本注中的对象、
# 组内数及所候的内容。未明的组或序不补值。数词为数字时也不径认是从一到九的序号。
YANG = (
 ("九竅三百六十五。","故九竅合九野三百六十五數也。","九野",None,["九窍","三百六十五数"]),
 ("人一以觀動靜，","九數各有九分義，故人之一分法動靜也。","人",1,["动静"]),
 ("天二以候五色，","天之二分之義候五色","天",2,["五色"]),
 ("七星應之以候發毋澤也，","七星分發皆天之候。","七星",None,["发毋泽"]),
 ("五音一以候宮商角徵羽，","五音一分之義，以候人之五聲也。","五音",1,["宫","商","角","徵","羽"]),
 ("六律有餘不足應之，","六律升降，以候虛實。","六律",None,["虚实"]),
 ("二地一以候高下有餘，","地之一分之義，以候高下有餘也。","地",1,["高下有余"]),
 ("九野一節輸應之以候閉，","九野一分之義，候三百六十五節氣輸穴閉之不泄也。","九野",1,["节气输穴闭而不泄"]),
 ("三人變一分候齒，泄多血少，","人九變一分之義，候齒及泄多血少。","人",1,["齿","泄多血少"]),
 ("十分角之變，","九數各九之，此言十分未詳，或字誤。十分之義，角音之變也。",None,10,["角音之变"]),
 ("五分以候緩急，","五分之義，以候緩急也。",None,5,["缓急"]),
 ("六分不足，","六分以候不足。",None,6,["不足"]),
 ("三分寒關節，","三分以候寒關節也。",None,3,["寒关节"]),
 ("人九分四時節人寒溫燥濕，","人第九之分，以候四時節，寒溫燥濕也。","人",9,["四时节","寒","温","燥","湿"]),
 ("四時一應之，以候相反一，","四時一分，以候相反。","四时",1,["相反"]),
 ("四方各作解。","四時一分，以候四方作解。","四时",1,["四方作解"]),
)
TREATISE="https://jicheng.tw/tcm/book/黃帝內經太素/index.html"
CHAPTER="卷第十九·设方·知针石"
CAUTION="此之九數，一一各有九分，取之作解，多少不等，或取一，或取二三四等，章句難分，但指句而已也。"


def entries():
    for text,note,*_ in YANG:
        for q,layer in [(text,"原文"),(note,"杨注")]:
            yield dict(scope="fragment",archive="黃帝內經太素",title="黄帝内经太素",section=CHAPTER,
                       quote=q,url=TREATISE,reading=layer)
    yield dict(scope="fragment",archive="黃帝內經太素",title="黄帝内经太素",section=CHAPTER,
               quote=CAUTION,url=TREATISE,reading="杨注对解释范围的限定")


def interpret(items):
    ys=[]
    for j,(text,note,domain,n,targets) in enumerate(YANG,17):
        key=f"SW50.34@{j}"
        item=items[key]
        require(item["mode"]=="待考" and len(targets)>0, key)
        ys.append(dict(id=key,context=domain,number=n,targets=targets,
                       operator="correspondence" if j==17 else "observe",
                       source=text,commentary=note,scope="hypothesis"))
    require(len(ys)==16 and items["SW50.34@26"]["quote"]=="十分角之變" and
            [s["id"] for s in ys if s["number"] and s["number"]>9]==["SW50.34@26"],
            "九分与十分")
    trials=[]
    # “十”确是底本中数词。必须是组内序位，属于额外试设。
    for per_group,ordinal in product((False,True),repeat=2):
        trials.append(dict(limit_nine=per_group,ten_is_slot=ordinal,
                witness=None if per_group and ordinal else dict(value=10 if ordinal else None,printed_number=10),
                compatible=not (per_group and ordinal)))
    return dict(reading="SWA.1079",treatise=TREATISE,chapter=CHAPTER,commentary_limit=CAUTION,
        projections=ys,alignment=dict(one_more="毋澤也",one_less=["節","人"],inserted="四時節"),
        trials=trials,basis="十分保留十字。只在同一九分中解释为第十个序位时有冲突。"
                          "未定的上位组和数词功能仍空缺，不据试算改字。")
