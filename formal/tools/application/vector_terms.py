"""教材原列和三书主列中的药名。把可单向借用的本草主体与仍需核实者分列。"""
import argparse
import gzip
import json
from collections import Counter, defaultdict
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'formal/tools'))
from application.materia import Materia
from application.versions import slot_table
from lookup import read_document
from global_ledger import require

OUT=ROOT/'solver/data/vector_terms.json'
ARCHIVE=ROOT/'formal/.lake/tmp/library'
TEXTBOOK=ROOT/'formal/application/modern_textbook.json'
# 外证短句保留电子本字形和标点。行号按本地中医笈成纯文本副本。
EXTERNAL={
    'dan_short':('本草思辨錄','牡丹',125,'本經除症堅瘀血留舍腸胃。蓋丹皮非腸胃藥，而腸胃有症堅瘀血留舍則治之，義至精而至確也。'),
    'dan_name':('本草求真','丹皮',1011,'丹皮\n（芳草）瀉腎血分實熱治無汗骨蒸\n牡丹皮（專入心腎肝）。'),
    'tian':('本草述鉤元','天门冬',1413,'天門冬\n即天棘根也。麥須曰門。麥冬根似麥而有須。其葉如韭。凌冬不凋。故名天冬。'),
    'yi':('本草述鉤元','薏苡仁',1712,'薏仁健脾。不如二術之燥以除濕。'),
    'wu':('本草述鉤元','吴茱萸',2037,'〔論〕　吳萸震坤合見。其色青綠。木皮亦綠。是木為土用者也。'),
    'squid':('本草述鉤元','乌贼鱼骨',2828,'〔論〕　烏賊骨既治女子赤白漏下經汁。及血崩唾血下血矣。'),
    'sang':('本草蒙筌','桑根白皮',617,'皮取近木洗淨，留白去青片用。'),
    'sang_name':('本草蒙筌','桑根白皮',617,'（羅謙甫曰：桑白皮瀉肺，是瀉肺中火邪，非瀉肺氣也，'),
    'names':('本草品彙精要','凡例',105,'假蘇為荊芥薯蕷為山藥之類悉改世所通稱之名'),
    'divide':('本草品彙精要','凡例',106,'一有種同而用異者如姜石之有麥飯石獨活之與羌活枸杞之與地骨樗木之與椿木葉胡麻之與巨勝木香之有青木香栝蔞根之與栝蔞實術之有蒼白芍藥之有赤白'),
    'shu':('本草品彙精要','苍术',729,'本草但言術而不分蒼白其蒼朮別有雄壯之氣以其經泔浸火炒故能出汗與白朮止汗特異用者不可以此代彼'),
    'gui':('本草彙言','桂条引李濒湖',3325,'枝皮為桂枝，干皮之薄者為桂皮，厚者為肉桂，為桂心。'),
    'xiong':('本草彙言','芎䓖',756,'李時珍先生曰：芎藭，蘼蕪根也。此藥上行，專治頭腦諸疾，故名芎藭。出川中者為勝，出胡戎者曰北芎，關中者為西芎，蜀中者為川芎，天台者為臺芎，江右者為撫芎，皆因地而名也。'),
    'mai':('本草思辨錄','麦门冬',164,'麥門冬\n麥冬形象，合之本經主治，自是胃家正藥。'),
    'flower':('本草彙言','天花粉',2656,'天花粉\n（即栝樓根。）'),
    'root':('本草思辨錄','栝蒌根、栝蒌实',206,'栝蔞根、栝蔞實\n即天花粉與栝蔞'),
    'rou':('本草品彙精要','桃核仁',3132,'【制】（雷公云）凡使須擇去皮用白朮烏豆二味和桃仁於垍堝子中煮一伏時後漉出'),
    'xing':('本草品彙精要','杏核仁',3135,'去皮膜及尖擘作兩片用白火石並烏豆杏仁三件於鍋子中下東流水煮從巳至午'),
    'dan':('本草品彙精要','牡丹',2081,'八月取【收】陰乾【用】根皮【質】類地骨皮而堅赤'),
    'yinchen':('本草彙言','茵陈蒿',1199,'茵陳蒿\n味苦、辛，氣寒，無毒，陰中微陽，入足太陽、陽明、太陰經。\n陶隱居曰：茵陳，生太山及丘陵坡岸上，今在處皆有，不及太山者佳。冬初莖枯，至初春又生，故名茵陳。'),
    'cinnabar':('本草品彙精要','丹砂',181,'【名】云丹砂　馬齒砂　豆砂　末砂　土砂　石砂　硃砂'),
    'bean':('金匱玉函要略輯義','薯蓣丸方',676,'豆黃卷（各十分。千金作大豆黃卷）'),
    'bookworm':('金匱玉函要略輯義','滑石白鱼散方',1586,'白魚。恐非魚中之白魚。爾雅。蟫。白魚。本經云。衣魚。一名白魚。'),
    'fish':('金匱玉函要略輯義','滑石白鱼散方',1586,'沈云。白魚鯗。諸注並仍之。不可從。'),
    'orange':('本草品彙精要','橘',3034,'謂之橘皮醫家所用陳皮即經久者是也'),
    'jujube':('本草述鉤元','酸枣仁',2404,'酸棗仁\n本經用實。今皆用仁。'),
    'worm':('本草述鉤元','白颈蚯蚓',2708,'白頸蚯蚓\n一名地龍。入藥用白頸。是其老者。'),
    'tong':('本草品彙精要','通草',1045,'本經以木通主療注之故致名質難辨考諸湯液本草通草木通自是二種'),
    'bark':('本草品彙精要','栀子',1946,'房七稜至九稜者為山梔子甚佳其大而長者但可染色不堪入藥'),
    'ginger':('本草思辨錄','生姜',292,'生薑是老薑所生之子姜，乾薑則老薑造成者。'),
    'tianma':('本草品彙精要','赤箭',827,'【苗】（圖經曰）赤箭天麻苗也'),
    'maRoot':('本草品彙精要','天麻',1193,'【用】根白而明淨者為好'),
}


def sources(m,refs,archives):
    out={}
    texts={}
    if archives:
        urls=dict(t.split('\t') for t in (ARCHIVE/'sources.tsv').read_text().splitlines())
    for k in sorted(refs):
        if k in EXTERNAL:
            book,section,line,quote=EXTERNAL[k]
            url='https://jicheng.tw/tcm/book/'+book+'/index.html'
            if archives:
                if book not in texts:
                    texts[book]=(ARCHIVE/(book+'.txt')).read_text(encoding='utf8').splitlines()
                require(urls[book]==url and quote in '\n'.join(texts[book][line-1:line+quote.count('\n')]),k)
            out[k]=dict(book=book,chapter=section,line=line,quote=quote,url=url)
        else:
            loc,item,_=m.sources[k]
            require(loc['text'][item['start']:item['end']]==item['quote'],k)
            out[k]={x:loc[x] for x in ('book','chapter','clause','line')}
            out[k].update(quote=item['quote'],relation=item['relation'],subject=item['subject'],
                          object=item['object'],mode=item['mode'])
    return out


def build(archives=False):
    doc=read_document()
    m=Materia(doc)
    textbook=json.loads(TEXTBOOK.read_text(encoding='utf8'))
    modern=[row['members'] for row in textbook['rows']]
    versions=slot_table(doc)
    ancient=[[s['material'] for s in row if s['role']=='member'] for row in versions]
    require(len(modern)==200 and len(ancient)==524,'原列分母')
    require([[s[0][0] for s in slots if s[0][1]=='member'] for _,slots in m.forms]==ancient,
            '两个药位入口不一致')
    bean=[r['occurrences'][0]['locations'][1]
          for r,row in zip(doc['global']['recipes'],ancient) for name in row if name=='豆黄卷']
    require(bean==['JG06.34'] and not any('豆黄卷' in row for row in modern),'豆黄卷已超出所对方文')
    all_names={s for row in modern+ancient for s in row if s}
    candidates=defaultdict(list)
    for k in m.fields:candidates[k[2]].append(k)
    exact={x:keys[0] for x,keys in candidates.items() if len(keys)==1 and x in all_names}
    left=all_names-set(exact)
    links={}
    uncertain={}
    def register(name,key,kind,why,*refs):
        require(name in left and name not in links and key in m.fields,(name,key))
        require(any(ref in m.by_ref and key in m.by_ref[ref] for ref in refs),('主体无据',name))
        links[name]=dict(key=list(key),kind=kind,why=why,refs=list(refs))
    def main(name,n,kind,why,*refs):
        key=m.main[n]
        original=m.fields[key][0][0]['id']
        register(name,key,kind,why,original,*refs)
    for name,n in [('橘皮',79),('玉竹',11),('青蒿',249),('鹿角胶',113),('乌扇',253),('狼牙',267)]:
        key=m.main[n]
        ref,=[i['id'] for i,f in m.fields[key] if f['relation']=='别名' and f['object'][1]==name]
        main(name,n,'条内别名','本条明列此别名，只对照本条所指主体。',ref)
    main('苁蓉',44,'题文对读','条题蓯蓉，正文肉蓯蓉。淡苁蓉的处理未并入。','BC031.27@1')
    register('生姜',(121,'state','干姜的生者'),'同条生者','取生者的辛、微温，不取干姜主条的温、毒性和其他功效。',
             'BC121.3@13','BC121.3@15','BC121.3@16','ginger')
    register('桑叶',(185,'part','桑根白皮的叶'),'同条附位','只取本条另记的叶。没有沿用根皮的味、性和毒性。',
             'BC181.10@12','BC181.10@13','BC181.10@14')
    main('山药',18,'外书对名','《本草品汇精要》凡例明改薯蓣为山药。','names')
    main('荆芥',307,'外书对名','凡例明改假苏为荆芥。专称荆芥穗不在此项。','names')
    main('麦冬',14,'同条简称','《本草思辨录》题麦门冬，正文以麦冬指本经所载。不接连心麦冬与麦冬汁。','mai')
    main('茵陈',58,'同条简称','《本草汇言》题茵陈蒿，附释茵陈得名。不推广到绵茵陈和茵陈末。','yinchen')
    main('天花粉',124,'外书对名','《本草汇言》在天花粉条明称栝楼根。该书自述性味不替换本经。','flower')
    main('栝蒌根',124,'同部异写','两书以栝楼根、栝蒌根对应天花粉。根与实分读。','root','flower')
    main('杏仁',306,'同条简称','《本草品汇精要》杏核仁条的制法称杏仁。只对核仁名，不指定苦甜和制法。','xing')
    main('桃仁',305,'同条简称','桃核仁条的制法明称桃仁。桃花、桃毛等附位各自保留。','rou')
    main('牡丹皮',161,'外书指部位','《本草品汇精要》牡丹条用根皮。取其部位解释，未把花与皮相通。','dan')
    main('川芎',126,'产地名向上查','《本草汇言》芎藭条明列蜀中者为川芎。单向查原名，不反推产地一致。','xiong')
    main('硃砂',90,'外书对名','只按丹砂条列出的硃砂名称对读。','cinnabar')
    main('朱砂',90,'外书对名','朱为硃的简体写法，限朱砂全称，丹砂条的名称栏明列硃砂。','cinnabar')
    main('丹皮',161,'同条简称','丹皮条正文称牡丹皮，牡丹条另明用根皮。','dan_short','dan_name','dan')
    main('天冬',4,'同条简称','限天门冬题下所释天冬，不以门冬二字同指二冬。','tian')
    main('薏仁',19,'同条简称','薏苡仁条用薏仁作简称，薏苡或根不随之转入。','yi')
    main('吴萸',184,'同条简称','吴茱萸条论述自称吴萸。','wu')
    main('乌贼骨',236,'同条简称','乌贼鱼骨条论述明指骨。','squid')
    main('桑白皮',185,'同条简称','桑根白皮条释留白去青，同条引罗氏作桑白皮。不取叶。','sang','sang_name')
    main('豆黄卷',309,'方文异读','范围内仅薯蓣丸一处。按《金匮玉函要略辑义》所记千金本同位对读，不移给生大豆。','bean')

    def hold(names,why,*refs):
        for name in names.split():
            require(name in left and name not in links and name not in uncertain,name)
            uncertain[name]=dict(why=why,refs=list(refs))
    hold('白术 苍术 赤术 于术 茅术 茅苍术 生茅术 生白术 生于白术 炒白术','本经只题术。后书分苍白及其制法，不能判定无别。','BC001.15@1','shu','divide')
    hold('赤芍 白芍 赤芍药 白芍药 生白芍 炒白芍','芍药未分赤白，不据总名认作同一制品。','BC121.21@1','divide')
    hold('羌活','本经羗活虽见于独活别名，后书将独活、羌活分列。','BC011.10@2','divide')
    hold('桂枝 桂枝木 粗桂枝 肉桂 桂心 官桂','本经有牡桂、菌桂。后书另辨枝皮和干皮，不能择一。','BC064.2@1','BC064.4@1','gui')
    hold('木通 白通草 川通草','古今通草、木通名实互移，现名不足以定本条。','BC121.19@1','tong')
    hold('酸枣仁','果实和仁有明确分用记录。','BC064.18@1','jujube')
    hold('陈皮 广皮 青皮 青橘皮 橘红 桔红 桔皮','橘皮以外另有陈久、成熟度、部位或名称待核，不能去掉限定。','BC079.2@2','orange')
    hold('地黄 生地黄 熟地 熟地黄 熟干地黄 生地 细生地 炒生地 生地黄汁','生者另有附项。鲜、干、生、熟与汁不能混同，生者一项也未另给性味。','BC001.13@1','BC001.13@15','BC001.13@16')
    hold('白鱼','滑石白鱼散有衣鱼与鱼鲞两读，不把本草别名强作唯一解释。','BC346.24@2','bookworm','fish')
    hold('天麻','赤箭取茎，天麻另取根。','tianma','maRoot')
    hold('地龙','后书虽有地龙名，尚须白颈限定。','BC346.2@1','worm')
    hold('山栀 山栀子 肥栀子 黑山栀 栀皮 黑栀皮','选材、部位及处理有别。不能删去限定一概并到栀子。','BC181.2@1','bark')
    hold('黄芪 生黄芪 炙黄耆','本条题黄耆。未取得黄芪与本条同物同制的明文，生、炙另核。','BC161.18@1')
    hold('黄柏 黄檗 生黄柏','本条为蘗木，题下柏字不能证明木、皮及制品相同。','BC181.6@1')
    hold('炮姜 炮干姜 干姜炭 生姜汁 生姜皮 姜汁 姜炭 煨姜 淡干姜','姜的状态、汁、皮、制法各异，未接干姜及生者。','BC121.3@1','BC121.3@13','ginger')

    hold('乌梅 乌梅肉','本条只题梅实，乌梅的制法和乌梅肉的部位另核。','BC201.14@1')
    hold('炙甘草 炙草 生甘草 甘草梢 甘草节','生炙、部位及简称分别保留，未用整味记录补齐。','BC001.11@1')
    hold('苦杏仁 杏仁粉','苦味品种或制粉有额外限定，不随杏仁对名。','BC305.4@1','xing')
    hold('生石膏','本草只写石膏，未由缺制法推定生用。','BC216.4@1')
    hold('生附子 熟附子 大附子 炮附子 制附子','选材、生熟和制法有别。','BC241.3@1')
    hold('桑东南根白皮 冬桑叶 霜桑叶','根皮、部位、采时或限定名另查，不沿桑叶转用。','BC181.10@1','BC181.10@12')
    hold('花粉 栝蒌 栝蒌实 瓜蒌仁 栝蒌皮','不能由花粉省称、果实、仁或皮推为栝楼根。','BC121.9@1','root','divide')
    hold('黄莲','不依据近音或疑似讹字改作黄连。','BC161.20@1')
    hold('犀角（水牛角）','括注有不同对象，不能只取括号前药名。')
    hold('赤茯苓','保留赤白限定，不自动转入茯苓。','BC064.14@1')
    hold('茯神 茯苓皮 茯苓块 赤苓 赤苓块 云茯苓','部位、规格、选材或处理仍需证据。','BC064.14@1')
    hold('鸡内金','第115条附位有丹雄鸡限定，所指未定。','BC111.10@22')
    for x in sorted(left-links.keys()-uncertain.keys()):
        uncertain[x]=dict(why='未核得能唯一指向同一主体和部位的书证。',refs=[])
    source=sources(m,{ref for row in [*links.values(),*uncertain.values()] for ref in row['refs']},archives)
    require(set(links)|set(uncertain)==left and not set(links)&set(uncertain),'未决分组')
    require(all(len(v)==1 for v in candidates.values()),'主体显示名不唯一')

    def coverage(rows):
        counts=Counter(x for row in rows for x in row)
        names=set(counts)-{''}
        stats=dict(rows=len(rows),slots=sum(counts.values()),empty=counts[''],names=len(names))
        for mode in ('exact','linked'):
            lookup={**exact,**({name:tuple(v['key']) for name,v in links.items()} if mode=='linked' else {})}
            keys={x:lookup[x] for x in names if x in lookup}
            matched=Counter({x:counts[x] for x in keys})
            by_scope=Counter()
            for x,n in matched.items():by_scope[keys[x][1]]+=n
            complete=sum(all(x in keys for x in row) for row in rows)
            nonempty=sum(any(x in keys for x in row) for row in rows)
            stats[mode]=dict(names=len(keys),slots=sum(matched.values()),subjects=len(set(keys.values())),
                             scopes=by_scope,complete_rows=complete,any_rows=nonempty)
        return stats
    stats=dict(textbook=coverage(modern),versions=coverage(ancient),combined=coverage(modern+ancient))
    for name,row in links.items():
        row['occurrences']={k:sum(r.count(name) for r in rows) for k,rows in [('textbook',modern),('versions',ancient)]}
    return dict(links=links,uncertain=uncertain,sources=source,coverage=stats,
                textbook=dict(source=textbook['source'],license=textbook['license']))


def audit(table):
    """由运行期 446 主体表重读两种定位，复查单条撤回的影响。"""
    with gzip.open(ROOT/'solver/data/materia.json.gz','rt',encoding='utf8') as f:
        d=json.load(f)
    exact={s['key'][2]:s for s in d['subjects']}
    require(len(exact)==len(d['subjects'])==446,'运行主体不唯一')
    links=table['links']
    require(not (set(exact)&set(links)),'覆盖严格名')
    for name,row in links.items():
        subject=exact[row['key'][2]]
        require(subject['key']==row['key'],name)
        owned=set(subject['refs']+subject['titles'])
        require(owned.intersection(row['refs']),('引用不属该位',name))
        for key in row['refs']:
            if key in d['items']:
                require(d['items'][key]['quote']==table['sources'][key]['quote'],key)
    for name in ['桂枝','白术','苍术','白芍','赤芍','白鱼','炙甘草','生地黄','黄莲','木通','酸枣仁','天麻','黄芪']:
        require(name in table['uncertain'] and name not in links,name)
    for name,scope in [('桑叶','part'),('生姜','state')]:
        require(links[name]['key'][1]==scope,name)
    for label in ('textbook','versions'):
        stats=table['coverage'][label]
        require(stats['exact']['slots']+sum(r['occurrences'][label] for r in links.values())
                ==stats['linked']['slots'],label)
    require(table['coverage']['combined']['names']==sum(map(len,[links,table['uncertain']]))+
            table['coverage']['combined']['exact']['names'],'名称分组')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--write',action='store_true')
    p.add_argument('--archives',action='store_true',help='复查项目内外书电子本副本')
    args=p.parse_args()
    table=build(args.archives)
    if args.write:
        OUT.write_text(json.dumps(table,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    if args.check:
        require(json.loads(OUT.read_text(encoding='utf8'))==table,'运行词项与分项不符')
        audit(table)
    print(json.dumps(table['coverage'],ensure_ascii=False))
    print('对应名、待核名、引据',len(table['links']),len(table['uncertain']),len(table['sources']))


if __name__=='__main__':main()
