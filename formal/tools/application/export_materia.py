"""导出本草主体、原分项及配伍原文。药位和制本另从共用制本表取。"""
import argparse
import gzip
import json
import re
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'formal/tools'))
from application.materia import Materia, wu_roles
from lookup import read_document


def build():
    doc = read_document()
    m = Materia(doc)
    entries = {}
    for n, raw in m.raw.items():
        loc = m.entries[n]['药文']
        entries[n] = dict(title=raw['title'], title_text=m.entries[n]['药名']['text'],
                          line=loc['line'], chapter=loc['chapter'], text=loc['text'],
                          directory=m.directory[n], endnotes=m.endnotes[n],
                          readings=[m.readings[c] for c in loc['readings']])
    subjects = []
    for key, items in m.fields.items():
        n, scope, bearer = key
        refs = [i['id'] for i, _ in items]
        other = []
        if scope == 'main':
            other = [m.directory[n], *(i['id'] for i in m.entries[n]['药名']['items'])]
        elif n != 216:
            other = [m.declarations[n, scope, items[0][1]['args']['dependent']]]
        subjects.append(dict(key=key, names=sorted(m.search_names[key] | {bearer}),
                             refs=refs, titles=other))
    locations, items = {}, {}
    for ref, (loc, item, cite) in m.sources.items():
        locations[loc['key']] = [loc['text'], loc['readings']]
        source = m.evidence(ref)
        # 正反语气由查询端依照 formal.args.positive 解释。
        source['object'] = item['object']
        items[ref] = source
    lean = (ROOT/'formal/MedicalHarness/Unified/Materia.lean').read_text(encoding='utf8')
    external = {}
    for key, title in [('jade','海藻玉壶汤'), ('firm','通气散坚丸'), ('amber','琥珀黑龙丹')]:
        external[title] = json.loads(re.search(r'^def '+key+r' := (\[[^\]]*\])', lean, re.M)[1])
    return dict(subjects=subjects, entries=entries, items=items, locations=locations,
                findings=[r['occurrences'][0]['finding'] for r in m.recipes],
                process_refs=sorted(doc['global']['objects']['index']['process']['sources']),
                external=external)


def rules():
    from application import materia as m
    def claim(material,effect,extra,refs,scope,blocks=()):
        return dict(members=material,effect=effect,extra=extra,refs=refs,scope=scope,blocks=blocks)
    def group(guards,refs,rows,any_of=(),exceptions=(),role_blocks=None):
        return dict(required=guards,refs=refs,rows=rows,any_of=any_of,exceptions=exceptions,
                    role_blocks=role_blocks or {})
    post='银翘散方后，另给该阶段仍属本方范围的前提。用量与同时加减另审。'
    extra = [
        claim(['藿香','郁金'],'护膻中',['胸膈闷'],['WB01A.19@15','WB01A.19@16'],post),
        claim(['杏仁'],'利肺气',['咳'],['WB01A.19@21'],post),
        claim(['细生地','麦冬'],'保津液',['二三日','病犹在肺','热渐入里'],['WB01A.19@22'],post),
        claim(['知母','黄芩','栀子','麦冬','细生地'],'合化阴气',['再不解或小便短','承接麦地'],
              ['WB01A.19@23','WB01A.19@24'],post,[['初起去黄芩',['初起'],'WB01A.20@80']])]
    for name,i in [('连翘',1),('苦桔梗',5),('薄荷',7),('竹叶',9),('生甘草',11),('淡豆豉',15)]:
        extra.append(claim([name],None,[],[f'WB01A.18@{i}'],'主列有此药位，本方论未单列其作用。衄去豆豉与淡豆豉的对应另核。'))
    base=[f'WB01A.12@{i}' for i in range(4,8)]
    guards=['自利','腹满','小便清长','脉濡而小']
    organ=[]
    for i,name in enumerate(['人参','甘草','茯苓','厚朴'],4):
        ref=f'WB02K.44@{i}'
        organ.append(claim([name],'甘守' if i<6 else '通运',[],[] if i<6 else [ref],
                           '中焦九十四条，从附子理中汤到加减附子理中汤，仅问此处去加。',
                           [['本条去甘守',guards,ref]] if i<6 else []))
    methods={
        m.WARM:group(['太阴','初起','恶风寒'],base+['WB01A.12@1','WB01A.13@22','WB01A.13@23','WB01A.13@4'],[],m.INCLUDED,m.EXCEPT),
        m.COOL:group(['太阴','但热','不恶寒','渴'],base+['WB01A.12@2','WB01A.12@3'],extra,m.INCLUDED,m.EXCEPT,
                     {'WB01A.20@84':[['衄去芥穗',['衄'],'WB01A.19@19']]}),
        m.WHITE:group(['虚热'],[],[claim(['白芍'],'收阴',[],['WB05B.8@8'],'《产后不可用白芍辨》吴氏取舍',
                                        [['虚寒不可用',['虚寒'],'WB05B.8@5']])]),
        m.ORGAN:group(guards,[f'WB02K.43@{i}' for i in range(5,9)]+[f'WB02K.44@{i}' for i in range(1,4)],organ)}
    return dict(methods=methods,quality={'治热':['热',['寒'],['微寒','小寒'],'BC000.13@2'],
                                         '治寒':['寒',['热'],['大热'],'BC000.13@1']},
        fields=dict(effect='功效',indication='主治',nature='性',flavor='味',toxicity='毒性',
                    habitat='产地与环境',procedure='制法与用法',pairing_text='配伍',aliases='别名'),
        negative='无毒',main='main',member='member',annotations=['禁忌','异读','采期'],adjacent=['JG12A.25@15'],
        pairing=dict(inputs=['有毒','宜制'],kinds=[f'BC000.8@{i}' for i in range(15,22)],
                     rules=[f'BC000.8@{i}' for i in range(24,34)],listed=['单行']),
        screening=dict(left=m.LEFT,right=m.RIGHT,relation='相反',
            evidence='《本草经集注》序录下甘草条与《本草备要》草部甘草条',
            quote='反甘遂、大戟、芫花、海藻。',prohibition='BC000.8@27',
            status='同列待核，部位、制法、剂量及禁令适用性未定',note='须另据后出本草核对药对'),
        pairing_trial=dict(primary=221,omit='甘草',require=['甘草','海藻'],terms={'甘草節':'甘草节'},
             scope='三书524处制本主列，另取《外科正宗》卷二瘿瘤论三方。',
             limit='相反据两部后出本草。八项同取为强读法，任撤一项有相容见证。不从同列推安全。',
             permit=['方证俱全','方文作最终许可'],prohibit=['同剂主列','相反明文','勿用作最终禁止','左端承接','右端承接'],
             conflict='许可禁止相斥'))


def composition():
    from application import combination as c
    ids=lambda key,*nums:[f'{key}@{i}' for i in nums]
    groups=[dict(goal=goal,refs=ids('WB01G.10',*nums),transfer=False)
            for goal,nums in zip(c.GOALS,[(2,3),(4,),(5,6),(7,),(8,)])]
    groups.insert(4,dict(goal='宣肺气',refs=['WB01B.8@21'],transfer=True))
    return dict(base='WB01B.36',members=ids('WB01B.36',1,2,3,4,5),replacement='WB01B.36@6',
        position=5,method='WB01G.10@1',branches=ids('WB01G.7',2,4),
        evidence=ids('WB01G.7',2,4,5)+['WB01G.8@7','WB01G.9@1','WB01G.10@1'],
        groups=groups,member='member',heat=c.HEAT,open=c.OPEN,binary=c.YES_NO,
        heat_miss='均不合',fields=['寒热支','舌干','口渴','不甚喜凉'],
        display=['寒热','舌干','口渴','不甚喜凉','第五位','甘草相反同列待核','最近同一第五位的原方或单支','桑叶转用'],
        preparation='WB01B.37@1',routes={'是':['WB01B.37@3',c.WARM],'否':['WB01B.37@2',c.COLD]},
        review=None,missing='本段未载',notice='疟病同诊，第五十一条。',
        references={'桑叶':'WB01B.8@21','原方煮取':'WB01B.7@2','柴胡':'WB02J.47@6'},
        remarks={'柴胡处理':'原主方和病因不同，未转入'},
        cautions=[('杏仁','BC305.4@4','杏核仁明记有毒，杏仁与该条的基原及制品对应待定'),
                  ('桑叶','BC181.10@13','桑根白皮另记叶的功效，主药毒性不转给叶'),
                  ('竹叶','BC181.4@12','止渴见于根，不转给竹叶')],
        gaps=['绝对量、比例、服次、累计量和复察','现代药物身份、相互作用及个体风险'],
        extra_gap='加药制法与原服法能否相合',transfer_gap='桑叶跨方作用、同制同量及共用条件',
        counter=dict(target=['栀子','生姜','枳实'],steps=ids('SH06B.64',*range(3,9)),condition='SH06B.55@7',
                     result='SH06B.64@9',guards=['同次','已进一服','得吐']))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    for name, data in [('materia.json.gz',build()), ('materia.roles.json',wu_roles()),
                       ('materia.rules.json',rules()),('materia.composition.json',composition())]:
        path = ROOT / 'solver' / 'data' / name
        encoded = (json.dumps(data,ensure_ascii=False,indent=None if name.endswith('.gz') else 2,separators=(',',':'))+'\n').encode()
        if not args.check:
            path.write_bytes(gzip.compress(encoded,mtime=0) if name.endswith('.gz') else encoded)
        raw = gzip.decompress(path.read_bytes()) if name.endswith('.gz') else path.read_bytes()
        if encoded != raw:
            raise ValueError(f'{name} 和原分项不符')
        print(name, path.stat().st_size)


if __name__ == '__main__':
    main()
