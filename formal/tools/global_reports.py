"""按正式验收读回的同一份数据生成总结果、反证定位和批次总账。"""
from collections import Counter,defaultdict
from outline import ROOT
from global_math import CONFIGS
from global_ledger import require
from global_accounting import status
from global_choices import ACTIVE
from global_queries import TITLES as BACKGROUNDS,labels
import global_literature
import global_view
import global_targets

DOC=ROOT/"docs"
NAMES={"SW":"素问","LS":"灵枢","NJ":"难经","SH":"伤寒论","JG":"金匮要略","WB":"温病条辨","BC":"神农本草经"}
URLS={"SW":"黄帝内经","LS":"黄帝内经","NJ":"难经","SH":"伤寒杂病论","JG":"伤寒杂病论","WB":"温病条辨","BC":"神农本草经"}


def _howmany(items):
    return items["length"] if isinstance(items,dict) else len(items)


def published(g):
    """从实发分项分别核对实质及非实质记录。未决量的证明不作为采纳。"""
    counts=defaultdict(Counter)
    for k,c in g["citations"].items():
        for n,cfg in enumerate(CONFIGS):
            if status(c,n) in ACTIVE and c["math"]=="bound":
                for group in ("total",k[:2],k.split(".")[0]):counts[group][cfg]+=1
    return counts


def batches(doc):
    g=doc["global"]
    counts=published(g)
    raw=defaultdict(list)
    for loc in doc["research"]["locations"]:raw[loc["batch"]].append(loc)
    names=list(g["ledger"]["batches"])
    columns=["批次","分书","起始底本行","终止底本行","非空行","原文分项","实质分项","有数学表达",
             "含未决量","部分表达","回查资料","去重式","有据联合实质送验"]
    for cfg in CONFIGS:
        columns.extend(g["configurations"][cfg]+s for s in ("应送","实送","直接涉及规则","原输入受阻"))
    columns+=["本批新增联合约束","累计约束","新增推导","新增冲突输入","未决分项","下一批"]
    lines=["\t".join(columns)]
    for n,b in enumerate(names):
        rows=raw[b]
        s=g["ledger"]["batches"][b]
        step=g["progress"][b]
        vals=[b,NAMES[b[:2]],rows[0]["line"],rows[-1]["line"],len(rows)]
        vals.extend(s[t] for t in ("source","substantive","mathematical","variable","partial","reference","formulae"))
        vals.append(counts[b]["joint"])
        for cfg in CONFIGS:
            v=s["profiles"][cfg]
            vals.extend(v[t] for t in ("required","submitted","laws","unreachable"))
        vals.extend(step[t] for t in ("added","total","inferences","new_inconsistent_inputs"))
        vals+= [",".join(k for k in g["ledger"]["unresolved"] if k.startswith(b+".")),
                 names[n+1] if n+1<len(names) else "全表重算"]
        require(len(columns)==len(vals) and s["source"]==sum(len(r["items"]) for r in rows) and
            s["mathematical"]+s["partial"]==s["substantive"] and
            all(z["required"]==z["submitted"] for z in s["profiles"].values()),b)
        lines.append("\t".join(map(str,vals)))
    require(len(lines)==214 and sum(len(v) for v in raw.values())==7504,"分批定位错位")
    return "\n".join(lines)+"\n"


def _documents(g):
    active=set(g["profiles"]["adopted"]["active"])
    lines=[]
    for code,name in NAMES.items():
        b=g["ledger"]["books"][code]
        local=g["local"][code]
        require(set(local["active"])<=active and not set(local["inconsistent_inputs"])&
            set(g["profiles"]["adopted"]["mandatory"].values()),"分书非空投影不成立 "+name)
        lines.append(f"| {name} | {b['source']:,} | {b['reference']:,} | {b['mathematical']:,} / {b['substantive']:,} | "
                     f"{b['variable']:,} | {b['profiles']['joint']['submitted']:,} | {local['reachable']:,} / {local['branches']:,} |")
    return "\n".join(lines)


def _profiles(g):
    lines=[]
    for k in CONFIGS:
        w=g["joint_witness"]["profiles"][k]
        p=g["profiles"][k]
        c=g["ledger"]["total"]["profiles"][k]
        result="有共同模型" if w["overall"]=="model" else "非空要求不相容"
        reach=f"{w['reachable']:,} / {p['branches']:,}" if w["reachable"] is not None else "整体无模型"
        lines.append(f"| {g['configurations'][k]} | {c['required']:,} / {c['submitted']:,} | {c['laws']:,} | "
                     f"{p['checked']:,} | {w['cases']:,} | {result} | {reach} |")
    return "\n".join(lines)


def _pulse(g):
    rows=[]
    for key,title in BACKGROUNDS.items():
        item=g["regions"]["experiments"][key]
        pf=item["proof"]
        shapes=g["relation_shapes"]["families"][key]["summary"]
        rows.append(f"| {title} | {pf['sat']} | {pf['unsat']} | {shapes['feasible']:,} | "
                    +" / ".join(labels(a["mask"]) for a in pf["conflicts"])+" |")
    return "\n".join(rows)


def _simple(g):
    values=[]
    for name,part in g["cross_topics"].items():
        doc=", ".join("`"+f+"`" for f in part["questions"])
        values.append(f"| [{name}](研究/{name}.md) | {doc} | {len(part['source_items'])} | "
             f"{len(part['direct'])} | {len(part['links'])} | {part['transfer']} {part['limit']} |")
    return "\n".join(values)


def _open_cases(g):
    from reports import case_anchor
    records=g["open_models"]["cases"]
    solutions=g["open_combinations"]["feasible"]
    out=[]
    for name,row in records.items():
        require(not row["identified"] and row["yes"]!=row["no"] and
            row["proof"] in g["signatures"],"未决案缺两侧见证 "+name)
        if name in solutions:
            a=solutions[name]
            require(row["yes"] in a and row["no"] in a,name)
            result=f"{len(a)} / {len(row['choices'])}"
        else:
            result="两例，未穷举"
        url=f"校读/{NAMES[name[:2]]}.md#{case_anchor(name)}"
        out.append(f"| [{name}]({url}) | {row['question']} | {result} | {len(row['items'])} |")
    return "\n".join(out)


def _scope_report(g):
    from global_queries import _trial_result
    tests=g["scope_trials"]
    use=g["subject_use"]
    recipes=g["carrier_tests"]["clinical_recipes"]
    c=g["citations"]
    parts=[]
    for k,row in c.items():
        arg=g["formulae"][row["formula"]]["args"]
        vals=arg.get("components")
        if vals and isinstance(vals[0],dict) and "material" in vals[0]:parts.append((k,vals))
    def marked(key):return _ids(c[key]["laws"])
    require(marked("JG07.36@1")==marked("JG07.59@4") and
        len(c["WB03F.4@32"]["laws"])==3 and all(
        c["WB02K.25@"+str(j)]["laws"]==c["WB02K.25@2"]["laws"] for j in (3,4)),
        "同一判断、类内列举或病程组成部分错接")
    plans=tests["alternatives"]
    require([x["assumptions"] for x in plans]==list(range(4)),"读法切换缺失")
    failed=[{x["input"] for x in p["bad"]} for p in plans]
    table=[]
    for i,spec in enumerate(plans[0]["cases"]):
        row=[p["cases"][i] for p in plans]
        require(all(x["name"]==spec["name"] and p["inputs"][x["input"]]==plans[0]["inputs"][spec["input"]]
                 for x,p in zip(row,plans)),"切换解释时临床输入不同")
        answers=[_trial_result(x,errors) for x,errors in zip(row,failed)]
        table.append("| "+spec["name"]+" | "+" | ".join(answers)+" |")
    counts=tests["counts"]
    direct=sum(not x["input_legal"] for x in tests["cases"])
    pol=g["polarities"]
    tokens=[row for item in pol["items"].values() for row in item["values"].values()]
    negative={x["input"]:x for x in tests["bad"]}
    conflict_rows=[]
    for x in tests["cases"]:
        if x["input"] not in negative:continue
        if x["input_legal"]:
            js=negative[x["input"]]["derivation"]
            route=" → ".join(str(j) for j in js)
            reason="联合推导"
        else:
            route="、".join(f"±{a}" for a in x["opposites"])
            reason="直接同给"
        conflict_rows.append(f"| {x['input']} | {x['name']} | {reason} | {route} |")
    def shared(n):
        return set(c[f"JG13.6@{n}"]["laws"])
    require(shared(1)==shared(2)==shared(3)|shared(4)|shared(5) and len(shared(1))==3,
            "五苓散前件未进入全部三处")
    return f"""### 换一个条件，怎样判定原结论是否还成立

[同诊对照](../formal/tools/global_scope_trials.py)在完整有据联合表上另检 {len(tests['cases'])} 个问题。每次先试原输入，再分别增加目标和明否，共有 {len(tests['inputs'])} 个去重试验输入。{counts['必然']} 个问题的后件必然，{counts['未定']} 个仍有两种补全。其余 {counts['冲突']} 个问题中，{direct} 个直接给了相反证据，{counts['冲突']-direct} 个须合用规则才冲突。它们是反例和正例的复验，不能当作全部病例的分布。

- [《伤寒论》第 149 条](../corpus/伤寒杂病论.txt#L646)的心下痛，不能替[《灵枢·禁服》](../corpus/黄帝内经.txt#L2603)的痛痹。心下不痛和痛痹也能同见。若在同处、同刻明确给出心下痛与不痛，仍判冲突。
- [《素问·热论》](../corpus/黄帝内经.txt#L663)的第二日是本段日次。去掉病日，该支失去依据。另给阳明受病时，[《伤寒论·伤寒例》](../corpus/伤寒杂病论.txt#L128)还有同一身热判断。该篇“當二三日發”另计发病预期，不能把两个候选日当实见。只给寸长或只给尺长都不足以从“尺寸俱長”启动此支。
- [《金匮要略》第 7.12 条](../corpus/伤寒杂病论.txt#L1908)与[所引《外台》](../corpus/伤寒杂病论.txt#L1934)的八候齐备时，共用肺痈诊断律 {marked("JG07.36@1")}。方本限定所述主治。仅凭方名不能反推肺痈，[《千金》苇茎汤附方](../corpus/伤寒杂病论.txt#L1937)另列四候也不补齐桔梗汤证。
- [《温病条辨》下焦论湿温](../corpus/温病条辨.txt#L1162)的“亦有外感，亦有內傷”在律 {marked("WB03F.4@32")} 保留总句及两个独立的类别判断。所列十五种变证逐项进入湿温的变证关系，不要求一名患者患齐十五证。上焦、下焦、中焦的三种比拟不推出病名相同。

共 {len(use['items'])} 个分项另核主体和条件用法，其中 {len(use['shared'])} 处同支的重复条件只要求一份证据。{len(recipes)} 个涉及本次诊察的方文分项同时绑定制本与受诊者，{sum(x=='dose_event' for x in recipes.values())} 项另有给药事件。{len(parts)} 个分项逐味或逐步骤标明 {sum(len(x) for _,x in parts)} 个成分或动作，含 {sum(len(x)>1 for _,x in parts)} 个多项合写。以[银翘马勃散](../corpus/温病条辨.txt#L306-L310)为例，咽不痛而喉阻甚的加味是滑石六钱、桔梗五钱、苇根五钱。腹不痛不能代咽不痛，末味的五钱也不能代滑石的六钱。

### 先查输入，再查规则

同一部位、同一次观察的明示肯否，用同一个原子的两面表示。先检查输入本身，再检查其余证据能否推出被明否的内容。见 [signed_observation_iff](../formal/MedicalHarness/SemanticAudit.lean) 和[分项裁读](../formal/tools/global_polarity.py)。按原词核过 {len(pol['reviews'])} 对候选，在 {len(pol['items'])} 个分项中登记 {len(tokens)} 个条件词位、{sum(len(x['positions']) for x in tokens)} 个带方向和配置的规则位置，另有 {len(pol['subjects'])} 个观察主语。不能从“不”“少”等字直接推断肯否。“少腹满”的“少”限定部位。

| 同诊试验列 | 给定或比较的内容 | 冲突所在 | 直接同给的原子或推导律号 |
| ---: | --- | --- | --- |
{chr(10).join(conflict_rows)}

表中的列号在 `naming.scope_trials.inputs` 读回。直接同给即已相反，即使另外还能推出宜禁相抵，也不计入合法输入的极小反证。[第 208 条](../corpus/伤寒杂病论.txt#L823)的“其熱不潮”否定本次潮热，保留本次有热。[第 209 条](../corpus/伤寒杂病论.txt#L831)的微硬按成注和《医宗金鉴》作同一便质上硬的一种，另列单向规则。仅给硬不足以补出微硬，初头硬、后必溏、后来复硬的时间也不可抹去。

### 由三条方证检查同一个观察的用途

[《金匮要略》第 13.4 条](../corpus/伤寒杂病论.txt#L2319)的“脈浮，小便不利，微熱消渴者”取同诊四候。旧分项 `JG13.6@1`、`@2` 共同提供三个条件位置，连同明给脉浮用于利小便、发汗、五苓散三支，分别是律 {marked('JG13.6@3')}、{marked('JG13.6@4')}、{marked('JG13.6@5')}。不能直接由脉浮推出其余三候。两法各自可查，方证不作已经给药。下条水入则吐另有前件，见[校读依据](校读/金匮要略.md#case-jg-2319-reading)。

[《伤寒论》第 71 条](../corpus/伤寒杂病论.txt#L406)律 {marked('SH06B.44@3')} 还须太阳病和发汗后。[《金匮要略》第 13.13 条](../corpus/伤寒杂病论.txt#L2352)律 {marked('JG13.30@1')} 取脉浮、发热、渴欲饮水、小便不利。原分项把前两项合在“脉浮发热者”中，现能分别撤证。三支及两法的同次输入均在完整联合表上核对，每次缺一候另查目标两侧。两书的方证语气由各自原分项保留，不从同名方推出用法同一。

### 两种禁下语句的适用范围

本表问同次决定是否**禁止下法**。直读沿用本次联合表。吴氏限首条的试验在[中焦第一条注](../corpus/温病条辨.txt#L444-L445)的脉浮以外，加上阳明温病、九候、三类排除和浮洪躁甚。脉数限久数有热的试验依《医宗金鉴》对[〈辨不可下病脉证并治〉](../corpus/伤寒杂病论.txt#L1398)的解释，给末段禁令和相应下后两果共同加上久数不止、有热。每列保持其余规则与共享参数不变。“排除”表示所给前提排除这一禁令，不能独立证明治疗有效。

| 同一输入 | 两句直读 | 吴氏限首条 | 脉数限久数有热 | 两限并用 |
| --- | --- | --- | --- | --- |
{chr(10).join(table)}

[第 257 条](../corpus/伤寒杂病论.txt#L946)按“雖”作让步，另需明确无表里证和发热七八日。脉浮、脉数分别明给，不能凭浮数合名补齐。腹中满痛一例另用[〈辨可下病脉证并治〉](../corpus/伤寒杂病论.txt#L1418)。[第 208 条](../corpus/伤寒杂病论.txt#L823)可以在阳明病、脉迟、汗出且不恶寒时补出腹满，腹痛仍需另证。后面三列只核所列输入，不能据此替换主配置或断定新的理论整体相容。"""


def paper(doc,checked,lit,targets):
    g=doc["global"]; total=g["ledger"]["total"]; main=total["profiles"]["joint"]
    w=g["joint_witness"]["profiles"]["joint"]; counts=g["registry"]["joint"]
    fields=g["program"]; number=g["clinical"]["profiles"]["joint"]["summary"]
    probe=g["sense_trials"]["profiles"]["strict"]["summary"]
    old=g["regions"]["comparisons"]["flat"]; now=g["regions"]["comparisons"]["direct"]
    ab=g["state_space"]["summary"]; horizon=g["temporal_domains"]["profiles"]["joint"]
    cov=g["families"]["ledger"]["joint"]
    all_minima=g["families"]["profiles"]["joint"]["summary"]
    carriers=g["carrier_tests"]
    rest=carriers["profiles"]["joint"]
    nonempty=w["nonempty"]
    anchors=g["source_overlap"]
    hyp=g["hypotheses"]["summary"]
    results=g["agreement"]["summary"]
    models=g["relation_shapes"]["families"]
    complete=sum(z["summary"]["total"] for z in models.values())
    positive=sum(z["summary"]["feasible"] for z in models.values())
    sec=g["source_spans"]
    supports=g["patient_projection"]["derivations"]["queries"]["三系同诊设例"]["counts"]
    require(w["overall"]=="model" and not w["all_inputs_extend"] and
       g["joint_witness"]["profiles"]["strict"]["overall"]=="incompatible" and
       not number["required_failures"] and not g["ledger"]["missing"] and not g["disputes"]["missing"],
       "总报告结论不再符合全表，请更新裁读")
    require(ab["三系同诊"]["status"][:4]==["必然"]*4 and
            ab["湿温未明"]["status"][1]=="未定" and len(number["combined"])==3 and
            all(not horizon[q] for q in ("unresolved","mandatory_cycles")),"共同模型或时间结果变化")
    require({tuple(fields["laws"][j][3]) for j in number["combined"]}==
        {("SH08D.3@1",),("WB06C.6@48",),("WB02B.19@1",)},"受阻原文集合变化")
    require(all(q["status"]=="有共同延拓" for q in g["agreement"]["cases"]
            if q["kind"] in ("classification","pulse")),"同诊结果变化")
    return f"""# 五部经典的共同状态与全局一致性

[交互试验](同一状态与脉象试验.html) · [逐组反证](冲突裁决与反例.md) · [213 批总账](全局分批验收.tsv) · [数据和证书](数学对象与证书.md) · [统一 JSON](../data/medical-harness.json)

**在有据联合的解释下，五部经典可以共用一套状态和规则，满足规定的全部非空要求。** 这份见证使用 {w['cases']:,} 个去重输入，回代 {g['profiles']['joint']['checked']:,} 条约束。它允许同一个人在仲景六经、吴氏三焦和《难经》的分类中同时得到不同判断。

还有两个需要分开的结论。**不能保证所有允许输入都能补全。** 例如同一病者既见脉浮又见咽喉干燥，若把“可”解为当次最终许可，且发汗所指相同，第 51 条和第 83 条会提出相斥的要求。**强制同名同义、常数同值等试验整体无解。** 这些结果约束的是明确写出的解释和输入，不能据此给古籍统计“错误率”。

## 一、什么在不同分类下保持不变

设状态为同一人的一次病程及其当次观察。记录可以不全。已见、明否、未记分别保存。每一套分类给出关系 `Cᵢ ⊆ 状态 × 该体系的标签`，不要求每个状态只有一个名称，也不要求能从名称恢复所有观察。病程、诊察点、按法、动作和判断的意义都对齐后，才比较两条判断是否能同立。

[同一状态的证明](../formal/MedicalHarness/Global/StateSpace.lean)给出一个可检验的准则。一个观察可以只用分类代码决定，当且仅当所有同代码状态对这项观察取值一致。各体系同步改名并同步改写对名称的引用，临床问题的答案不变。只知道某个方向的包含时，全称判断沿已证方向正常继承。

### 同一份资料，三套判断

下表是同诊试设。原典分别提供判据，未记载一个跨书的共同患者。

| 来源 | 给定条件 | 在本例中的判断 |
| --- | --- | --- |
| [《伤寒论》第 181 条](../corpus/伤寒杂病论.txt#L769) | 末段“不更衣，內實，大便難者”。另试同病程中先有亡津、胃燥 | 归阳明 |
| [《温病条辨》中焦篇第一条](../corpus/温病条辨.txt#L444) | 已在温病范围。面目俱赤、语声重浊、呼吸俱粗、大便闭、小便涩、苔老黄、但恶热、不恶寒、日晡加重。另明排暑温、湿温、温疟 | 当前传至中焦，阳明温病 |
| [《难经》十六难](../corpus/难经.txt#L103) | 另给假令得心脉。面赤、口干、喜笑、脐上有动气、按之牢若痛、烦心、心痛、掌中热而啘 | 该假例下受病归心，仍保留所得脉 |

从同次“面目俱赤”可取“面赤”。只给面赤，十六难的判断仍成立，而中焦这项归属未定。把脐上换成脐左，十六难的依据不足，前两项仍在。撤掉对湿温的明确排除也不够援用吴氏本条。另给“渴”和“不渴”，三组分类可以完全相同。这个反例否定了从整组标签恢复全部所见的要求。

第 181 条用末三候时，三项齐即能命名。另采同病程前情限定，只有三候而缺前情则未定。用《医宗金鉴》把三候分属三阳明，再用第 179 条各自条件作窄读，原合例仍不足以判该项。第 148、283 条的沉紧与沉细、无热限定也分别切换。三处共 {len(g['stage_trials']['runs'])} 组整表试验，不把不同读法拼成一个事实。

固定受诊者后，在普通外给域中不能凑齐十六难假例所需的四项正面证据。只在明确扩展的设例域内，三项归属共同成立有 {supports['极小充分']} 组包含极小充分输入。其中 {supports['含直接给定']} 组直接给过部分目标，{supports['由其余条件推得']} 组完全由其他条件推出。四项是喜笑、脐上有动气、脐上按之牢若痛、掌中热而啘。扩展域和普通输入域分别报告。

[共同延拓专题](建模复核/共同延拓.md)用基础规则表 R 单独核了 {results['classification']['有共同延拓']} 组分类组合与 {results['pulse']['有共同延拓']} 组同次按诊，均能共用一份解释。追加两书伤寒同指等条件后，{sum(results['aligned'].values())} 组有冲突。攻里两侧单独有模型而合并失败的有 {sum(results['attack'].values())} 组，另有 {sum(results['derived'].values())} 组中一侧已失败。这些是 `global.agreement` 预定的试验。专题另在含同书命名的完整表 T 中逐项查找同时用过两条攻里判断的反证，两种计数不能合并。症候是否在临床确能同见，仍须独立证据。

## 二、按分书、批次和配置对账

五份底本共有 7,504 个非空行。449 行供结构定位，其余 7,055 行连到 {total['source']:,} 个版本 3 分项。原有 55,052 项可按原语气回查，2,999 项只供定位。逐项核过实质内容后，分母改变。带理论内容的设问、引述和设例也有数学位置，是否采纳另由配置决定。

| 分书 | 原文分项 | 仅回查 | 数学表达 / 实质项 | 含未决量 | 联合实送分项 | 分书可达 / 原分支 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
{_documents(g)}
| 合计 | {total['source']:,} | {total['reference']:,} | {total['mathematical']:,} / {total['substantive']:,} | {total['variable']} | {main['submitted']:,} | 分书分母各自独立 |

数学表达覆盖指本地分项有可复核的有向关系、命题、定义、实例、参数或未决变量。共 {total['formulae']:,} 个去重式，含回查资料。实质项中 {g['registry']['expressions']:,} 个去重式有已绑定的解释。另 {total['variable']} 个分项用变量或部分函数保留缺文、未定部位、分组和数值。现有分项按此口径未留无表达的实质项。是否穷尽原句的其他解释，不能由这个比例决定。

有据联合实送 {main['submitted']:,} 个分项，其中 {counts['direct']:,} 项直接提供实质判断，{counts['premise']:,} 项提供组合前件，另 {main['submitted']-counts['direct']-counts['premise']:,} 项属非医学编排或记载。{counts['inactive']:,} 个已表达的实质分项没有作为本配置断言，另有 {counts['open']} 项未决。各项不采用的理由见 `citations.use` 与 `registry.inactive`。联合实送与全部实质项不能直接相除。

分书列按采用读法保留本书的对应及公共逻辑，检查每个最小前件。七套分书约束都是同一采用模型的子集，规定实例也在该模型中。各自有模型。分支受阻仍需单查。[分批总账](全局分批验收.tsv)逐批列出原文范围、分项、去重式、增量推导及未决项。“原输入受阻”按原前件计，补入同一受诊者的对照见第三节。同一约束可能有多处依据，各批直接涉及的规则数不能相加充当全表去重数。

| 配置 | 应验 / 实送分项 | 分项直接涉及约束 | 全部生效约束 | 去重共存输入 | 整体结果 | 同诊范围可达 / 原分支 |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
{_profiles(g)}

全部生效约束还包括共同参数、解释对应、承接、规范互斥和析取限制。本表按 `global.program.laws` 接上 `global.naming.laws` 之后的完整规则计算。{len(g['naming']['links'])} 个命名来源共用 {len(g['naming']['laws'])} 条后续推论。见证中同一套经量、五味关系、校读值、制本与药物属性适用于全部病例。{len(g['instantiation']['shared_atoms'])} 个需跨列对照的原子单独核验。治疗时间、部位、先后与其他条件按本次绑定分别取值。{len(g['option_models']['joint']['any'])} 个正面析取需有可取成员，不能把“或”展开成每项必然。

非空要求先于求解给出。每个指定实例取完整的有号前件。单项主体也有规定列。另给《难经》五类和吴氏九类共 {len(nonempty['classes'])} 个分类输入，先渴后呕、先呕后渴两种病程，以及两方各自的给药事件。对象表核 {nonempty['materia_medica']} 条主药、{nonempty['prescriptions']} 处制本和 {nonempty['years']} 个岁次。具体列重合时只计一次，不能把这些分项数直接相加。普通输入若另给未经记载的共现，须单独检查。

例如[《温病条辨》上焦篇第四十三条](../corpus/温病条辨.txt#L296)先取同一次的七组所见，命名为湿温，再按第一条归入吴氏温病，因而能检验同一状态上的一般汗禁。只给标签则不能反推出这七组所见。引述与本次判断的区别也能在[《金匮要略》第 16.10 条](../corpus/伤寒杂病论.txt#L2550)直接检查。第 {g['reported_case']['joint']['column']} 号输入同列保留腹诊不满、病人言满和本例瘀血判断。互换报告与实测会改变推断。

## 三、三处受阻各是什么问题

全表原分支先逐一验原输入，再对含人实参的 {number['branches']:,} 个分支、{number['columns']:,} 份不同前件，补同一受诊者重新验算。原先需共存的 {number['required']:,} 个相关输入全部通过。受诊不能单独推出当时患病。[持脉而欠者](../corpus/伤寒杂病论.txt#L71)可以得到“無病也”，不据此触发[病者的饮食限制](../corpus/伤寒杂病论.txt#L3238)。

对原先只以实体为变量的分项，另核实际论域。{len(carriers['slots'])} 处按证据分别绑定到发作、病程和处置，原量词不随绑定改变。对同诊范围之外的 {len(rest['columns']):,} 份实体前件，另行试加受诊者标志，新增受阻 {len(rest['added'])} 列。这个试验不把著述、岁运或单纯类目认成病历。

1. **猪苓汤的一个除外分支。** [第 223、224 条](../corpus/伤寒杂病论.txt#L859-L864)对读，除外的是“汗出多且渴”。明确排掉其中任意一项就能排除此合取。但本支自己已给渴欲饮水，故另给不渴会冲突。明确排掉汗出多的那一支仍有见证。不能据此说整条不可用。
2. **“最喜發汗”是否给出每次处置的最终建议。** [卷一暑温第二十五条注](../corpus/温病条辨.txt#L224)和[卷六兼风自汗](../corpus/温病条辨.txt#L1580)合给，采用错简校读 `WBBEnd.displaced`，把“最喜”作全称最终建议时受阻。一般指征与最后决定分层后此支可以出现。正文与校读均保留。
3. **温病下后无汗脉浮的同人试验。** [中焦篇第十三条](../corpus/温病条辨.txt#L497-L498)给齐时，再按同一人、同一次、同一种主动发汗合用[第 51 条](../corpus/伤寒杂病论.txt#L339)与[温病忌汗](../corpus/温病条辨.txt#L105)，即可得到许可与禁止。下后、无汗与银翘汤都不是这组直接反证的必要项。单加“无汗”也不能消除它。若把许可改读为一般指征，还须分别问宜麻黄汤、宜银翘汤是否必然许可同一种被禁方法。无这些桥接时有模型，一旦单独加入任一桥接，仍可失败。

第三处在未绑定通用受诊者时不会暴露。该处新增的全表对照以直读、只补无汗、方有执、《医宗金鉴》、《伤寒来苏集》和曹氏的条件分开计算。另给同次同位浮且数时，第 52 条还有独立许可。不同试验不能互相顶替。操作见[交互页](同一状态与脉象试验.html)，逐项裁读见[伤寒与金匮](建模复核/伤寒与金匮.md)和[温病条辨](建模复核/温病条辨.md)。

{_scope_report(g)}

## 四、脉名与特征的关系

记 A、B、C 为脉浮、浮数、浮紧原称，F、N、T 为同次同位的浮、数、紧特征。I 表示一般指征，P 表示当次最终许可。D 是第 51 条的适用域。每个背景分别切换下列八项。不开启一项只表示暂不要求，不能据此推出该项为假。

| 编号 | 假设 | 编号 | 假设 |
| --- | --- | --- | --- |
| H1 | B ⊆ A | H5 | C = F ∩ T |
| H2 | C ⊆ A | H6 | D = F |
| H3 | B ∩ C = ∅ | H7 | ∅ ≠ D ⊊ F |
| H4 | B = F ∩ N | H8 | I = P |

[第 49、50 条](../corpus/伤寒杂病论.txt#L335-L337)未把误下前的浮数直接写成复诊脉，也未说尺中迟与浮紧必取自同一位置。把前后、脉位和包含关系平铺，较直读多出 {len(old['shanghan'])-len(now['shanghan'])} 个受阻分支。补足位置和时间后，旧七支有各自见证。若复诊另给同位浮与数，第 52 条单独就有机会和第 49 条相碰。第 201 条[“但浮”](../corpus/伤寒杂病论.txt#L809)只按本句对举试排紧，未排数。第 37 条排细和第 232 条须无余证各有自己的语境。

| 比较背景 | 有模型 / 256 | 无模型 | 三对关系可行格 / 32,000 | 含义不同的极小冲突组 |
| --- | ---: | ---: | ---: | --- |
{_pulse(g)}

兼称开放时，H2 与 H8 同给使第 50 条的禁汗例无法保留。这个结论依赖把浮紧与第 51 条的脉位对齐，并要求第 50 条这类实例非空。不强求该位置对齐时，这一组可以相容。H6、H7 本身相斥。两者的冲突无需医学解释。若承认 B ⊆ A 且对 A 给无例外的全称许可，则必须推出 B 的许可，见 [no_inheritance_block](../formal/MedicalHarness/SemanticAudit.lean)。没有在推理器中截断继承。

每种背景的每组开关，另联立 A、B、C 三对外延关系。每一对有相等、两向真包含、部分重叠、互斥五种，三对共 125 种搭配。合计 {complete:,} 格，{positive:,} 格有共同见证。不同格子不是样本或概率。开放背景不加八项假设时，浮数与浮紧的五种关系均有模型。未由这组材料证明必然互斥、必然包含或特征独立。

## 五、裁决与保留范围

[冲突裁决与反例](冲突裁决与反例.md)给出全表极小证书及撤项方法。有据联合固定全部生效规则后有 {g['label_boundaries']['profiles']['joint']['summary']['minimal']:,} 组极小输入，另固定受诊者身份后有 {g['label_boundaries']['profiles']['joint']['summary']['patient']:,} 组极小额外条件。允许规则整体撤去时，完整表有 {all_minima['minimal']:,} 组极小选择，合计 {all_minima['deletions']:,} 个逐项撤除位置。按判断的对象和含义归为 [{len(targets['joint'])} 类问题](冲突问题索引.tsv)，入组依据涉及 {len(cov['items'])} 个分项、{len(cov['locations'])} 处原文。多数反证还需另给共现，不能逐个算成古籍分歧。

- **同一个词能否转用。** [《灵枢·玉版》](../corpus/黄帝内经.txt#L2680)与[《难经》七十六难](../corpus/难经.txt#L418)采用营卫读法后，两项虚实在同一人、同一病程和同次诊察方可共用。脾胃虚实或未定所指的阴阳不补到这一支。[《灵枢·贼风》](../corpus/黄帝内经.txt#L2668)保留“卒然”的范围。依《类经》《灵枢集注》取腠理闭近承寒温不时，原分项的或读与马莳的合读另列。[原文、校注与判别用例](../formal/tools/global_books/ls_binding.py)给出全部三种读法。

- **同名误接。** 对 {g['sense_scope']['items']} 处主体逐项分辨。天干“辛”与五味“辛”，气运、经脉与疾病中的“太阴”分开。保留同一经名血气和五味所走的强合同值试验。在 R 上恢复旧主体，强统一下局部受阻 {len(probe['before'])} 支，辨义后 {len(probe['after'])} 支。{len(probe['old_only'])} 支只在旧表受阻，{len(probe['typed_only'])} 支只在辨义后受阻。后者的[“苦先入心”](../corpus/温病条辨.txt#L582)要用到苦味这一主体，而强制苦味所走唯一已经冲突。没有把入等同于走。
- **归属、时点与受事。** 不同处方的服用、同方加减、留针与留邪等七项，补回实参后可同时满足。另 {g['referents']['summary']['cases']} 个时点、病灶和评价对象试验，在原范围都有模型，强合才冲突。心肺热争、不同部位迟数和当次脓成，仍须查是否确能在同一对象的同一观察刻并见。
- **语义覆盖与书证。** 另校正 {len(sec['corrected'])} 处原分项的引文位置，补入 {len(sec['additional'])} 处同段所指或共量，全部保留版本 3 的原切片。{len(sec['applications']):,} 项另有方向、部位、时间等细分论元。文献核对见[现代研究](建模复核/现代研究/目录.md)，收录 {lit['papers']} 篇已核摘要，{lit['gaps']} 项仍未取得直答材料。摘要只提供读法证据。
- **未决与未检。** 原 927 案中 912 案采用、15 案未决。10 个有限候选案可形成 {g['open_combinations']['total']:,} 种赋值，其中 {g['open_combinations']['compatible']:,} 种满足已列案内要求。另五案有缺文或未辨识的对应，按部分函数保留。案内组合不能据以推断全书任意读法都相容。时间表中 {len(horizon['residual']):,} 项保留相对标志或未定长度，未赋臆测日数。传本之外的概念同义、未列出的解释组合、真实临床共现及疗效都超出本证书范围。

数据与证据见[统一导出](../data/medical-harness.json)、[全局语义接口](全局语义接口.md)、[证明依赖与查询](数学对象与证书.md)。{len(checked):,} 条 Lean 声明逐项审阅公理依赖，其中 {sum(not deps for deps in checked.values()):,} 条没有公理依赖。旧有 3,171 条及 1,040 题的原结论、15 案未决、29 组相反语气和 13 项算术校读均另留原口径。专题、全表与强统一的计数不得相加。

## 六、未决读法与不作主张的内容

以下给出每案在 `open_models.cases` 中实际检验的问题。有限案列可行数与所列候选数。两侧证据分别见 `yes` 和 `no`。编号 0 也是有效候选。各案目标均有正反例，未由所给资料唯一确定。五个开放问题保存不同取值，未将其当作完整的有限选项表。最后一列只数直接挂在变量上的原分项。

| 校读案 | 问题 | 案内可行 / 所列候选 | 变量分项 |
| --- | --- | ---: | ---: |
{_open_cases(g)}

`SWB.2130.a` 涉及的太阳不退位病候在底本中整组未见，因而没有对应的原分项。未知量是未写出的集合。举出集合含某项与不含该项的模型不构成补文。

另有 {hyp['items']:,} 项转述、推测、设例或特殊语气按各自用途试算。与直接断言所用符号全部对齐的有 {hyp['coverage']['全对齐']:,} 项，部分对齐 {hyp['coverage']['部分对齐']:,} 项，未对齐 {hyp['coverage']['未对齐']:,} 项。这一统计说明以原有符号能否试给相同条件。独立的非断言表达及补入试验均存档，不把未对齐的部分列为已证通用规则。

版本 3 的 36 个前提矛盾题、29 组同处相反语气、15 案未决、13 项算术校读、20 个跨书专题之间，有 {len(anchors['intersections'])} 对记录共用题号、原文位置或校读。`source_overlap.intersections` 逐对区分。单有位置重叠，不能证明两处存在推理依赖。

[素问](建模复核/素问.md) · [灵枢与难经](建模复核/灵枢与难经.md) · [伤寒与金匮](建模复核/伤寒与金匮.md) · [温病条辨](建模复核/温病条辨.md) · [本草与方药](建模复核/本草与方药.md) · [状态与分类](建模复核/状态与分类.md) · [量词与证据](建模复核/量词与证据.md)
"""


def _ids(xs):
    return "、".join(map(str,xs)) or "无"


def _totals(g):
    out=[]
    for cfg,name in g["configurations"].items():
        raw=g["conflicts"][cfg];bundle=g["provenance"][cfg]
        d=g["disputes"]["profiles"][cfg];v=g["patient_projection"]["profiles"][cfg]["summary"]
        require(not raw["uncovered"] and not bundle["uncovered"] and
                len(d["index"])==_howmany(bundle["cores"]) and
                v["original"]==_howmany(raw["inputs"]),"极小反证清单未覆盖 "+cfg)
        data=[g["profiles"][cfg]["checked"],len(d["goals"]),len(d["items"]),len(d["locations"]),
              _howmany(raw["cores"]),len(d["index"]),bundle["deletions"],v["original"],v["minimal"]]
        out.append("| "+name+" | "+" | ".join(f"{a:,}" for a in data)+" |")
    return "\n".join(out)


def _proof_rows(g,cfg):
    record=g["families"]["ledger"][cfg]
    titles={"norm":"同一发汗决定","property":"渴","taxonomy":"湿温与温病","post":"十枣汤次日资格",
            "name":"少阴归属","amount":"经脉常数","taste":"五味所走"}
    roles={"requirement":"必需","antecedent":"原前件","patient":"同诊","test":"试设"}
    where=defaultdict(set)
    for kind,i,entries in record["occurrences"]:
        for entry in entries:
            if cfg=="strict" and kind!="requirement":continue
            where[entry].add(i)
    lines=[]
    for i in sorted(where):
        row=record["sample"][str(i)]
        code,subject,role=row["reason"],row["argument"],row["kind"]
        name=titles.get(code,code)
        if code=="amount":name=subject[1]+("血" if subject[2]=="blood_high" else "气")
        if code=="taste":name=subject[1]+"味所走"
        keys,steps,withdraw=row["keys"],row["steps"],row["releases"]
        require(len(keys)==len(withdraw) and steps,"回放缺环节")
        refs=row["sources"]
        origins=_ids("`"+v+"`" for v in refs[:4])+(f" 等 {len(refs)} 项" if len(refs)>4 else "")
        lines.append(f"| {i} | {roles[role]} | {_ids(sorted(where[i]))} | {name} | {_ids(steps)} | {len(keys)} | {origins} |")
    require(len(where)==(record["counts"].get("requirement",0) if cfg=="strict" else
             sum(record["counts"].values())-record["counts"].get("conditional",0)),cfg+" 反证去重")
    return "\n".join(lines)


def _source_index(doc):
    rows={r["key"]:r for r in doc["research"]["locations"]}
    def link(k,quote=False):
        key,no=k.split("@")
        r=rows[key];item=r["items"][int(no)-1]
        require(item["id"]==k and r["text"][item["start"]:item["end"]]==item["quote"],k)
        text=f"《{r['book']}》{r['chapter']}"+(" "+r["clause"] if r["clause"] else "")
        if quote:text+="「"+item["quote"]+"」"
        return f"[{text}](../corpus/{URLS[k[:2]]}.txt#L{r['line']})"
    return link


def _stops(doc):
    from global_named import joined
    g=joined(doc["global"]);p=g["program"]
    locations={s["key"]:s for s in doc["research"]["locations"]}
    ids=("JG17B.17@18","JG17A.60@11")
    questions=g["experiments"]["stop"]["trials"]
    outcomes={}
    for k,phase,words in zip(ids,("after_first","after_dose"),(["一服汗出","病瘥"],["呕止"])):
        c=g["citations"][k]
        f=g["formulae"][c["formula"]]
        j,=c["laws"]
        head=p["laws"][j][1]
        require(f["when"]==["and",*words] and p["atoms"][head][-1]==phase and
                locations[k.split("@")[0]]["items"][int(k.split("@")[1])-1]["conditions"]==["呕止"],
                ("停后服旧值、采用值或服次有变",k))
        results=[]
        for m in range(8):
            facts={v for bit,v in enumerate(("呕止","一服汗出","病瘥")) if (m>>bit)&1}
            q,=[x for x in questions if x["item"]==k and set(x["input"])==facts]
            i=p["named"][k+"/"+str(m)]
            require(all((head in g["profiles"][cfg]["model"][i])==q["necessary"]==(set(words)<=facts)
                        for cfg in CONFIGS),("分支或配置错接",k,m))
            results.append("停后服" if q["necessary"] else "证据不足")
        outcomes[k]=(j,results)
    a,b=[outcomes[k] for k in ids]
    lines=[f"| 输入号后缀 | 本次另给观察 | 桂枝汤 · 律 {a[0]} | 生姜半夏汤 · 律 {b[0]} |",
           "| ---: | --- | --- | --- |"]
    for m in range(8):
        label=_ids(s for i,s in enumerate(("呕止","一服汗出","病瘥")) if m>>i&1)
        lines.append(f"| {m} | {label} | {a[1][m]} | {b[1][m]} |")
    return "\n".join(lines)


def _wet(doc):
    g=doc["global"]
    index=_source_index(doc)
    by=g["joint_witness"]["wet"]
    cases=by["profiles"]
    quote=set(by["quoted"])
    out=[]
    roles=["可与麻黄加术汤","宜发其汗","禁火攻","吴瑭引仲景","吴瑭转述仲景","兼寒为必要条件"]
    require(len(roles)==len(by["sources"]),"湿家交叉来源变化")
    for k,label in zip(by["sources"],roles):
        scoped=[cases[config]["laws"][k] for config in CONFIGS]
        require(all(scoped[:3])==(k not in quote) and bool(scoped[3]),k)
        out.append("| `"+k+"` | "+label+" | "+" | ".join(_ids(xs) for xs in scoped)+" | "+index(k)+" |")
    return "\n".join(out)


def _contrast(g):
    data=g["profile_comparison"]
    require(not data["rules"]["joint_only"] and not data["domain"]["joint_only"] and
            not data["domain"]["strict_only"],"比较的前提发生改变")
    lines=[f"两配置的普通输入域共有 {data['domain']['joint']:,} 个有符号项，"
           f"强统一保留全部联合律，另启用 {len(data['rules']['strict_only'])} 条约束。","",
           "| 比较范围 | 两边同为极小 | 联合侧极小，强统一下有更小反证 | 强统一侧极小，联合侧局部可行 |",
           "| --- | ---: | ---: | ---: |"]
    for key,label in (("ordinary","普通外给"),("patient","固定受诊者")):
        row=data[key];a=row["summary"]
        require(a["joint_only"]==len(row["joint_only"]["covered"]) and
                a["strict_only"]==len(row["strict_only"]["compatible"]),key+" 分类不穷尽")
        lines.append(f"| {label} | {a['intersection']:,} | {a['joint_only']:,} | {a['strict_only']:,} |")
    return "\n".join(lines)


def _full_summary(g):
    lines=[]
    for cfg,name in g["configurations"].items():
        s=g["label_boundaries"]["profiles"][cfg]["summary"]
        require(s["active"]==g["naming"]["profiles"][cfg]["checked"],"总表未包含命名边")
        ns=[s[k] for k in ("active","external","minimal","deletions","patient","patient_deletions","models")]
        lines.append("| "+name+" | "+" | ".join(f"{x:,}" for x in ns)+" |")
    return "\n".join(lines)


def _families(g,targets):
    lines=[]
    for key,name in g["configurations"].items():
        rec=g["families"]["profiles"][key]["summary"]
        ledger=g["families"]["ledger"][key]
        vals=[rec[k] for k in ("active","groups","minimal","deletions","nodes")]
        vals.extend((len(targets[key]),len(ledger["items"]),len(ledger["locations"])))
        lines.append("| "+name+" | "+" | ".join(f"{v:,}" for v in vals)+" |")
    return "\n".join(lines)


def _names(g):
    v=g["naming"]
    tests=v["tests"]["rows"]
    rows=[]
    for link in v["links"]:
        k,=link["sources"]
        hits=[r for r in tests if r["item"]==k]
        require(hits and all(r["rule"]==link["law"] for r in hits),k)
        rows.append(f"| `{k}` | {_ids(link['premises'])} | {link['law']} | {link['target'][-1]} | "
                    f"{_ids(r['full'] for r in hits)} | {link['scope']} |")
    return "\n".join(rows)


def _find_boundary(g,cfg,xs):
    from global_solver_labels import rows
    table=g["label_boundaries"]["profiles"][cfg]
    i=next((n for n,(facts,_,_) in enumerate(rows(table)) if set(facts)==set(xs)),None)
    require(i is not None,"已有反例失去固定域最小性")
    return i


def conflicts(doc,targets):
    g=doc["global"];p=g["program"];cite=_source_index(doc)
    w=g["joint_witness"]["wet"]
    profiles=g["naming"]["joint_witness"]["profiles"]
    v=g["volumes"]["profiles"]["strict"]
    h=g["instantiation"]["profiles"]["strict"]["shared"]
    counts=g["families"]["ledger"]["joint"]["counts"]
    excess=sum(sum(row[4] for row in targets[cfg])-g["families"]["profiles"][cfg]["summary"]["minimal"]
               for cfg in CONFIGS)
    overlap=("本版各表中每组各落入一个目标。" if not excess else
             f"同一选择可能命中多个目标。四配置合计有 {excess:,} 次重复归属，不能把逐目标数相加当作去重数。")
    dry=p["named"]["脉浮且咽喉干燥"]
    i=_find_boundary(g,"joint",p["inputs"][dry])
    k,=set(j for _,col,ids in g["families"]["ledger"]["joint"]["occurrences"] if col==dry for j in ids)
    j,=w["profiles"]["strict"]["laws"]["WB01F.8@3"]
    ex=g["experiments"]
    wet=ex["withColdException"]["coverage"];absolute=ex["unrestricted"]["coverage"]
    s=profiles["strict"]
    require(set(s["blocked_by"])=={"columns","volume","required","patient"} and
            len(h["rejected_columns"])==7 and v["common"]["gap"]==3 and
            g["families"]["ledger"]["strict"]["counts"]["requirement"]==13,
            "强统一障碍发生变化，需重新评定")
    header="""| 组号 | 所在范围 | 输入号 | 争点 | 实际推导顺序 | 可撤位置 | 来源分项 |
| ---: | --- | --- | --- | --- | ---: | --- |"""
    return f"""# 全局冲突的条件、裁决和反例

[研究结论](全局一致性研究结果.md) · [数据和证书](数学对象与证书.md) · [有限冲突覆盖](建模复核/有限冲突覆盖.md) · [现代研究](建模复核/现代研究/目录.md)

同一判断冲突，须先核两方的完整前件、肯否、对象、时点、发言者和语气。下表固定每个配置的全部规则，问哪些**原始输入**已经无法补全，并且去掉其中任何一项都能补全。输入是允许试验的证据集合，不能据其存在断言某种病情在临床一定出现。字形不同、分期不同和病名不同也不会单独构成冲突。

## 一、固定全部规则

| 配置 | 全部约束 | 可外给的有符号项 | 极小输入 | 撤项位置 | 固定受诊者后极小输入 | 该域撤项位置 | 复用的模型 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
{_full_summary(g)}

每个撤项位置都指向一份完整赋值。有的赋值能同时见证多个撤项，因此不能按模型的去重数计算覆盖率。复用时逐一核实剩余输入全部在内、被撤项不在内、各项不相斥且所有有效律和析取都通过。固定受诊者时，仅撤去额外观察。强统一没有满足全部非空要求的共同模型，表内强统一的撤项见证只说明单一输入在规则下能否成立。

例如 {cite("SH06A.45@2",True)}和 {cite("SH06C.16@1",True)}。按同一受诊者、同次发汗、同一方法、可为最终许可且许可与禁令互斥，脉浮与咽喉干燥即可同时要求可汗和禁汗。只给脉浮、只给咽干都不足以产生这份反证。若另用指征读法，需要重新审查方与法之间有无许可的转用，不能直接把判断倒过来。

```sh
python3 -B formal/tools/lookup.py --boundary {i}
python3 -B formal/tools/lookup.py --boundary {i} --omit 0
python3 -B formal/tools/lookup.py --group {k} --omit 0 --detail
```

第一行查本版原始输入的全部条件和推导。第二行从零起撤去一项，读回包含剩余观察的见证。第三行改问直接支持中少哪项就不再足以相冲。不同问题各自编号。

## 二、同书命名怎样进入后续规则

命名、辨为、归属等判断先保留原谓词和语境，再按下列对应进入本书病类。表内的“输入”指 `naming.tests.inputs`，列的是给齐该支所需条件的试验，另有撤掉单项及同时给出相反标签的对照。原分项号可跨表使用。整数是本版实际规则地址。

| 分项 | 直接律 | 续接律 | 本书类标 | 输入 | 限定 |
| --- | ---: | ---: | --- | ---: | --- |
{_names(g)}

第 43 条七组条件 → 吴氏湿温 → 吴氏温病，继而同次主动发汗要考虑本书的汗禁。只给湿温病名，不能反推七组症候，亦不能直接得到《难经》的温病。第二、三条的太阳中风、太阳伤寒和第一百九十条的阳明中风，均保留经别。第 384 条初诊与复诊分开比较。强令两诊同刻的结果另存于 `classification_laws`。同一推论有两条独立来源时，撤掉一处文字可能仍能推出相同判断。

## 三、让依据和输入一起变化

以各项实际外给证据和整份有来源的命题为开关。一个命题展开的若干支共同启闭。同一支如另有依据，须保留其余来源的效力。以下含全部同书命名，按包含关系求全。

| 完整配置 | 生效律 | 规则组 | 极小冲突组 | 逐删位置 | 决策图节点 | 问题类 | 入组分项 | 影响行 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
{_families(g,targets)}

[冲突问题索引](冲突问题索引.tsv)按每一处相反判断的对象和意义统计完整极小组，列出一例可反查的组号。不同输入可以落到同一个目标。索引逐目标取交集，再查并集覆盖全部极小选择。{overlap}

每个极小组都有完整推导和逐撤赋值的重建方法。决策图共享相同的条件组合，图中每条取到终点 1 的路径表示一个集合。[整组定理](../formal/MedicalHarness/Global/Interpretation/FamilyCertificate.lean)证明全部极小集恰为这些路径，并给出逐撤后模型的构造。[独立 Lean 回放](../formal/ReplayFamilies.lean)从空支持和真实外给项同步重算每个根，另将整组族消去规则开关，与第一节独立计算的两份极小输入表逐项比对。逐删位置是这族函数覆盖的下标总量，相同子图反复使用，不表示手工保存了这么多独立病例。

有据联合有 {counts.get("antecedent",0)} 组直接来自原前件，{counts.get("patient",0)} 组须补入同一受诊者才显现，{counts.get("test",0)} 组来自指定的对照，另 {counts.get("conditional",0):,} 组还要求额外的事实共现。重复命中的同一组只计一次。

{header}
{_proof_rows(g,"joint")}

### 基础表的独立对照

记未接入第二节所列正向命名的规则表为 R，续接律为 L。每个开关选择下，先把 R 与 L 共同推出的标签并回原输入，若不与原输入的明否直接相撞，即可在 R 查等价的冲突条件。直接相撞由标签的推导和原明否反证。每次撤项重算标签，见[归约定理](../formal/MedicalHarness/Global/Interpretation/LabelClosure.lean)。下表作为另一种算法和原版对照，不与上表数字相加。

| R 的配置 | 生效律 | 相反目标类 | 涉及分项 | 涉及原文行 | 逐支极小 | 整组极小 | 整组逐撤 | 固定 R 极小输入 | 固定受诊者 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
{_totals(g)}

{_contrast(g)}

两层统计都按包含极小，不能据此排序临床重要程度。多条证据可指同一命题。同一观察组合也可能同时包含几条互不相同的反证。完整表按 `families` 重建，`disputes` 保留基础表逐组争点、附加假设和裁决。`--basis --boundary` 查固定 R 的输入，`--basis --group` 查 R 的语义组，`--core` 查 R 的逐支极小反证。

## 四、强统一为何失败

同一套强统一试设中出现四类障碍。共享赋值同时需要正反常量或命中唯一性禁令。精确计量要求无法满足。规定必须共存的 {len(h["rejected_columns"])} 个不同输入列在局部已经受阻，其中受诊者限定下有 {len(g["naming"]["clinical"]["profiles"]["strict"]["summary"]["required_failures"])} 列也受阻。四个检查有重叠，不能相加。以下是实际命中规定输入的 {g["families"]["ledger"]["strict"]["counts"]["requirement"]} 组完整反证。

{header}
{_proof_rows(g,"strict")}

- **苦咸所走。** {cite("LS60.18@9")}与{cite("SW21.42@6")}等对读。若所走对每一味只许一处，就无法同时容纳异说。有据联合允许有依据的多个去向。五味相同也不能把“入”和“走”互换。[《灵枢》与《难经》](建模复核/灵枢与难经.md)按分项列出适用范围。
- **经脉常数。** {cite("SW21.51@7")}、{cite("LS64.23@10")}与{cite("LS78.8@7")}的太阴、厥阴按血气分别对齐。放弃三篇必同值后，底本 64 个同值范围中有 16 个相容，少阴异读有 8 个。保留两张表及其反例，见 [X19](研究/X19.md)。
- **湿温。** {cite("NJ57.6@4")}列分称，{cite("WB01A.3@6")}列于温病九类。另设难经湿温可转吴氏湿温、吴氏温病可转难经温病、难经两分称互斥。独立三项组合有 {ex["taxonomy"]["coverage"]["sat"]}/{ex["taxonomy"]["coverage"]["total"]} 相容。任何一项不要求时，保留名录与各自条件，见 [X04](研究/X04.md)。
- **十枣汤。** {cite("SH07B.6@12")}与{cite("JG12B.5@13")}的次日资格分别依同次本方已下病不除、未下。已下已除和未知均另验。若再要求两书在各个状态的资格完全相同，两处反例都会生效。按各书条件保留两条规则，药列对照仍成立，见 [X20](研究/X20.md)。
- **计量。** {cite("NJ42.3@35")}与{cite("LS30.13@2")}在一合 24 格、大半作三分之二、广肠余八分之一合的口径下，正文总数 {v["common"]["written"]:,} 格，分量求和 {v["common"]["calculated"]:,} 格。强制同一精确总量差 {v["common"]["gap"]} 格。撤任一精确等号，按余下等号取数即有见证。肝重两读均保存，不能改此差额。此项是独立整数证明，见 [X15](研究/X15.md) 和 [Volumes](../formal/MedicalHarness/Global/Books/NJ/Volumes.lean)。

强统一下见到的局部反证只给出不可共同满足的前提。撤项是在固定问题中辨明必要性，不能据此删改原典。是否改读取决于[校读书证](全文校读.md)和[现代研究可支持的范围](建模复核/现代研究/目录.md)。

## 五、湿家宜汗、禁汗和火攻

{cite("JG02B.7@2",True)}。{cite("WB01F.8@3",True)}与{cite("WB06A.11@4",True)}保留各自的转述位置和发言者。{cite("WB06C.6@8",True)}说的是湿门有发汗之条时须兼寒。不能倒推出凡兼寒皆宜发汗。

| 分项 | 判断或归属 | 原读 | 采用 | 联合 | 强统一 | 原文 |
| --- | --- | --- | --- | --- | --- | --- |
{_wet(doc)}

“无”表示不作为该配置中的执行律。两处转述始终有原文和数学位置。强统一采为同一条禁汗律 {j}，只在另外给出不兼寒时按此禁令求解。未给兼寒既不能代替非兼寒，也不使宜汗成为已实际发汗。身烦疼支保留宜汗和禁止火攻，火攻与发汗不互换。

独立试验分两问。按没有兼寒例外的转述读，有 {absolute["sat"]}/{absolute["total"]} 相容。再将兼寒例纳入并单设明确不兼寒，有 {wet["sat"]}/{wet["total"]} 相容。共同反证还要湿家实例、身烦疼、采信转述、两书同指此人、所用汗法在禁令范围、同次决定、宜禁互斥。兼寒例外试验再需一项非兼寒证据。见 [Moisture](../formal/MedicalHarness/Global/Moisture.lean) 和[吴氏注文与正文](建模复核/温病条辨.md)。

## 六、两处“停後服”

{cite("JG17B.17@18")}桂枝汤方为“若一服汗出病瘥，停後服。”{cite("JG17A.60@11")}生姜半夏汤方为“分四服，日三夜一服，嘔止、停後服。”旧标注给两处都接了呕止。原读配置按底本文义，版本 3 的错接只供历史复现。两方各试八种输入，分别对分书、同诊联合及正式读回取证。

{_stops(doc)}

两方同一个人、两个病程、每方两次给药，共八组交错证据。每次只撤一项，其余各次全给。别次同药和同次他药都不能补回这项。生姜半夏汤只限服后，未添首服限制。证据不足时，停与不停均有补全，不由此开出继续服药的许可。见[给药实参与撤证](../formal/tools/global_books/bc_food.py)。

## 七、二十个联合专题

直接律与对应数都指正式 JSON 中的定位关系。零条新增对应时，仍可由原题定理、数量表或分项直接参与。每题可从 `cross_topics` 读回所列分项、依赖和证明。传本替换与假设开关重算，不跨表求和。

| 专题 | 题号 | 分项 | 直接律 | 相关对应 | 可用方向及限制 |
| --- | --- | ---: | ---: | ---: | --- |
{_simple(g)}

另见[原七题的 128 种组合](基础理论冲突.md)，其中 121 组相容。它们的分母、湿温三开关、血气常数两个读法和整表冲突的分母均不同。
"""


def pages(doc,checked):
    from global_named import joined
    g=doc["global"]
    live=joined(g)
    view=dict(doc,**{"global":live})
    materials=global_literature.read(doc)
    lit=global_literature.summary(materials)
    targets=global_targets.collect(g)
    yield DOC/"全局一致性研究结果.md",paper(view,checked,lit,targets)
    yield DOC/"冲突问题索引.tsv",global_targets.render(targets)
    yield DOC/"全局分批验收.tsv",batches(view)
    yield DOC/"冲突裁决与反例.md",conflicts(doc,targets)
    yield global_literature.HERE/"目录.md",global_literature.render(materials)
    yield DOC/"同一状态与脉象试验.html",global_view.render(live)
