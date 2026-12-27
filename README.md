# medical-harness

[全书研究结果](docs/全书研究结果.md) · [算术校勘文献](docs/算术校勘文献.md) · [基础理论冲突](docs/基础理论冲突.md) · [报告目录](docs/研究/目录.md) · [复现与查询](docs/形式化方法.md) · [Agent 留言板](docs/留言板.md) · [协作约定](AGENTS.md)

本项目探索中医经典的形式化验证。研究从一条原文出发，明确其中的概念、前提和例外，再检验给定解释能推出哪些结论。

## 从四诊到方药审查

[病历求解入口](docs/应用研究/从病历反求整方.md) · [应用总论](docs/应用研究/总论.md) · [方义与可替代性](docs/应用研究/方义与可替代性.md) · [核对与验收](docs/应用研究/求解与核对.md) · [检验范围](docs/应用研究/检验范围.md) · [应用研究计划](docs/中医统一数学理论的应用研究计划.md)

给出一次决定时可见的四诊和病史，分别求出各家有据的病机、证候、治法、制本和可组合药位。合方与加减需要同一份实现承担全部要求，同时核对共用量、制法、禁例及复察。用原案检验映射能否外推，保留不合和未定。原方用作参照时不进入该次给证。

正式求解器用 [Rust](solver/src/lib.rs)，从[运行表](solver/data/)读入医学条件。数学定义与定理见 [Lean](formal/MedicalHarness/Application.lean)，[Python 原型](formal/tools/application/)用于独立对照。从项目根目录运行以下命令。新克隆先按[复现说明](#从仓库复现)展开原表。

```sh
solver/cargo.sh build --release --locked
solver/target/release/medical-harness --case '{"facts":["舌白脘闷","寒起四末","渴喜热饮"]}' --text
solver/target/release/medical-harness --case '{"facts":["头痛","腹痛","下利"],"probe":{"另见咳逆":["咳逆"]},"proposal":{"members":["细辛"]}}' --text
solver/target/release/medical-harness patient --example switch-unsure | solver/target/release/medical-harness --verify -
```

首例可查同句的湿蕴如何同时进入[湿疟的解释与用方条件](docs/应用研究/从湿蕴到厚朴草果汤.md)。第二例在列明的主治及筛查约束中有 60 组，其中 4 组按包含极小。追加咳逆后，原来 4 组中只有 1 组保留。第三例核对同一人诊次、实服、复察与未定的减制条件。[既有医案](docs/应用研究/既有医案的给证与药列.md)与[逐书外推](docs/应用研究/方药方向外推结果.md)分别检查可恢复的范围和失效处。

## 统一中医数学理论

从[总论](docs/统一理论/总论.md)读起。给定一组可能的完整解释，分别取出手中可见的资料和想回答的问题。**哪些解释能放在一起、每家原来的判断能否全数保留、只见部分资料时还可以知道什么**，分别由拼合、精确投影和同一读数上的恢复判据回答。

| 从哪里进入 | 可复核的结果 |
| --- | --- |
| [原文没有写全，还能确定什么](docs/统一理论/总论.md#原文没有写全还能确定什么) | 把明说的多寡、只给比例、完全未记分开。用十枣汤的两条方后语检验，缺了一项观察后，哪些问题依然有唯一答案。 |
| [厥阴究竟多血还是多气](docs/统一理论/厥阴血气的原文与异读.md) | 元刻《灵枢》同一本中已有两说。《太素》两处注文对表里关系各有解释。把这些读法放回六经全表，能检验它们各能解释到哪一步。 |
| [候选合读与原表](docs/统一理论/候选合读与原表.md) | 32 种读法都保住规定输入，却都不能恢复七书原有的全部解释。另有 224 份最短投影证书，说明各书须收紧多少才恰好可扩充。 |
| [从一诊到整条病程](docs/统一理论/候选合读与原表.md#同一病程能把病名从初诊带到复诊吗) | 同一人前后五诊怎样共用病史，两位同姓患者为什么不能合并，以及哪些记录真的足以分辨读法。 |
| [原文与学说总目](docs/统一理论/理论与文献总目.md) · [证明导读](docs/统一理论/证明导读.md) | 从题号、分项、原律或 Lean 声明查出处，区分原文异说、传本差异、注家分歧、数学设例和经验对照。 |
| [三书共同观察与张量](docs/统一理论/三书共同观察与张量.md) | 先求 22 项共同观察的精确可补范围，再限定各方只处理本方记录，求共同编号的增长率。 |

统一成立的范围取决于采用哪些有据对应、要求恢复哪些判断。未覆盖的学说和版本见[材料边界](docs/统一理论/书目边界与未覆盖学说.md)。现有结论没有证明一切中医学说均可统一，也没有排除所有可能的有据翻译。

## 五部经典能否解释同一个人

**[全局一致性研究结果](docs/全局一致性研究结果.md)** 按同一受诊者、病程、部位、诊次及处置比较七分书。采用有根据的同书与跨书对应后，可以构造满足规定共存要求的模型。部分允许输入仍会受阻，强制同名、同值等要求也不能全部成立。每个结论都列有解释条件。

[研究计划](docs/统一中医数学理论研究计划.md)中的判据、[检验范围](docs/统一理论/检验范围.md)、[单诊求解](docs/统一理论/一份病历怎样求解.md)和[跨诊求解](docs/统一理论/同一病程的联合求解.md)提供复核入口。

[统一理论研究交接](docs/统一理论研究交接.md)列出整库验收、同版数据与复算入口。[单后件律的联合下界](docs/统一理论/多层单后件律的联合下界.md#实表在-lean-中已证明的范围)区分 551 条余律的 Lean 最少性证明和全表 52,908 条的归约依据。

## 从仓库复现

仓库提供底本、分项、Lean 源码和[压缩的全局数据](data/medical-harness.json.gz)。在全新克隆的项目根目录运行 `gzip -dk data/medical-harness.json.gz` 可展开查询用的 JSON，已有同名文件时不要重复解压。未压缩文件由项目在本地使用，Git 仅跟踪压缩交付件。[第一份远端基线](https://github.com/Proton1917/medical-harness/commit/1c00b79f4239ab91a43f8c945d8a9faad25443d2)保留上次五部经典验收的数据快照。若沿用旧版展开文件，须按当前源码执行 `python3 -B formal/tools/verify.py --write --reports` 重建并验收。

从歧义到证明可以直接查询。第一个入口同时核对本地原文，第二个另读同版本的证据表。第三个例子把《吴鞠通医案》赵案中的脉浮、风温两项交给三个不同读法，原表、合读、另限汗禁的结果各列。它只重放文献问题。

```sh
python3 -B formal/tools/unified_channels.py
python3 -B formal/tools/unified_registry.py --law 3037 --detail
python3 -B formal/tools/unified_case.py --case '{"readings":["joint","candidate","scoped"],"observations":[3289,49490],"ask":[33957,34667]}' --brief
```

| 入口 | 能查到什么 |
| --- | --- |
| [五部经典整体数学化与全局一致性验收](docs/五部经典全局一致性验收.md) | 分开查阅数学表达、共同模型、不可达分支、输入反例及强统一的结论 |
| [同一状态与脉象试验](docs/同一状态与脉象试验.html) | 离线改变同诊观察、脉名假设、发汗许可及两方停服条件 |
| [冲突裁决与反例](docs/冲突裁决与反例.md) | 从完整条件、整组反证和撤项见证回查原文及读法 |
| [冲突问题索引](docs/冲突问题索引.tsv) · [历史反证](docs/历史反证.md) | 按判断回查现行反证，重放早期 53,400 条强统一试验及肯否修正前的完整表 |
| [213 批总账](docs/全局分批验收.tsv) | 按批分别对账原文分项、数学表达、应验与实送约束 |
| [数学对象与证书](docs/数学对象与证书.md) | 读取版本 3 扩展、复算绑定及查询实际生效的规则 |
| [语义膨胀检查](docs/语义膨胀检查.md) · [现代研究对读](docs/建模复核/现代研究/目录.md) | 对照原读、校订依据、错误归因与仍不能裁定的部分 |

本轮已在五部经典的七个分书中登记 7,504 个非空行。449 行为结构定位，7,055 行正文共提取 **58,051 个语义分项**。[213 个单书批次和 20 个联合专题](docs/研究/目录.md)共核验 1,040 个研究问题。每题列明前提、结论、引文和 Lean 定理。

[全文校读](docs/全文校读.md)汇总 927 案，采用 912 案，另有 [15 案仍未决](docs/全文校读.md#未决案与证据限度)。[语义膨胀检查](docs/语义膨胀检查.md)说明条件、时点、主附药、近义和相反语气的核验边界。[交接复核表](docs/交接缺项复核.tsv)逐行对应上轮的 725 个缺口。工程验收针对本地底本和明确列出的读法，保留有争议的原读和反例。

## 从一个问题开始

| 想查什么 | 研究入口 |
| --- | --- |
| 哪些算术差异已有传本或校注依据 | [校数、异文与计量口径](docs/算术校勘文献.md) · [日行分数](docs/研究/LS15.md) · [两种五十九](docs/算术校勘文献.md#两种五十九) |
| 哪些额外前提一起成立才有矛盾 | [七个专题的 128 种条件组合](docs/基础理论冲突.md) |
| 同见于多数药条的功效词能否互换 | [轻身、不老与耐老](docs/研究/BC001.md) · [同一别名下不同的药性记载](docs/研究/BC216.md) |
| 第四条排除某类温病，能否推出禁止 | [上焦篇第四条](docs/研究/WB01A.md) · [两书中的湿温](docs/研究/X04.md) |
| 条件改变时，实脾和补脾为什么会有不同结论 | [脾旺例外与“此法”的回指](docs/研究/X01.md) |
| 两处五苓散是否同名、同味、同量 | [方名、组成和单位换算](docs/研究/X10.md) |
| 原读与校读怎样改变禁刺分支 | [第五禁刺原引与自注](docs/研究/X16.md) |
| 同一经名的血气多少能否跨篇统一 | [三张表与两种传本](docs/研究/X19.md) |
| 两方的主列一致能否通用后续条件 | [十枣汤的量词和次日条件](docs/研究/X20.md) |
| 两书肠胃分项之和为何比原总数多八分之一合 | [分项、总量与计量假设](docs/研究/X15.md) |

在项目根目录可直接查询已导出的数据。原词与逐字引文保留底本文字，概念显示、释义和结论均用简体。下列命令只读取本地 JSON。

```sh
python3 -B formal/tools/lookup.py --arithmetic
python3 -B formal/tools/lookup.py --batch X15
python3 -B formal/tools/lookup.py --line 温病条辨:97
python3 -B formal/tools/lookup.py --herb 猪苓
python3 -B formal/tools/lookup.py --id JG12B.5@9
python3 -B formal/tools/lookup.py --id JG12.2220.2
python3 -B formal/tools/lookup.py --unresolved
python3 -B formal/tools/lookup.py --global-overview
python3 -B formal/tools/lookup.py --state 三系同诊
python3 -B formal/tools/lookup.py --binding WB01F.2@1 --detail
python3 -B formal/tools/lookup.py --binding WB02A.4@29 --detail
python3 -B formal/tools/lookup.py --binding SH07A.46@6 --detail
python3 -B formal/tools/lookup.py --binding SH08C.1@10 --detail
python3 -B formal/tools/lookup.py --binding JG13.6@2 --detail
python3 -B formal/tools/lookup.py --binding JG17A.60@11 --detail
python3 -B formal/tools/lookup.py --binding JG17B.17@18 --detail
python3 -B formal/tools/lookup.py --pulse H2,H8
```

## 早期的五个专题

原有五题及其证明继续作为扩充时的对照。阅读可从[第一阶段研究总结](docs/第一阶段研究总结.md)开始，逐项要求见[项目任务书](docs/任务书.md)。

| 研究报告 | 可以复查的结论 | Lean |
| --- | --- | --- |
| [阳明病与正阳阳明](docs/阳明病与正阳阳明.md) | 在共同分类假设下，甲与丙容许相同的模型。乙、丁的区别实例对胃家实取值相反。 | [Yangming](formal/MedicalHarness/Yangming.lean) |
| [阳明病的时序](docs/阳明病的时序关系.md) | 第一日恶寒、第二日不恶寒可以同属一段病程。 | [Temporal](formal/MedicalHarness/Temporal.lean) |
| [治未病](docs/治未病的跨经典解释.md) | 已见肝病可与脾尚未受病并存。实与补的对应受例外范围影响。 | [Prevention](formal/MedicalHarness/Prevention.lean) |
| [温病规则与例外](docs/温病条辨的规则与例外.md) | 九类中四类明列纳入，四类明列排除，秋燥未提。排除本条不能单独推出禁令。 | [Exceptions](formal/MedicalHarness/Exceptions.lean) |
| [本草量词](docs/神农本草经的量词问题.md) | 下品 125 条中，68 条明记有毒，52 条记“無毒”，5 条未明记。 | [MateriaMedica](formal/MedicalHarness/MateriaMedica.lean) |

全书研究和首阶段五题共用[统一 JSON](data/medical-harness.json)。[字段说明](docs/形式化方法.md#json-导出)区分原文、假设、未记、否定及模型结果。所有结论仅针对所列底本与解释，临床疗效和用药安全需独立研究。

[证明推进计划](docs/五部经典形式化证明推进计划.md)列出分书范围和联合专题依赖。[全局一致性与数学化数据库实施计划](docs/全局一致性与数学化数据库实施计划.md)规定本轮 G0 至 G4 的验收口径。[全量形式化计划](docs/全量形式化计划.md)保留后续 Rust 对接安排。

## 复现

在项目根目录执行。上级目录名含半角冒号，Lean 会把绝对路径拆开。子 shell 内给出相对搜索路径，退出后不影响其他项目。

```sh
(
  set -e
  cd formal
  export LEAN_PATH=.lake/build/lib/lean
  mkdir -p .lake/tmp
  export TMPDIR="$PWD/.lake/tmp"
  lean --version
  lake --wfail build
  lake env leanchecker MedicalHarness
  lake env lean Audit.lean
  lake env lean --run Export.lean --check
)
```

[工具链](formal/lean-toolchain)固定为 Lean 4.28.0，仅用 Init 和 Std。[汇总模块](formal/MedicalHarness.lean)负责构建，[审计文件](formal/Audit.lean)列出定理的公理依赖。

末行只核对现有 JSON。要重新生成文件，在同一个子 shell 内把 `--check` 换成 `--write`。不带参数时，[导出入口](formal/Export.lean)把完整 JSON 写到标准输出。

若要一并核对各题公理依赖、条件表、原文回拼、错误对照和分批报告，在项目根目录执行 `python3 -B formal/tools/verify.py --reports`。辅助工具只用 Python 标准库，Lean 证明仍仅用 Init 和 Std。

另可核对本轮材料分类、原始说明、声明关联和最短表。候选整表、真实医案与全部读法的入口见[复算入口](docs/统一理论/候选合读与原表.md#复算入口)。

```sh
python3 -B formal/tools/unified_registry.py --check
python3 -B formal/tools/unified_bibliography.py --check
python3 -B formal/tools/unified_catalogue.py --check
python3 -B formal/tools/unified_domain.py --check
python3 -B formal/tools/unified_reading_family.py --witnesses --lean
```

## 原典

[`corpus/`](corpus/) 是语料库，存放 UTF-8 编码的经典原文。文件名用简体，正文沿用底本的繁体字和异体字。

| 文件 | 收录范围 |
| --- | --- |
| [黄帝内经](corpus/黄帝内经.txt) | 《素问》《灵枢》各 81 篇，含《素问遗编》两篇 |
| [难经](corpus/难经.txt) | 第一难至第八十一难 |
| [伤寒杂病论](corpus/伤寒杂病论.txt) | 宋本《伤寒论》10 卷 22 篇，与《金匮要略》25 篇合编 |
| [温病条辨](corpus/温病条辨.txt) | 原序、凡例、原病篇及正文 6 卷 |
| [神农本草经](corpus/神农本草经.txt) | 序录及上、中、下三品，共 365 条 |

## 查阅条文

例如，《伤寒论》〈辨阳明病脉证并治第八〉的[第 179、180 条](corpus/伤寒杂病论.txt#L765-L767)都用了“胃家實是也”。前一条说“正陽陽明”，后一条说“陽明之為病”。要判断两句话中的“是也”能否都按严格定义理解，先要读清各自的上下文。

在项目根目录运行以下命令，可以同时找到这两条原文。

```sh
grep -nE '^〔(179|180)〕' corpus/伤寒杂病论.txt
```

各书的版本来源、条号和整理细节见 [底本与整理记录](docs/底本与整理记录.md)。参与项目时请参阅 [AGENTS.md](AGENTS.md)。
