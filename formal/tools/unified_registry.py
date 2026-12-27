"""从题录、证据表和 Lean 实际引用合成查询。保留正文举证与证明项的不同身份。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from pathlib import Path
import json
import os
import re
import shlex
import subprocess

from lookup import claims, read_document, reference_keys, sources
from outline import FORMAL, ROOT

PREFIX = "MedicalHarness.Unified."
GUIDE = ROOT / "docs" / "统一理论" / "证明导读.md"
KINDS = ("原文关系", "原文异说", "版本异文", "注文分歧", "条件推论",
         "设例边界", "数学方法", "实录对照", "经验统计")
STATES = ("已证明", "已反驳", "前提不足", "前提矛盾", "验证未完成")
FIELDS = {"module", "chapter", "question", "status", "assumptions", "result",
          "proofs", "local", "sources", "limits"}
AXES = ("拼合", "投影", "恢复", "续接", "独立结构")
GROUPS = ("理论族与表示", "七分书与全表", "观察与跨书推论", "分类与辨证",
          "脉名与特征", "脏腑与病机", "时间与病程", "处置与传述",
          "经脉与计量", "方药与制法", "温病与鉴别", "输入与障碍",
          "人群与医案", "诊察与经验", "三方记录", "基本定理")


def require(ok, why):
    if not ok:
        raise ValueError(f"统一理论索引不合　{why}")


def rows(folder):
    for p in sorted((FORMAL / folder).glob("*.tsv")):
        for n, line in enumerate(p.read_text(encoding="utf8").splitlines(), 1):
            where = f"{p.relative_to(ROOT)}#L{n}"
            cells = line.split("\t")
            require(len(cells) == 7 and all(s.strip() for s in cells), where)
            yield p.stem, where, cells


def unpack(value):
    xs = value.split(",") if value != "-" else []
    require(len(xs) == len(set(xs)), ("重复定位", value))
    return xs


def full(name):
    return name if name.startswith("MedicalHarness.") else PREFIX + name


def reference(m, name):
    return PREFIX + m + "." + name


def questions():
    ordinal = Counter()
    for path in sorted((FORMAL / "unified").glob("*.json")):
        for n, row in enumerate(json.loads(path.read_text(encoding="utf8")), 1):
            key = f"新题/{path.stem}/{n}"
            require(row.keys() == FIELDS and row["status"] in STATES and
                    all(isinstance(row[k], str) and row[k].strip() for k in
                        ("module", "chapter", "question", "result")) and
                    all(isinstance(row[k], list) and all(isinstance(a, str) and a.strip() for a in row[k])
                        for k in ("assumptions", "proofs", "local", "sources", "limits")) and
                    all(row[k] for k in ("assumptions", "proofs", "limits")) and
                    (row["local"] or row["sources"]), key)
            m = row["module"]
            ordinal[m] += 1
            yield key, (m, str(ordinal[m])), row


def checked_command(command, name, index, question, original):
    # 逐条复现是显式的用户操作。这里只解析，任何 TSV 字段都不交给 shell。
    args = shlex.split(command)
    require(args[:2] == ["python3", "-B"] and len(args) >= 3 and
            re.fullmatch(r"formal/tools/(?:unified_[a-z0-9_]+|lookup)\.py", args[2]) and
            args[2] != "formal/tools/unified_registry.py" and (ROOT / args[2]).is_file() and
            all(k in {"--answer", "--book", "--brief", "--cases", "--check", "--compact",
                      "--detail", "--edition", "--history", "--id", "--name", "--priority",
                      "--proof", "--row", "--verify", "--witness", "--models", "--external",
                      "--projections", "--witnesses", "--lean"} for k in args[3:] if k.startswith("--")),
            command)
    if args[2].endswith("lookup.py"):
        require(len(args) == 6 and args[-1] == "--detail" and
                ((args[3] == "--proof" and args[4] in index and args[4].startswith(PREFIX + name + ".")) or
                 (args[3] == "--id" and original and args[4] == question)), command)


class Registry:
    def __init__(self, doc):
        g = doc["global"]
        self.sig, self.deps = g["signatures"], g["dependencies"]
        self.citations = g["citations"]
        self.locations = sources(doc)
        self.data, self.links, self.steps, self.runs = {}, {}, {}, defaultdict(list)
        original = claims(doc)
        ids, by_title = {}, {}
        for key, ix, x in questions():
            m = ix[0]
            chapter = x["chapter"]
            pp = [reference(m, p) for p in x["proofs"]]
            require(ix not in ids and (m, x["question"]) not in by_title and
                    (GUIDE.parent / chapter).is_file() and
                    all(p in self.sig and p in self.deps and
                        (self.sig[p]["file"] == f"formal/MedicalHarness/Unified/{m}.lean" or
                         Path(self.sig[p]["file"]).is_relative_to(f"formal/MedicalHarness/Unified/{m}"))
                        for p in pp), (key, pp, chapter))
            by_title[m, x["question"]] = ids[ix] = key
            self.data[key] = dict(x, proofs=pp)
        modules = {m for m, _ in ids}
        actual = {p.stem for p in (FORMAL / "MedicalHarness" / "Unified").glob("*.lean")}
        require(actual == modules, ("专章未登记", actual ^ modules))
        for key, f in original.items():
            require(key not in self.data and all(p in self.sig and p in self.deps for p in f["proofs"]), key)
            self.data[key] = dict(module=key.split(".")[0], chapter=None,
                                  question=f["question"], result=f["result"], assumptions=f["premises"],
                                  status=f["status"], local=sorted(reference_keys(f)), sources=f["evidence"],
                                  proofs=f["proofs"], readings=f.get("reading_cases", []))
        for folder in ("evidence", "evidence/classics"):
            for _, at, row in rows(folder):
                if folder.endswith("classics"):
                    key, kind, refs, text, premise, scope, axis = row
                    require(key in original and axis in AXES, at)
                else:
                    m, i, kind, refs, text, premise, scope = row
                    require((m, i) in ids, at)
                    key, axis = ids[m, i], None
                basis = unpack(refs)
                require(key not in self.links and kind in KINDS and
                        (basis or self.data[key]["sources"]) and
                        all(r in self.locations or r in self.citations
                            for r in basis + self.data[key]["local"]), (key, at))
                self.links[key] = dict(kind=kind, references=basis, evidence=text,
                                       reading=premise, limit=scope, location=at, axis=axis)
        require(self.links.keys() == self.data.keys(), ("未接题", self.links.keys() ^ self.data.keys()))
        for group, at, row in rows("derivations"):
            m, theorem, uses, domain, projection, target, why = row
            p, q = reference(m, theorem), full(uses)
            require(m in modules and m not in self.steps and 1 <= int(group) <= len(GROUPS)
                    and p in self.deps and q in self.deps[p]["uses"], ("证明中无此引用", at, p, q))
            self.steps[m] = dict(group=int(group), theorem=p, uses=q, domain=domain, projection=projection,
                                 target=target, why=why, location=at)
        require(modules == self.steps.keys(), ("未列推导", modules ^ self.steps.keys()))
        covered = set()
        for _, at, row in rows("derivations/runs"):
            m, question, command, excerpt, criterion, evidence, scope = row
            classic = question in original
            key = question if classic else by_title.get((m, question))
            require(key in self.data and self.data[key]["module"] == m and
                    all(r["command"] != command for r in self.runs[key]), ("题名或命令", at))
            checked_command(command, m, self.sig, question, classic)
            self.runs[key].append(dict(command=command, excerpt=excerpt, criterion=criterion,
                                       evidence=evidence, scope=scope, location=at))
            covered.add(m)
        require(modules <= covered, ("无复算入口", modules - covered))

    def path(self, starts, goal):
        """只从实际公开的证明引用走，单个定理无需人为指定一个总论祖先。"""
        queue = deque((p,) for p in starts)
        seen = set(starts)
        while queue:
            path = queue.popleft()
            if goal(path[-1]):
                return path
            for p in self.deps[path[-1]]["uses"]:
                if p not in seen:
                    seen.add(p)
                    queue.append((*path, p))
        return ()

    def refs(self, key):
        return set(self.data[key]["local"]) | set(self.links[key]["references"])

    def detail(self, key):
        rec = self.data[key]
        positions = {}
        for r in sorted(self.refs(key)):
            a = self.locations[r.split("@")[0]]
            value = dict(book=a["book"], chapter=a["chapter"], clause=a["clause"], line=a["line"])
            if "@" in r:
                item, = (x for x in a["items"] if x["id"] == r)
                value.update(item=item, binding=self.citations[r])
            else:
                value.update(text=a["text"], items=[x["id"] for x in a["items"]])
            positions[r] = value
        result = dict(id=key, question=rec, evidence=self.links[key], positions=positions,
                      proofs={p:dict(self.sig[p], **self.deps[p]) for p in rec["proofs"]},
                      runs=self.runs.get(key, []))
        if rec["chapter"]:
            result["representative_derivation"] = self.steps[rec["module"]]
        return result

    def find(self, *, key=None, module=None, source=None, proof=None, via=None, kind=None, law=None):
        refs = None
        if law is not None:
            refs = {k for k, v in self.citations.items() if law in v.get("laws", ())}
        for k, x in self.data.items():
            if key and key != k or module and x["module"] != module or kind and self.links[k]["kind"] != kind:
                continue
            if proof and full(proof) not in x["proofs"]:
                continue
            links = self.refs(k)
            if source and not any(s == source or s.split("@")[0] == source for s in links):
                continue
            if refs is not None and not refs.intersection(links):
                continue
            if via and not self.path(x["proofs"], lambda p: p == full(via)):
                continue
            yield k

    def totals(self):
        for classic in (True, False):
            keys = [k for k, x in self.data.items() if bool(x["chapter"]) != classic]
            print("原题" if classic else "统一研究", len(keys),
                  dict(Counter(self.data[k]["status"] for k in keys)),
                  dict(Counter(self.links[k]["kind"] for k in keys)))
        print("模块与实际引用", len(self.steps), "复算条目", sum(map(len, self.runs.values())))

    def replay(self, keys):
        """对指定题实际调用已登记的只读入口。共享命令只执行一次，各题分别核其输出。"""
        queue = defaultdict(list)
        for k in keys:
            for r in self.runs.get(k, ()):
                queue[r["command"]].append((k, r["excerpt"]))
        require(queue, "所选题目没有单列的复算命令，请查看同章其他问题或题内证明")
        work = FORMAL / ".lake" / "unified"
        work.mkdir(exist_ok=True, parents=True)
        env = dict(os.environ, TMPDIR=str(work), PYTHONDONTWRITEBYTECODE="1")
        env.setdefault("LEAN_NUM_THREADS", "2")
        for i, (command, group) in enumerate(queue.items(), 1):
            print(f"{i}/{len(queue)}", *(k for k,_ in group), command, flush=True)
            proc = subprocess.run(shlex.split(command), cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                                  text=True, encoding="utf8", capture_output=True)
            require(proc.returncode == 0, (command, proc.returncode, proc.stderr[-800:], proc.stdout[-800:]))
            for k, excerpt in group:
                require(excerpt in proc.stdout, (k, command, "预期原句未出现", excerpt, proc.stdout[-480:]))
        print("复算入口通过", len(queue), "个不同命令，按题计", sum(map(len,queue.values())), "项")

    def link(self, theorem):
        # 依赖关系取自证明项，导航另取当前源码的位置，允许文件按专题分卷。
        path, line = self.locations_lean[theorem]
        return f"[{theorem.removeprefix(PREFIX)}](../../{path.relative_to(ROOT)}#L{line})"

    def guide(self):
        from register import public_names
        self.locations_lean = public_names(sorted((FORMAL / "MedicalHarness").rglob("*.lean")))
        names = {}
        for rec in self.data.values():
            if rec["chapter"]:
                m = rec["module"]
                if m not in names or self.steps[m]["theorem"] in rec["proofs"]:
                    names[m] = rec["chapter"]
        examples = {}
        for key, tests in self.runs.items():
            examples.setdefault(self.data[key]["module"], tests[0]["location"])
        lines = [
            "# 证明导读",
            "",
            "[总论](总论.md) · [原文与学说总目](理论与文献总目.md) · [检索与核对程序](../../formal/tools/unified_registry.py)",
            "",
            "读一项结论，可以先问它把哪些对象放在一起，保留了哪些信息，想从中读回什么。下表每个专题选一处实际的定理引用，"
            "箭头从使用者指向所用声明。两端均能进入 Lean 源码。只列一条边，完整依赖可继续沿证明项查询。"
            "每章还有独立需要的算术、次序或构造证明，未强行归为三个一般判据的推论。",
            "",
            "“复算”打开该章一道题的命令、关键输出、原文和假设。查询分开显示原题登记的来源和补充举证的材料。"
            "前者决定原题的证明范围，后者不自动增加规则。原典有异说、同篇有异本、注家分歧与设例反证分别检索。",
            "",
            "在项目根目录运行下列查询。`--proof` 只查题内明列的声明，`--via` 还沿 Lean 实际引用追溯。"
            "`--law` 只取直接列明该律分项的题，不能把同一行的其他语词一并归给这条律。",
            "",
            "```sh",
            "python3 -B formal/tools/unified_registry.py --source LS64.23 --detail --limit 1",
            "python3 -B formal/tools/unified_registry.py --law 3037",
            "python3 -B formal/tools/unified_registry.py --proof Core.context_iff",
            "python3 -B formal/tools/unified_registry.py --via Core.context_iff",
            "python3 -B formal/tools/unified_registry.py --kind 原文异说 --limit 0",
            "python3 -B formal/tools/unified_registry.py --module Measurement --detail --limit 1",
            "python3 -B formal/tools/lookup.py --id 新题/foundations/4 --detail",
            "```",
            "",
            "用同版全局数据[重建并验收](../../README.md#从仓库复现)后，可先复算经脉与计量专题，再重放全部登记的命令。"
            "共用同一命令的题只运行一次，逐题核对退出状态与预期原句。该检查覆盖表中登记的计算，与工程的内核检查分开。",
            "",
            "```sh",
            "python3 -B formal/tools/unified_registry.py --check",
            "python3 -B formal/tools/unified_registry.py --replay --module Measurement",
            "python3 -B formal/tools/unified_registry.py --replay",
            "```",
            "",
            "按题列的证据身份是人工判读。一个原段可被多题复用，题目数不能用作独立异说或医案数。"
            "原题标注的拼合、投影、恢复、续接或独立结构是阅读分类，只有程序从 Lean 声明取到的引用才算形式依赖。",
            "",
            "## 原题怎样接入",
            "",
            "| 七分书及跨书 | 原题 | 例题 | 复算 |",
            "| --- | ---: | --- | --- |",
        ]
        for prefix, book in (("SW","素问"), ("LS","灵枢"), ("NJ","难经"), ("SH","伤寒论"),
                             ("JG","金匮要略"), ("WB","温病条辨"), ("BC","神农本草经"), ("X","跨书")):
            size = sum(1 for k, x in self.data.items() if not x["chapter"] and k.startswith(prefix))
            tests = [k for k in self.runs if k.startswith(prefix)]
            require(tests, book)
            links = "、".join(f"[{k}](../../{self.runs[k][0]['location']})" for k in tests)
            lines.append(f"| {book} | {size} | {self.data[tests[0]]['question']} | {links} |")
        for i in (16, *range(1,16)):
            lines.extend(["", "## " + GROUPS[i-1], "",
                          "| 章与复算 | 允许对象及读法 | 可见资料 → 问题 | 证明怎样连接 |",
                          "| --- | --- | --- | --- |"])
            for m, r in self.steps.items():
                if r["group"] != i:
                    continue
                title = names[m].removesuffix(".md")
                ident = f"[{m}]({names[m]})" if i in (15,16) else f"[{title}]({names[m]})"
                if i in (15,16):
                    ident += " " + title
                note = r["why"].replace("|", "&#124;")
                lines.append(f"| {ident} [复算](../../{examples[m]}) | {r['domain']} | "
                             f"{r['projection']} → {r['target']} | {note} "
                             f"{self.link(r['theorem'])} → {self.link(r['uses'])} |")
        return "\n".join(lines) + "\n"


def review(doc, write=False):
    reg = Registry(doc)
    text = reg.guide()
    if write:
        GUIDE.write_text(text, encoding="utf8")
    require(GUIDE.read_text(encoding="utf8") == text, "证明导读须随声明位置和推导一同更新")
    reg.totals()
    return reg


def display(reg, k, detail=False, via=None):
    x, tag = reg.data[k], reg.links[k]
    print(k, x["status"], tag["kind"], tag["axis"] or x["module"], x["question"])
    print(" ", x["result"])
    if via:
        print("  引用", " → ".join(reg.path(x["proofs"], lambda p:p == full(via))))
    if detail:
        print(json.dumps(reg.detail(k), ensure_ascii=False, indent=2))


def main():
    p = ArgumentParser(description=__doc__)
    actions = p.add_mutually_exclusive_group()
    actions.add_argument("--write", action="store_true", help="生成证明导读并回读")
    actions.add_argument("--check", action="store_true", help="核对题、证据、出处、证明依赖和导读")
    actions.add_argument("--replay", action="store_true", help="运行指定题目的复算入口，未筛选时串行运行全表")
    p.add_argument("--id", help="原题或新题标识，与学说与文献总目一致")
    p.add_argument("--module", help="原题批号或新题模块名")
    p.add_argument("--source", help="精确分项键，给原行键可连同其分项一起查")
    p.add_argument("--law", type=int, help="仅找直接列明该律分项的题，不把整行其他词算入")
    p.add_argument("--proof", help="题内明列的声明，可省 MedicalHarness.Unified. 前缀")
    p.add_argument("--via", help="经实际引用能到达该声明的题，含声明自身")
    p.add_argument("--kind", choices=KINDS)
    p.add_argument("--detail", action="store_true")
    p.add_argument("--limit", type=int, default=12, help="0 显示全部")
    a = p.parse_args()
    if a.limit < 0:
        p.error("显示数不得小于零")
    q = dict(key=a.id, module=a.module, source=a.source, law=a.law, proof=a.proof, via=a.via, kind=a.kind)
    doc = read_document()
    reg = review(doc, a.write) if a.check or a.write else Registry(doc)
    if a.replay:
        reg.replay(reg.find(**q))
        return
    if not any(t is not None for t in q.values()):
        if not (a.check or a.write):
            reg.totals()
        return
    keys = list(reg.find(**q))
    if not keys:
        p.exit(1, "未命中。不能据此断定原典无此材料。\n")
    for k in keys[:a.limit or None]:
        display(reg, k, a.detail, a.via)
    print("命中", len(keys))


if __name__ == "__main__":
    main()
