"""单诊有号证据查询。只读正式整表，逐项核对一份新列及撤项见证。"""
import argparse
from collections import deque
from functools import cached_property
import json
import sys

from global_closure import accepted
from global_conflicts import legal, relevant
from global_ledger import require
from global_math import CONFIGS
from global_named import joined
from global_program import TOPIC, sign
from global_regions import change
from global_solver_options import _fan, _options, _structure
from global_solver_provenance import grouping
from global_solver_trials import _audit, _solve
from global_witness import check_expanded, expand
from lookup import read_document


HISTORY = {"history", "pulse_history", "before", "order", "reaction", "happened",
           "response", "follow_up", "exposure", "time", "treatment_window"}
SUPPLEMENT = {"observed", "observed_on", "pulse_feature", "exam"} | HISTORY
MODES = {"advised", "permitted", "forbidden", "required", "indication", "general_advice"}
LIMIT = ("只验同一人同诊、原有病史实参与离散条件。未解专门数值、连续时轴、多诊或多病程。"
         "许可、建议和禁令是所选读法的形式判断，不提供处方或临床建议。")


class InputError(ValueError):
    def __init__(self, reason, status="invalid_input"):
        self.status = status
        super().__init__(reason)


def unique(pairs):
    result = {}
    for k, v in pairs:
        if k in result:
            raise InputError("重复字段 " + k)
        result[k] = v
    return result


def parse(data, atoms):
    if type(data) is not dict:
        raise InputError("需一份 JSON 对象")
    fields = ("observations", "history", "assumptions", "ask")
    extra = data.keys() - set(fields) - {"readings", "together"}
    if extra:
        raise InputError("未支持字段 " + ", ".join(sorted(extra)), "unsupported")
    readings = data.get("readings", ["joint"])
    if (type(readings) is not list or not readings or
            any(x not in (*CONFIGS, "indication") for x in readings) or
            len(set(readings)) != len(readings)):
        raise InputError("readings 须列出不重复的 original、adopted、joint、strict 或 indication")

    def row(xs, key):
        if type(xs) is not list or any(type(x) is not int or not 0 < abs(x) < len(atoms) for x in xs):
            raise InputError(key + " 须为原表非零有号原子编号数组")
        return list(dict.fromkeys(xs))
    case = {k: row(data.get(k, []), k) for k in fields}
    together = data.get("together", [])
    if type(together) is not list or any(not x for x in together):
        raise InputError("together 的每项须为一组非空有号编号")
    case.update(together=[row(xs, "together") for xs in together], readings=readings)
    if any(atoms[abs(x)][0] not in HISTORY for x in case["history"]):
        raise InputError("history 只收已标明病史或次序的原子。原表的其余条件放 observations，不能借字段改时点")
    return case


def shrink(values, fails):
    """只在固定、单调的约束下删项。得到一组包含极小集。"""
    current = set(values)
    for x in sorted(values):
        if fails(current - {x}):
            current.remove(x)
    return current


class Corpus:
    def __init__(self):
        doc = read_document()
        self.g = joined(doc["global"])
        self.p = self.g["program"]
        self.locations = {r["key"]: r for r in doc["research"]["locations"]}
        self.readings = {r["id"]: r for r in doc["research"]["readings"]}
        self.links = {r["id"]: r for r in self.g["correspondences"]}

    def origin(self, ref):
        kind, _, name = ref.partition("/")
        if kind == "link":
            link = self.links[name]
            return dict(kind=kind, items=link["sources"], link=link)
        if kind == "shared":
            record = self.p["shared"][name]
            return dict(kind=kind, items=record["sites"], shared=record)
        if kind in ("chain", "options"):
            return dict(kind=kind, items=name.split("~"))
        if ref in ("norms", "strict_order"):
            return dict(kind=ref, items=[])
        require(ref in self.g["citations"], ("来源未定位", ref))
        return dict(kind="item", items=[ref])

    def item(self, key, cfg):
        loc = self.locations[key.partition("@")[0]]
        item, = [x for x in loc["items"] if x["id"] == key]
        require(item["quote"] == loc["text"][item["start"]:item["end"]], ("短引有异", key))
        cite = self.g["citations"][key]
        branch = "original" if cfg == "original" else "selected"
        path = (["parameters", key, branch] if branch in self.g["parameters"].get(key, {})
                else ["formulae", cite["formula"]])
        return {**{k: loc[k] for k in ("book", "chapter", "clause", "line", "role")},
                **{k: item[k] for k in ("start", "end", "quote", "layer", "speaker", "mode")},
                "formula_path": path, "use": cite["use"],
                "readings": self.g["reading_map"]["items"].get(key, [])}

    def find(self, text):
        atoms = self.p["atoms"]
        if text in self.g["citations"]:
            rules = {j: dict(body=xs, head=y, kind=kind,
                             readings=[cfg for i, cfg in enumerate(CONFIGS)
                                       if refs[text] & (1 << i)])
                     for j, (xs, y, kind, refs) in enumerate(self.p["laws"]) if text in refs}
            used = {abs(x) for r in rules.values() for x in [*r["body"], r["head"]] if x}
            return dict(item=text, source=self.item(text, "joint"), rules=rules,
                        atoms={x: atoms[x] for x in sorted(used)}, limit=LIMIT)
        term, positive = sign(text)
        matches = {}
        for i, a in enumerate(atoms[1:], 1):
            if a == list(term):
                matches[i] = i if positive else -i
            elif text == str(i) or text in json.dumps(a, ensure_ascii=False):
                matches[i] = None
        hits = {i: dict(term=atoms[i], observed_match=v, external={}) for i, v in matches.items()}
        for cfg in CONFIGS[:3]:
            ext = relevant(self.p["laws"], self.g["profiles"][cfg]["active"])[0]
            for i, hit in hits.items():
                hit["external"][cfg] = [x for x in (i, -i) if x in ext]
        return dict(matches=hits, limit=LIMIT)

    def run(self, data):
        case = parse(data, self.p["atoms"])
        results = {}
        for reading in case["readings"]:
            cfg = "joint" if reading == "indication" else reading
            meta = self.g["joint_witness"]["profiles"][cfg]
            if meta["overall"] != "model":
                results[reading] = dict(status="no_common_model", blocked_by=meta["blocked_by"])
                continue
            results[reading] = Diagnosis(self, cfg, reading).answer(case)
        return dict(format="unified_case/1", limit=LIMIT, case=case, results=results)


class Diagnosis:
    def __init__(self, corpus, cfg, reading):
        self.corpus, self.cfg = corpus, cfg
        g = corpus.g
        self.mask = 1 << CONFIGS.index(cfg)
        self.p, edits = corpus.p, []
        if reading == "indication":
            self.p, _, _, meta = change(g, "components")
            edits = meta["edits"]
            require({j for _, j, _, _ in edits} == {25168, 25170}, "指征试读波及其他判断")
        self.atoms, self.laws = self.p["atoms"], self.p["laws"]
        self.active = list(accepted(self.laws, cfg))
        require(self.active == g["profiles"][cfg]["active"] and
                all(self.laws[j][0] for j in self.active), "配置或非空前件检查失败")
        self.indices = set(self.active)
        self.external = relevant(self.laws, self.active)[0]
        self.fan = _fan(self.laws, self.active)
        self.options, _, blocks = _options(self.p, cfg, self.active, None)
        _structure(self.p, self.active, self.options, blocks)
        require(all(self.atoms[a][0] not in ("formulation", "time", "before") for a in blocks),
                "析取选择可能影响输入的方次或日序")
        clinical = g["clinical"]["profiles"][cfg]
        shared = g["instantiation"]["profiles"][cfg]["shared"]
        self.fixed = set(clinical["common"])
        self.shared = set(g["instantiation"]["shared_atoms"])
        self.person = clinical["topic"]
        self.background = self.fixed | {self.person}
        main = g["joint_witness"]["profiles"][cfg]["common_model"]
        require(shared["extension"] and self.fixed == set(shared["forced_or_selected"]) ==
                set(main["common"]) and self.atoms[self.person] == list(TOPIC) and
                self.person in self.external and not self.shared.intersection(blocks),
                "同诊身份、公共量或析取候选不符")
        product = g["open_models"]["product"]
        require(product["fixed_projection"] == main["choice_branch"], "读法位置不一致")
        count = check_expanded(g, cfg)
        require(count == main["total_facts"], "规定列与已验共同见证不一致")
        if edits:
            # 换读法后重新计算所有规定列，不能只改单诊一列。
            ids, p, _ = expand(g, cfg)
            inputs = [sorted(self.fixed | set(xs)) for xs in p["inputs"]]
            plan = _solve(self.p, self.active, inputs, cfg)
            _audit(self.p, self.active, dict(plan, inputs=inputs), cfg)
            require(ids == main["columns"] and not plan["bad"] and
                    all(self.same_fixed(m) for m in plan["model"]), "试读未保留共同见证")
            count = sum(map(len, plan["model"]))
        self.info = dict(profile=cfg, patient=self.person, fixed=sorted(self.fixed),
                         shared=sorted(self.shared), required_columns=len(main["columns"]),
                         checked_facts=count, active_laws=len(self.active), option_count=len(self.options),
                         external_size=len(self.external), edits=edits,
                         fixed_readings=dict(zip(product["coordinates"], main["choice_branch"])))

    def same_fixed(self, m):
        return {x for x in m if abs(x) in self.shared} == self.fixed

    @cached_property
    def groups(self):
        active, groups, owners, rows = grouping(self.p, self.cfg, self.corpus.g["citations"])
        require(active == self.active, "分组依据与当前配置不合")
        return groups, owners, {k: dict(sources=refs, parameters=extra) for k, _, refs, extra in rows}

    def solve(self, facts, omit=(), selected=None):
        """正向闭包及全阻断证书。omit 仅禁止列中出现某个有号值。"""
        seed = self.background | facts
        known = set(seed)
        pending = deque(sorted(seed))
        fired, steps, denied = set(), [], []
        while pending:
            for j in self.fan.get(pending.popleft(), ()):
                if j in fired or (selected is not None and j not in selected):
                    continue
                need, head = self.laws[j][:2]
                if not known.issuperset(need):
                    continue
                fired.add(j)
                if not head:
                    denied.append(j)
                elif head not in known:
                    known.add(head)
                    pending.append(head)
                    steps.append(j)
        reasons = [dict(kind="denial", law=j) for j in sorted(denied)]
        reasons.extend(dict(kind="opposite", atom=x) for x in sorted(known) if x > 0 and -x in known)
        reasons.extend(dict(kind="absent", literal=x) for x in sorted(known.intersection(omit)))
        reasons.extend(dict(kind="fixed", literal=x) for x in sorted(known - self.fixed)
                       if abs(x) in self.shared)
        if not reasons and not legal(self.atoms, known):
            reasons.append(dict(kind="binding"))
        choices = {}
        for i, o in self.options.items():
            if o["trigger"] not in known or (selected is not None and o["denial"] not in selected):
                continue
            free = [a for a, b in o["members"] if b not in known and -a not in known and a not in omit]
            choices[i] = free
            if not free:
                reasons.append(dict(kind="no_member", option=i))
        record = dict(input=sorted(facts), omit=sorted(omit), trace=steps, fired=sorted(fired),
                      available=choices)
        if reasons:
            return dict(record, status="incompatible", reasons=reasons)
        # _structure 已核查候选互不阻挡，也不能生成下一条可触发的律。
        model = set(known)
        chosen = {}
        for i, free in choices.items():
            chosen[i] = next((a for a in free if a in model), free[0])
            model.add(chosen[i])
        return dict(record, status="model", model=sorted(model), chosen=chosen)

    def checked_row(self, facts, omit=(), selected=None):
        row = self.solve(facts, omit, selected)
        self.terms.update(facts)
        self.terms.update(omit)
        self.used.update(row["fired"])
        self.used_options.update(row["available"])
        if row["status"] == "incompatible":
            self.replay_conflict(row, selected)
        else:
            model = set(row["model"])
            require(legal(self.atoms, model) and self.same_fixed(model) and model.isdisjoint(omit)
                    and model >= facts | self.background, "见证改变了输入、同诊条件或公共量")
            if selected is None:
                self.checked.append(row)
            else:
                for j in selected:
                    need, head = self.laws[j][:2]
                    require(not model.issuperset(need) or head in model, ("撤项回代失败", j))
                for o in self.options.values():
                    if o["denial"] in selected and o["trigger"] in model:
                        require(any(a in model and b not in model for a, b in o["members"]),
                                ("撤项后析取阻断", o["source"]))
        return row

    def replay_conflict(self, row, selected):
        """从原输入重放推理次序。逐项检查拒绝、明否、缺项及析取各支的阻挡。"""
        live = self.background | set(row["input"])
        omit = set(row["omit"])
        enabled = self.indices if selected is None else selected
        for j in row["trace"]:
            xs, y = self.laws[j][:2]
            require(j in enabled and y and y not in live and live.issuperset(xs), ("推导次序错误", j))
            live.add(y)
        require(row["reasons"], "反证无终点")
        for reason in row["reasons"]:
            kind = reason["kind"]
            if kind == "denial":
                j = reason["law"]
                ok = j in enabled and not self.laws[j][1] and live.issuperset(self.laws[j][0])
            elif kind == "opposite":
                x = reason["atom"]
                ok = {x, -x} <= live
            elif kind == "absent":
                ok = reason["literal"] in live & omit
            elif kind == "fixed":
                x = reason["literal"]
                ok = x in live - self.fixed and abs(x) in self.shared
            elif kind == "binding":
                ok = not legal(self.atoms, live)
            else:
                o = self.options[reason["option"]]
                ok = (kind == "no_member" and o["denial"] in enabled and o["trigger"] in live and
                      all(a in omit or -a in live or b in live for a, b in o["members"]))
            require(ok, ("反证未成立", reason))

    def support(self, row):
        """挑一个矛盾终点，沿已重放的推导反查支持，随后仍用完整规则试删。"""
        end = row["reasons"][0]
        kind = end["kind"]
        extra = set()
        if kind == "denial":
            extra.add(end["law"])
            pending = set(self.laws[end["law"]][0])
        elif kind == "opposite":
            pending = {end["atom"], -end["atom"]}
        elif kind in ("absent", "fixed"):
            pending = {end["literal"]}
        elif kind == "no_member":
            o = self.options[end["option"]]
            extra.add(o["denial"])
            pending = {o["trigger"]} | {x for a, b in o["members"] for x in (-a, b)}
        else:
            return set(row["input"]), set(row["trace"])
        for j in reversed(row["trace"]):
            xs, y = self.laws[j][:2]
            if y in pending:
                pending.remove(y)
                pending.update(xs)
                extra.add(j)
        return pending.intersection(row["input"]), extra

    def core(self, row, omit):
        """先固定整表，再以同一极小输入抽取一组完整语义组。每次撤项均从头求解。"""
        def bad(xs, laws=None):
            return self.solve(xs, omit, laws)["status"] == "incompatible"
        small = shrink(self.support(row)[0], bad)
        proof = self.checked_row(small, omit)
        require(proof["status"] == "incompatible", "退缩后反证失效")
        fixed_drops = {x: self.checked_row(small - {x}, omit) for x in sorted(small)}
        groups, owners, origins = self.groups
        needed = self.support(proof)[1]

        def expand_groups(gs):
            return {j for k in gs for j in groups[k]}
        initial = {min(owners[j]) for j in needed}
        selected = shrink(initial, lambda gs: bad(small, expand_groups(gs)))
        rules = expand_groups(selected)
        self.used.update(rules)
        both = self.checked_row(small, omit, rules)
        drop_input = {x: self.checked_row(small - {x}, omit, rules) for x in sorted(small)}
        drop_group = {k: self.checked_row(small, omit, expand_groups(selected - {k}))
                      for k in sorted(selected)}
        require(both["status"] == "incompatible" and all(
            r["status"] == "model" for drops in (fixed_drops, drop_input, drop_group)
            for r in drops.values()), "反证或逐撤见证不成立")
        return dict(full=dict(proof=proof, drop_input=fixed_drops),
                    grouped=dict(proof=both, groups={k: list(groups[k]) for k in sorted(selected)},
                                 origins={k: origins[k] for k in sorted(selected) if k in origins},
                                 drop_input=drop_input, drop_group=drop_group))

    def trial(self, facts, omit=()):
        row = self.checked_row(facts, omit)
        if row["status"] == "incompatible":
            row["core"] = self.core(row, omit)
        return row

    def question(self, facts, q):
        tests = dict(positive=self.trial(facts | {q}), negative=self.trial(facts | {-q}),
                     neither=self.trial(facts, {q, -q}))
        feasible = [k for k, r in tests.items() if r["status"] == "model"]
        require(feasible, "三种读数均失败，与已有见证冲突")
        state = {"positive": "forced", "negative": "forced_opposite", "neither": "both_excluded"}
        return dict(query=q, feasible=feasible, excluded=[k for k in tests if k not in feasible],
                    supplied=q if q in facts else -q if -q in facts else None, tests=tests,
                    status=state[feasible[0]] if len(feasible) == 1 else "insufficient")

    def annotate(self, result):
        rules, references, sources, decisions = {}, {}, {}, {}
        for i in self.used_options:
            self.used.add(self.options[i]["denial"])
        for j in sorted(self.used):
            need, head, kind, refs = self.laws[j]
            live = [k for k, mask in refs.items() if mask & self.mask]
            rules[j] = dict(body=need, head=head, kind=kind, refs=live)
            self.terms.update(need)
            if head:
                self.terms.add(head)
            for ref in live:
                if ref not in references:
                    references[ref] = self.corpus.origin(ref)
                for key in references[ref]["items"]:
                    if key not in sources:
                        sources[key] = self.corpus.item(key, self.cfg)
                        for rid in sources[key]["readings"]:
                            decisions[rid] = self.corpus.readings[rid]
        options = {i: self.options[i] for i in sorted(self.used_options)}
        for o in options.values():
            self.terms.update(x for pair in o["members"] for x in pair)
        index = sorted({abs(x) for x in self.terms})
        return dict(result, rules=rules, references=references, sources=sources, decisions=decisions,
                    options=options, atoms={x: self.atoms[x] for x in index})

    def answer(self, case):
        self.used = {j for _, j, _, _ in self.info["edits"]}
        self.used_options = set()
        self.terms = set(self.background)
        self.checked = []
        facts = set(case["observations"] + case["history"])
        extra = set(case["assumptions"])
        outside = facts - self.external
        unknown = {x for x in extra if -x not in self.external or x in self.external or
                   self.atoms[abs(x)][0] not in SUPPLEMENT}
        if outside or unknown:
            return dict(self.info, status="invalid_input", outside_external=sorted(outside),
                        invalid_assumptions=sorted(unknown))
        facts = (facts | extra) - {self.person}
        if not legal(self.atoms, facts | self.background):
            bad = shrink(facts, lambda s: not legal(self.atoms, s | self.background))
            return dict(self.info, status="invalid_input", binding_conflict=sorted(bad),
                        atoms={abs(x): self.atoms[abs(x)] for x in sorted(bad)})
        base = self.trial(facts)
        result = dict(self.info, status=base["status"], base=base)
        if base["status"] == "model":
            result["answers"] = [self.question(facts, q) for q in case["ask"]]
            result["together"] = [dict(trial=xs, result=self.trial(facts | set(xs)))
                                  for xs in case["together"]]
            # 对所有有据语气分别列出强制判断和真析取中尚可另选的成员。
            forced = self.background | facts | {self.laws[j][1] for j in base["trace"]}
            targets = {abs(q) for q in case["ask"]}
            targets.update(abs(x) for xs in case["together"] for x in xs)
            for i, o in self.options.items():
                if any(x in targets for x, _ in o["members"]):
                    self.used_options.add(i)
                    targets.add(abs(o["trigger"]))
            # 列出当前读法下的直接来源，包括未满足者。这里只标记闭包所缺的项。
            candidates = {}
            for j in self.active:
                need, head = self.laws[j][:2]
                if abs(head) in targets:
                    self.used.add(j)
                    candidates[j] = sorted(set(need) - forced)
            result["candidate_gaps"] = candidates
            forced.update(xs[0] for xs in base["available"].values() if len(xs) == 1)
            possible = {x for xs in base["available"].values() for x in xs} - forced
            result["modes"] = {
                k: {m: sorted(x for x in xs if self.atoms[abs(x)][0] == m) for m in sorted(MODES)}
                for k, xs in (("forced", forced), ("optional", possible))}
        if self.checked:
            # 独立逐律回代整批见证，包括每一份撤输入、试加肯否、两边都不取的模型。
            _audit(self.p, self.active, dict(bad=[], model=[r["model"] for r in self.checked],
                   inputs=[sorted(set(r["input"]) | self.background) for r in self.checked]), self.cfg)
        return self.annotate(result)


def controls(corpus):
    """先对照同诊原列，再查新增的反事实、真析取及逐项撤除。"""
    from global_clinical import unpack

    d = Diagnosis(corpus, "joint", "joint")
    old = unpack(corpus.g, "joint")
    models, inputs = [], []
    for i, (row, original) in enumerate(zip(old["inputs"], old["model"])):
        result = d.solve(set(row))
        require(result.get("model", []) == original, ("同诊列与原模型不合", i))
        if original:
            inputs.append(row)
            models.append(result["model"])
        else:
            d.replay_conflict(result, None)
    _audit(d.p, d.active, dict(inputs=inputs, model=models, bad=[]))
    require((len(old["inputs"]), len(models)) == (10577, 10571), "同诊列口径变化")

    def run(**case):
        return d.answer(parse(case, d.atoms))
    def outcomes(result):
        return [a["feasible"] for a in result["answers"]]
    yes, no, open_ = ["positive"], ["negative"], ["positive", "negative", "neither"]
    require(outcomes(run(ask=[6434])) == [open_] and
            outcomes(run(observations=[-6434], ask=[6434])) == [no], "未记与明否混淆")
    for case in (dict(observations=[1469, -1469]), dict(history=[44649, 45773]),
                 dict(observations=[34667])):
        require(run(**case)["status"] == "invalid_input", ("不合法输入获准", case))
    prior = run(history=[35942], observations=[33721, 35215, 35943], ask=[33957, 33816, 34667])
    require(outcomes(prior) == [yes, open_, ["negative", "neither"]], "病史移至本诊或未取当明否")
    for order, expected in ((44649, [yes, open_]), (45773, [open_, yes])):
        require(outcomes(run(history=[order], observations=[2971, 6434], ask=[44648, 45772]))
                == expected, "次序不分")
    row = run(observations=[2415], ask=[3786, 3787, 1628], together=[[-3787, -1628]])
    require(outcomes(row) == [yes, open_, open_] and
            row["together"][0]["result"]["status"] == "incompatible" and
            {3787, 1628} <= set(row["modes"]["optional"]["permitted"]), "误取析取或拼用两份见证")
    data = dict(observations=[3289, 36411, 34120], ask=[34667, 33957])
    conflict = run(**data)["base"]["core"]
    require(set(conflict["full"]["drop_input"]) == {3289, 36411} and
            {j for xs in conflict["grouped"]["groups"].values() for j in xs} == {25168, 25543, 53688},
            "脉浮咽干的反证不符")
    contrast = corpus.run(dict(data, readings=["indication", "strict"]))["results"]
    require(outcomes(contrast["indication"]) == [["negative", "neither"], yes] and
            contrast["strict"]["status"] == "no_common_model", "读法对照失效")
    return dict(status="checked", clinical_columns=len(old["inputs"]), models=len(models),
                contradictory=len(old["inputs"]) - len(models), active_laws=len(d.active),
                options=len(d.options), required_columns=d.info["required_columns"])


def brief(data):
    for key, r in data["results"].items():
        if r["status"] == "model":
            answers = [{k: a[k] for k in ("query", "supplied", "status", "feasible")} for a in r["answers"]]
            together = [{"trial": t["trial"], "status": t["result"]["status"]} for t in r["together"]]
            data["results"][key] = dict(status=r["status"], modes=r["modes"], answers=answers,
                                        together=together)
        elif r["status"] == "incompatible":
            proof = r["base"]["core"]["grouped"]
            data["results"][key] = dict(status=r["status"], input=proof["proof"]["input"],
                                        groups=proof["groups"], reasons=proof["proof"]["reasons"])
    data["format"] = "unified_case/brief"
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_mutually_exclusive_group(required=True)
    cmd.add_argument("--case", metavar="JSON", help="单诊对象。用 - 读取标准输入")
    cmd.add_argument("--find", metavar="术语或分项", help="查原子编号、类型、可外给的方向或分项的原律")
    cmd.add_argument("--replay", action="store_true", help="从标准输入读完整结果，重算并逐字段比较")
    cmd.add_argument("--check", action="store_true", help="核对同诊原列、病史、析取、撤项及异读")
    parser.add_argument("--brief", action="store_true", help="仅用于 --case，省去完整证书")
    args = parser.parse_args()
    try:
        if args.brief and args.case is None:
            raise InputError("--brief 仅用于 --case")
        if args.check:
            result = controls(Corpus())
        elif args.find is not None:
            if not args.find.strip():
                raise InputError("检索词不可为空")
            result = Corpus().find(args.find)
        else:
            data = json.loads(sys.stdin.read() if args.replay or args.case == "-" else args.case,
                              object_pairs_hook=unique)
            if args.replay:
                if type(data) is not dict or "case" not in data:
                    raise InputError("缺少单诊输入")
                fresh = Corpus().run(data["case"])
                if json.dumps(data, sort_keys=True) != json.dumps(json.loads(json.dumps(fresh)), sort_keys=True):
                    raise InputError("与重算结果不符", "replay_mismatch")
                result = dict(status="replayed", results={k: v["status"] for k, v in fresh["results"].items()})
            else:
                result = Corpus().run(data)
                if args.brief:
                    result = brief(result)
    except (InputError, json.JSONDecodeError) as e:
        result = dict(status=getattr(e, "status", "invalid_input"), reason=str(e), limit=LIMIT)
    except (ValueError, OSError, KeyError, IndexError, RecursionError) as e:
        result = dict(status="undetermined", reason=str(e), limit=LIMIT)
    print(json.dumps(result, ensure_ascii=False, separators=(",", ":"), allow_nan=False))
    if result.get("status") == "undetermined":
        return 3
    if result.get("status") in ("invalid_input", "unsupported", "replay_mismatch") or (
            "case" in result and any(r["status"] == "invalid_input" for r in result["results"].values())):
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
