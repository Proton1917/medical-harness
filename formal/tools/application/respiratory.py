"""只汇总 LEAF 六份结构化特征表，不保留记录键、个案标签或向量。"""
import argparse
from collections import Counter, defaultdict
import csv
import io
from itertools import combinations
import json
from math import sqrt
from pathlib import Path
from statistics import NormalDist
import subprocess
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "formal/application/respiratory.json"
REPORT = ROOT / "docs/应用研究/呼吸病证型结果.md"
URL = "https://zenodo.org/api/records/22994254/files/LEAF_code.zip/content"
ROUTES = {"Q": "qwen25-14b", "P": "phi-4", "B": "biancang-7b"}
SIZES = {"train": 2602, "heldout": 651}
VIEWS = {"症状": slice(0, 35), "规则": slice(35, 78), "合并": slice(None)}


def verify(test, context):
    if not test:
        raise ValueError(context)


def compress(c):
    return [[*key, count] for key, count in sorted(c.items())]


def read_csv(z, name):
    path = "LEAF/data/" + name + ".csv"
    verify(z.getinfo(path).file_size < 700000, "超出预设表大小")
    with z.open(path) as f:
        yield from csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig"))


def read_release():
    data = subprocess.check_output(["curl", "-fsSL", "--max-time", "45", "--max-filesize",
                                    "300000", URL])
    with ZipFile(io.BytesIO(data)) as z:
        verify("CC BY-NC-SA 4.0" in z.read("LEAF/README.md").decode(), "数据许可已更改")
        split = {}
        for row in read_csv(z, "split_assignment"):
            key = row["user_id"]
            verify(key and key not in split and row["syndrome_merged"], "分组键缺失或重复")
            split[key] = row["split"].replace("_", ""), row["syndrome_merged"], row["cv_fold"]
        verify(Counter(s for s, _, _ in split.values()) == SIZES, "分组人数不一致")
        verify(len({label for _, label, _ in split.values()}) == 14, "归并标签数")
        routes = {}
        columns = None
        for route, model in ROUTES.items():
            tables = {}
            for part in SIZES:
                table = {}
                for row in read_csv(z, f"feature_tables/{part}_{model}"):
                    key = row.pop("user_id")
                    label, fold = row.pop("syndrome_merged"), row.pop("cv_fold")
                    verify(key not in table and split.get(key) == (part, label, fold), "划分、标签或折号不符")
                    if columns is None:
                        columns = tuple(row)
                        verify(len(columns) == 78 and all(c.startswith("sym_") for c in columns[:35])
                               and all(c.startswith("rule_") for c in columns[35:]), "特征类别不符")
                    verify(tuple(row) == columns and set(row.values()) <= {"0", "1"}, "特征表不符")
                    table[key] = label, bytes(int(row[c]) for c in columns)
                tables[part] = table
            routes[route] = tables
    return routes


def summarize(routes):
    result = {"source": "Luo et al. LEAF 10.5281/zenodo.22994254, Ren et al. TCM-SD 2022.ccl-1.80",
              "license": "CC BY-NC-SA 4.0", "models": ROUTES, "split": SIZES,
              "groups": {}, "matches": {}, "differences": {}}
    for route, tables in routes.items():
        counts = Counter(y for y, _ in tables["train"].values())
        baseline = min(counts, key=lambda y: (-counts[y], y))
        for name, view in VIEWS.items():
            groups = {}
            for part, table in tables.items():
                index = defaultdict(Counter)
                for label, vector in table.values():
                    index[vector[view]][label] += 1
                # 只按组大小、标签种数、最大标签频数汇总。
                result["groups"][f"{route}/{name}/{part}"] = compress(Counter(
                    (sum(c.values()), len(c), max(c.values())) for c in index.values()))
                groups[part] = index
            # 候选宽度、是否命中、最常见标签是否命中。缺表记录不进入这里。
            hist = Counter()
            for vector, observed in groups["heldout"].items():
                choices = groups["train"].get(vector, {})
                for label, n in observed.items():
                    hist[len(choices), int(label in choices), int(label == baseline)] += n
            result["matches"][f"{route}/{name}"] = compress(hist)
    for a, b in combinations(ROUTES, 2):
        for part in SIZES:
            left, right = routes[a][part], routes[b][part]
            dist = Counter()
            for k in left.keys() & right.keys():
                y, u = left[k]
                z, v = right[k]
                verify(y == z and u[35:] == v[35:], "共同记录的归并标签或规则字段不一致")
                dist[sum(i != j for i, j in zip(u[:35], v[:35])),] += 1
            result["differences"][a+b+"/"+part] = compress(dist)
    return result


def pct(k, n):
    if not n:
        return "未定"
    z = NormalDist().inv_cdf(0.975)
    p = k/n
    mid = (k + z*z/2)/(n+z*z)
    half = z*sqrt(n*p*(1-p) + z*z/4)/(n+z*z)
    return f"{100*p:.1f}（{100*(mid-half):.1f}–{100*(mid+half):.1f}）"


def report(obj):
    verify(obj["models"] == ROUTES and obj["split"] == SIZES, "研究范围")
    ntest = SIZES["heldout"]
    nrows = {}
    result = [[], [], [], []]
    for route in ROUTES:
        errors = defaultdict(list)
        for name in VIEWS:
            key = f"{route}/{name}"
            for part, total in SIZES.items():
                groups = obj["groups"][key+"/"+part]
                for n, width, high, times in groups:
                    verify(0 < width <= min(n, 14) and high + width-1 <= n <= high*width
                           and times > 0, "组内频数不可达")
                rows = sum(n*t for n, _, _, t in groups)
                verify(rows == nrows.setdefault((route, part), rows) <= total, "特征表分母")
                count = sum(t for _, _, _, t in groups)
                repeated = sum(t for n, _, _, t in groups if n > 1)
                conflicts = sum(t for _, w, _, t in groups if w > 1)
                affected = sum(n*t for n, w, _, t in groups if w > 1)
                mistakes = sum((n-h)*t for n, _, h, t in groups)
                errors[part].append(mistakes)
                width = sum(n*w*t for n, w, _, t in groups)/rows
                result[0].append(f"| {key} | {part} | {rows} | {count} | {repeated} | {conflicts} "
                                 f"| {affected} | {mistakes} | {width:.2f} |")
            hist = obj["matches"][key]
            for w, y, b, t in hist:
                verify(0 <= w <= 14 and y in (0, 1) and b in (0, 1) and y <= w and t > 0, "命中分布")
            rows = nrows[route, "heldout"]
            verify(sum(t for _, _, _, t in hist) == rows, "留出人数")
            answered = sum(t for w, _, _, t in hist if w)
            hit = sum(y*t for _, y, _, t in hist)
            single = sum(t for w, _, _, t in hist if w == 1)
            exact = sum(y*t for w, y, _, t in hist if w == 1)
            base = sum(b*t for _, _, b, t in hist)
            paired = sum(b*t for w, _, b, t in hist if w == 1)
            avg = f"{sum(w*t for w, _, _, t in hist)/answered:.2f}" if answered else "未定"
            result[1].append(f"| {key} | {ntest-rows} | {rows-answered} | {answered} | {hit} "
                             f"| {pct(hit, ntest)} | {pct(hit, answered)} | {avg} |")
            result[2].append(f"| {key} | {100*(ntest-answered)/ntest:.1f} | {single} "
                             f"| {100*single/ntest:.1f} | {exact} | {100*exact/ntest:.1f} "
                             f"| {paired} | {base}/{rows} |")
        for sym, rule, both in errors.values():
            verify(both <= min(sym, rule), "加特征后最少错数增加")
    for a, b in combinations(ROUTES, 2):
        for part, size in SIZES.items():
            key = a+b+"/"+part
            hist = obj["differences"][key]
            verify(all(0 <= d <= 35 and t > 0 for d, t in hist), "差异项数")
            n = sum(t for _, t in hist)
            m, k = nrows[a, part], nrows[b, part]
            verify(m+k-size <= n <= min(m, k), "共同分母")
            diff = sum(t for d, t in hist if d)
            cells = sum(d*t for d, t in hist)
            result[3].append(f"| {key} | {n} | {size-n} | {diff} | {pct(diff, n)} "
                             f"| {cells}/{35*n} | {cells/n:.2f} |")
    return ["\n".join(rows) for rows in result]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--extract", action="store_true", help="从公开表内存复算，只向标准输出写聚合 JSON")
    mode.add_argument("--replay", action="store_true", help="从公开表内存复算并比对聚合结果")
    parser.add_argument("--check", action="store_true", help="离线重建并核对四张报告表")
    args = parser.parse_args()
    if args.extract:
        print(json.dumps(summarize(read_release()), ensure_ascii=False, indent=1))
    else:
        obj = json.loads(DATA.read_text(encoding="utf-8"))
        if args.replay:
            verify(summarize(read_release()) == obj, "公开表复算不符")
        tables = report(obj)
        if args.check:
            text = REPORT.read_text(encoding="utf-8")
            verify(all(t in text for t in tables), "报告表格不符")
            print("呼吸病证型四张聚合表复算通过")
        else:
            print("\n\n".join(tables))
