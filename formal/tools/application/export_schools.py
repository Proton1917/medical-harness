"""按题导出分家条件、方文回指和原段，供离线查证。"""
import argparse
import json
from schools import FORMULAS, ROOT, RULES, source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    refs = {ref for rows in RULES.values() for r in rows for ref in r["refs"]}
    refs.update(ref for lines in FORMULAS.values() for ref in lines)
    data = dict(default_case="同人本诊设例", max_ask=6, topics=RULES, formulas=FORMULAS,
                sources={k: source(k) for k in sorted(refs)})
    target = ROOT / "solver/data/schools.json"
    if args.check:
        if json.loads(target.read_text(encoding="utf-8")) != json.loads(json.dumps(data)):
            raise SystemExit("分家条件或原段与源文件不一致")
    else:
        target.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"{len(RULES)} 题，{sum(map(len, RULES.values()))} 条分支，{len(refs)} 个引文位置")


if __name__ == "__main__":
    main()
