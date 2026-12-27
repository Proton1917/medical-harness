"""应用研究验收。用当前底本、原分项、同版证明索引和留出资料离线复核。"""
import argparse
import os
import re
import subprocess
import sys

from global_ledger import source_index, require
from lookup import read_document
from outline import FORMAL, ROOT
from register import AUDIT, render, current
from verify import review_axioms
from global_dependencies import review

TOOLS = FORMAL / "tools"
CHECKS = ("records", "lawbridge", "scope", "transmission", "questions", "schools", "course",
          "modification", "materia", "versions", "combination", "coverage", "library", "support", "transfer",
          "holdout", "external", "width", "clinical", "prescription_benchmark", "respiratory", "modern",
          "export_conditions", "export_schools", "export_versions", "export_materia", "export_modification",
          "chart", "near", "variants", "paired", "concurrent", "adjust", "blend", "analogy",
          "principles", "targets", "history_cases", "mapping", "recover", "textbook", "transition",
          "interaction", "dimensions", "vector_terms", "dose_angle", "angle_baseline",
          "projection_test", "revision", "angle_cases", "angles", "directions", "extrapolate")


def run(cmd, cwd=ROOT, data=None, *, tests=False):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, input=data)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout[-2400:] + p.stderr[-2400:])
        raise SystemExit("未通过 " + " ".join(map(str, cmd)))
    # unittest 默认向标准错误流写入计数和结果。JSON 证书仍须单独取标准输出。
    return p.stdout+p.stderr if tests else p.stdout


def proofs(lean):
    for path, expected in render(current()):
        require(path.read_text(encoding="utf8") == expected, ("构建或审计入口未同步", path))
    doc = read_document()
    index = source_index()
    g = doc["global"]
    require(g["signatures"] == index, "签名索引与当前声明不符")
    keys = re.findall(r"^#print axioms (\S+)", AUDIT.read_text(encoding="utf8"), re.M)
    require(len(keys) == len(index) and set(keys) == index.keys(), "公开定理与审计不一致")
    names = [k for k in keys if k.startswith("MedicalHarness.Application.")]
    for f in sorted((FORMAL / "MedicalHarness/Application").glob("*.lean")):
        text = f.read_text(encoding="utf8")
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", text), ("需复查证明", f))
    checked = {k: set(x["axioms"]) for k, x in g["dependencies"].items()}
    if lean:
        print(run(["lake", "--wfail", "build"], FORMAL).decode().splitlines()[-1], flush=True)
        run(["lake", "env", "leanchecker", "MedicalHarness"], FORMAL)
        print("内核重放通过", flush=True)
        checked = review_axioms(run(["lake", "env", "lean", "Audit.lean"], FORMAL).decode())
    print("应用声明", len(names), "全部声明", len(index),
          "可见引用", review(index, g["dependencies"], checked),
          "已实跑证明" if lean else "核对已有索引", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true", help="同时构建、重放内核和重新审阅声明依赖")
    args = p.parse_args()
    temp = FORMAL / ".lake" / "application"
    temp.mkdir(parents=True, exist_ok=True)
    os.environ.update(LEAN_PATH=".lake/build/lib/lean", TMPDIR=str(temp), TMPPREFIX=str(temp/"zsh"),
                      PYTHONDONTWRITEBYTECODE="1")
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    proofs(args.lean)
    command = [sys.executable, "-B", str(TOOLS / "apply_case.py")]
    print(run(command + ["--check"]).decode().strip(), flush=True)
    proof = run(command + ["--example", "switch-unsure"])
    print("独立进程回读", run(command + ["--verify", "-"], data=proof).decode().strip(), flush=True)
    for i, name in enumerate(CHECKS, 1):
        print(f"{i}/{len(CHECKS)} {name}", end="  ", flush=True)
        args = [] if name == "export_modification" else ["--check"]
        result = run([sys.executable, "-B", str(TOOLS / "application" / (name + ".py")), *args],tests=True)
        require(result.strip(), "复算没有输出 " + name)
        print("通过", flush=True)
    print("已核对条文、释义、有限计算和分组对照表。")


if __name__ == "__main__":
    main()
