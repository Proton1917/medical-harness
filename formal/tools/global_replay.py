"""全表回放。交换格式只用整数；保留正式 JSON 的索引和顺序，不信任求解状态字段。"""
import io
import json
import os
import subprocess
import tempfile
from functools import lru_cache
from pathlib import Path
from collections import Counter,defaultdict
from outline import FORMAL
from global_ledger import require
from global_math import CONFIGS


def emit(blocks):
    """按原数组地址生成 Lean 检查器的输入。反证中不得包含停用或根本不存在的规则。"""
    buf=io.StringIO()
    def write(xs):
        buf.write(" ".join(map(str,xs))+"\n")
    write([len(blocks)])
    for program,assignment,proof in blocks:
        laws,inputs=program["laws"],program["inputs"]
        active=assignment["active"]
        keys={j:n for n,j in enumerate(active)}
        failed={row["input"] for row in assignment["bad"]}
        models=assignment["model"]
        require(len(keys)==len(active) and len(inputs)==len(models),"回放的规则数或赋值范围")
        errors=[]
        for row in assignment["bad"]:
            i=row["input"]
            require(not models[i] and row["reason"],"冲突输入不得附伪造赋值")
            for mode,x in row["reason"]:
                errors.append((inputs[i],row["derivation"]+([x] if mode=="denial" else [])))
        if proof:errors+=proof["cores"]
        write([len(active),len(models)-len(failed),len(errors)])
        frequency=Counter(a for xs in models for a in xs)
        for j in active:
            need,head,_,_=laws[j]
            write([head,*sorted(need,key=frequency.__getitem__)])
        for i,xs in enumerate(models):
            if i not in failed:
                write(inputs[i])
                write(xs)
        for xs,steps in errors:
            write(xs)
            write([keys[j] for j in steps])
    return buf.getvalue()


# 保留解释器原入口。只对已登记的逐表回放程序执行同源编译，
# 不改变 --stdin、定理构建、leanchecker 或公理审计。
_ENTRIES = {"Replay.lean","ReplayOptions.lean","ReplayProvenance.lean","ReplayFamilies.lean",
            "ReplayRegions.lean","ReplayRelationShapes.lean","ReplayDerivations.lean"}


def _env():
    return dict(os.environ,LEAN_PATH=".lake/build/lib/lean",TMPDIR=str(FORMAL/".lake/tmp"))


def _lake(*args):
    proc=subprocess.run(["lake",*args],encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                        cwd=FORMAL,env=_env())
    require(not proc.returncode, f"构建回放程序失败 {proc.returncode} "+(proc.stdout+proc.stderr)[-2000:])
    return proc.stdout.strip()


@lru_cache(maxsize=1)
def _workspace():
    require((FORMAL/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.28.0"
            and "version 4.28.0," in _lake("env","lean","--version"),"回放工具链不符")
    root=FORMAL/".lake/tmp"
    root.mkdir(parents=True,exist_ok=True)
    return tempfile.TemporaryDirectory(prefix="replay-",dir=root)


@lru_cache(maxsize=len(_ENTRIES))
def _executable(entry):
    # 临时程序仅供本次进程复用，退出即清理。目标文件由 Lake 按实际模块依赖构建。
    temp=Path(_workspace().name)
    modules=[line.split()[1] for line in (FORMAL/entry).read_text().splitlines()
             if line.startswith("import MedicalHarness.")]
    require(modules,"缺少回放程序的 Lean 模块")
    _lake("--wfail","build",*modules)
    deps=set(modules)
    for name in modules:
        setup=(FORMAL/".lake/build/ir").joinpath(*name.split(".")).with_suffix(".setup.json")
        deps.update(json.loads(setup.read_text())["importArts"])
    objects=_lake("--wfail","query",*(f"+{name}:o" for name in sorted(deps))).splitlines()
    require(len(objects)==len(deps) and all(Path(p).is_file() for p in objects),"回放依赖没有完整构建")
    binary=temp/Path(entry).stem
    source=binary.with_suffix(".c")
    _lake("env","lean","-DwarningAsError=true","-c",str(source),entry)
    _lake("env","leanc","-O3","-o",str(binary),str(source),*objects)
    return str(binary)


def invoke(args, data,expected):
    """MEDICAL_HARNESS_REPLAY=interpreted 走原始解释器。任何路径出错都直接报告。"""
    mode=os.environ.get("MEDICAL_HARNESS_REPLAY","native")
    require(mode in ("native","interpreted"),"未知 Lean 回放模式 "+mode)
    if mode=="native" and len(args)==2 and args[0]=="--run" and args[1] in _ENTRIES:
        command=[_executable(args[1])]
    else:
        command=["lake","env","lean",*args]
    proc=subprocess.run(command,input=data,encoding="utf-8",
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=FORMAL,env=_env())
    require(not proc.returncode and proc.stdout.count("已回放")==expected,
            proc.stdout[-1600:] or f"Lean 回放失败 {proc.returncode}")
    return proc.stdout.strip()


def replay(g):
    entries=[(g["program"],g["profiles"][name],g["conflicts"].get(name)) for name in CONFIGS]
    print(invoke(["--run","Replay.lean"],emit(entries),len(entries)),flush=True)
