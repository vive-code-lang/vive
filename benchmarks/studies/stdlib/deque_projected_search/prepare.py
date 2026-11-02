"""Reissue the checked deque query worker and its two original native controls."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "benchmarks/studies/core/footprints"))
from objects import git_files

CARRY = "b7875d24fd1880e6a76dbc72144a6385d42bc7c7"
ISSUERS = {"historical": "07792f6db13fe13dd6ad50cdb73853e8dcd395a9",
           "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
           "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
HISTORICAL = {"logical": "10795a0ff1244681ffb84e005ab7a0d7587c99a8",
              "physical": "fb8586471d8dd70efcea88924d8a79e380669f1d"}
BENCH = "core/bench/deque-search"
RESOLVER = "core/bench/slice-match/query-only/Worker.lean"


def call(argv, **options):
    child = subprocess.run(argv, text=True, capture_output=True, **options)
    if child.returncode:
        raise RuntimeError((list(map(str, argv)), child.returncode, child.stdout[-500:], child.stderr[-2200:]))
    return child.stdout


def issuer(args, role):
    supplied = getattr(args, role + "_core")
    root = supplied.resolve() if supplied else args.cache / "issuers" / ISSUERS[role] / "core"
    bins = root / ".lake/build/bin"
    if not (bins / "nativeC").is_file() or not (bins / "vive").is_file():
        if not (root / "lakefile.toml").is_file():
            files = ["core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/FrontendMain.lean",
                     "core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain", "core/runtime", "core/std"]
            git_files(args.repo, ISSUERS[role], files, root.parent)
        call([args.lake, "build", "nativeC", "vive"], cwd=root)
    return root


def emit_source(fixture, std, kind, directory):
    substitutions = {"@LIB@": os.path.relpath(std / "deque_search.vive", directory), "@T@": kind,
                     "@MAKE@": "set item key" if kind == "word" else "xor tail key 90\n  owner.from item key tail else refused",
                     "@READ@": "ref.word key item" if kind == "word" else "ref.load key item 0 else bad_item",
                     "@READ_FAILURE@": "" if kind == "word" else "bad_item:\n  drop item"}
    text = (fixture / "by-cost.vive.in").read_text()
    for label, value in substitutions.items():
        text = text.replace(label, value)
    source = directory / "queries.vive"
    source.write_text(text)
    return source


def build(args, treatment, history):
    parent = args.cache / "products"
    parent.mkdir(parents=True, exist_ok=True)
    target = parent / treatment
    receipt = target / "product.json"
    if receipt.exists():
        return json.loads(receipt.read_text())
    role = "historical" if treatment in HISTORICAL else treatment
    core = issuer(args, role)
    flags = ["-O3", "-march=x86-64-v3"]
    with tempfile.TemporaryDirectory(prefix=treatment + "-", dir=parent) as temporary:
        out = Path(temporary)
        tree = out / "source"
        git_files(args.repo, CARRY, [BENCH + "/" + f for f in ("by-cost.c", "by-cost.cpp", "by-cost.rs", "by-cost.vive.in", "by-refusals.py")], tree)
        git_files(args.repo, CARRY if treatment in HISTORICAL else ISSUERS[role], ["core/std"], tree)
        git_files(args.repo, ISSUERS[role], [RESOLVER], tree)
        if treatment == "logical":
            call(["git", "apply", "--whitespace=nowarn", HERE / "logical-source.patch"], cwd=tree,
                 env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(out)))
        fixture = tree / BENCH
        std = tree / "core/std"
        env = dict(os.environ, VIVE_STDLIB=str(std), LD_BIND_NOW="1")
        main = out / "main.o"
        call([args.cc, *flags, "-std=c11", "-c", fixture / "by-cost.c", "-o", main])
        workers = {}
        for kind in ("word", "owner"):
            sub = out / kind
            sub.mkdir()
            source = emit_source(fixture, std, kind, sub)
            bins = core / ".lake/build/bin"
            call([bins / "vive", "check", source], env=env)
            unit = call([bins / "nativeC", "export", source, "searching", "vive_searching"], env=env)
            worker = call([args.lake, "env", "lean", "--run", tree / RESOLVER, source, "searching", "queries"],
                          cwd=core, env=env).strip()
            signature = "static inline bool " + worker + "("
            if unit.count(signature) != 2:
                raise ValueError(("checked query worker", treatment, kind, worker))
            unit = unit.replace(signature, "__attribute__((noinline)) bool deque_queries(").replace(worker + "(", "deque_queries(")
            if treatment in HISTORICAL and unit != history[treatment]["units"][kind]:
                raise ValueError(("reissued marked C differs", treatment, kind))
            (sub / "unit.c").write_text(unit)
            workers[kind] = worker
            call([args.cc, *flags, "-std=c11", "-I", core / "runtime", sub / "unit.c", main, "-o", sub / "vive"])
            call([args.cxx, *flags, "-std=c++20", "-stdlib=libstdc++", *(["-DOWNED"] if kind == "owner" else []),
                  fixture / "by-cost.cpp", main, "-o", sub / "cpp"])
            archive = sub / "stock.a"
            call([args.rustc, "--edition=2021", "--crate-name", "cost", "--crate-type=staticlib", "-C", "opt-level=3",
                  "-C", "target-cpu=x86-64-v3", "-C", "panic=abort", *(["--cfg", "owned"] if kind == "owner" else []),
                  fixture / "by-cost.rs", "-o", archive])
            call([args.cc, main, archive, "-ldl", "-lm", "-lpthread", "-o", sub / "rust"])
        call([sys.executable, fixture / "by-refusals.py", core, out / "refusals"], env=env)
        refused = sorted(json.loads((out / "refusals/results.json").read_text()))
        if refused != history["refusals"]:
            raise ValueError(("foreign-owner refusals", treatment, refused))
        data = dict(source=HISTORICAL.get(treatment, ISSUERS[role]), issuer=ISSUERS[role], workers=workers,
                    archived_marked_c=list(workers) if treatment in HISTORICAL else [], refused=refused)
        (out / "product.json").write_text(json.dumps(data, indent=2) + "\n")
        out.rename(target)
    return data
