"""Build stock comparators or count resize separately from creating and draining a collection."""
import csv
import json
import os
from pathlib import Path
import subprocess
import sys

from client import fixture

here = Path(__file__).resolve().parent
core = here.parents[1]
sys.path.insert(0, str(core / "bench/owned-vector"))
from scoped_ir import read

def run(argv):
    p = subprocess.run(argv, text=True, capture_output=True, env=os.environ | {"LD_BIND_NOW": "1"})
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stdout[-400:], p.stderr[-1800:]))
    return p.stdout

def cases(kind, n):
    pivot = n // 4 if kind == "deque" else 0
    return [
        ("grow-relocate", n, pivot, n + max(1, n//2)),
        ("grow-spare", 2*n + 2, pivot, n + max(1, n//2)),
        ("shrink", n, pivot, n//2),
        ("same", n, pivot, n),
    ]

def build(issuer, out, payloads, *, repeated_words=False):
    out.mkdir()
    cc, cxx = "/usr/bin/clang-18", "/usr/bin/clang++-18"
    flags = ["-O3", "-march=x86-64-v3"]
    rustc = os.environ["RUSTC"]
    rust = run([rustc, "--version"]).strip()
    assert rust.startswith("rustc 1.88.0 ")
    bins = issuer / ".lake/build/bin"
    driver = out / "main.o"
    run([cc, *flags, "-std=c11", "-c", here/"cost.c", "-o", driver])
    controls, workers = [], {}
    for kind in ("vector", "deque"):
        for payload in payloads:
            name = f"{kind}-{payload}"
            directory = out/name
            directory.mkdir()
            src = fixture(directory, kind, payload, interrupt=False, repeated_words=repeated_words)
            checked = run([bins/"vive", "check", src]).strip()
            unit = run([bins/"nativeC", "export", src, "resize_trace", "vive_resize"])
            sym = run(["lean", "--run", core/"bench/slice-match/query-only/Worker.lean", src,
                       "resize_trace", "resizing"]).strip()
            signature = "static inline bool " + sym + "("
            assert unit.count(signature) == 2
            unit = unit.replace(signature, "__attribute__((noinline)) bool resize_work(")
            unit = unit.replace(sym + "(", "resize_work(")
            (directory/"unit.c").write_text(unit)
            run([cc, *flags, "-std=c11", "-I", issuer/"runtime", directory/"unit.c", driver, "-o", directory/"vive"])
            options = (["-DRING"] if kind == "deque" else []) + (["-DOWNED"] if payload == "owner" else [])
            run([cxx, *flags, "-std=c++20", *options, here/"cost.cpp", driver, "-o", directory/"cpp"])
            cfg = (["--cfg", "ring"] if kind == "deque" else []) + (["--cfg", "owned"] if payload == "owner" else [])
            run([rustc, "--edition=2021", "--crate-name", "resize", "--crate-type=staticlib",
                 "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3", "-C", "panic=abort", *cfg,
                 here/"cost.rs", "-o", directory/"stock.a"])
            run([cc, driver, directory/"stock.a", "-ldl", "-lm", "-lpthread", "-o", directory/"rust"])
            workers[name] = {"checked": checked, "symbol": sym}
            for n in (0,7,4096,65536):
                for operation,cap,pivot,target in cases(kind,n):
                    for method in (0,1):
                        args = list(map(str, (n, cap, pivot, target, method)))
                        values = [int(run([directory/role, *args])) for role in ("vive","rust","cpp")]
                        assert len(set(values)) == 1, (name, args, values)
                        controls.append([name, operation, n, cap, pivot, target, method, values[0]])
            print(name, "controls matched", flush=True)
    (out/"controls.json").write_text(json.dumps(controls) + "\n")
    provenance = dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),
                      issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
                      rust=rust, clang=run([cxx,"--version"]).splitlines()[0],
                      workers=workers, cases=len(controls), executions=len(controls)*3)
    (out/"bindings.json").write_text(json.dumps(provenance, indent=2) + "\n")

def count(products, out, *, seeded_words=False):
    out.mkdir()
    profiles, rows = [], []
    for name,operation,n,cap,pivot,target,method,digest in json.loads((products/"controls.json").read_text()):
        if n < 4096 or (seeded_words and method != 0):
            continue
        kind, payload = name.split("-")
        row = dict(collection=kind, payload=payload, n=n, capacity=cap, pivot=pivot,
                   operation=operation, target=target, method=("resize","resize_with")[method])
        args = list(map(str,(n,cap,pivot,target,method)))
        for role in ("vive","rust","cpp"):
            exe = products/name/role
            for scope, symbol in (("whole","vive_resize"),("resize","resize_work")):
                output = out/(f"{name}-{operation}-{role}-{n}-{method}-{scope}.callgrind")
                got = run(["valgrind","--tool=callgrind","--quiet","--collect-atstart=no",
                           "--toggle-collect="+symbol,"--callgrind-out-file="+str(output),exe,*args])
                assert int(got) == digest
                pid, total, edges = read(output, ["resize_work"] if scope=="whole" else [])
                if scope == "whole":
                    edge = edges["resize_work"]
                else:
                    assert total == edge, (output, total, edge)
                profiles.append([pid,name,operation,n,method,role,scope,total,digest])
                row[role+"_"+scope] = total
        rows.append(row)
        with (out/"paired.tsv").open("w") as f:
            writer = csv.DictWriter(f, rows[0], delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    (out/"profiles.json").write_text(json.dumps(profiles) + "\n")

if __name__ == "__main__":
    mode, first, out = sys.argv[1:]
    if mode == "build":
        build(Path(first), Path(out), ("word", "owner"))
    elif mode == "build-owners":
        build(Path(first), Path(out), ("owner",))
    elif mode == "build-words":
        build(Path(first), Path(out), ("word",), repeated_words=True)
    elif mode == "count-words":
        count(Path(first), Path(out), seeded_words=True)
    elif mode == "count":
        count(Path(first), Path(out))
    else:
        raise SystemExit("use build ISSUER OUT or count PRODUCTS OUT")
