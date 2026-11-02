"""Reissue and count Go-compatible finite binary64 JSON rendering in the W23 port."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import issuer_lock, prepare_core

ORIGINAL = json.loads((HERE / "original.json").read_text())
COMPILERS = (("gcc-13", "g++-13"), ("clang-18", "clang++-18"))


def call(argv, **kwargs):
    return subprocess.run([str(v) for v in argv], check=True, **kwargs)


def products(args):
    target = args.cache / "products"
    with issuer_lock(target):
        if target.is_dir():
            return target
        core = args.core or prepare_core(args.repo, args.issuer_cache, ORIGINAL["application"],
                                         base=ORIGINAL["public_issuer_base"], patch=HERE / "issuer.patch")
        compiler = core / ".lake/build/bin/nativeC"
        with issuer_lock(core / ".lake/build/finite-decimal-nativeC"):
            if not compiler.is_file():
                call([args.lake, "build", "nativeC"], cwd=core)
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            out = Path(temporary) / "products"
            out.mkdir()
            app = HERE / "application/ports/defradb/natural_rest_server/float_json.vive"
            emitted = call([compiler, "export", app, "rest_finite_float_json", "vive_rest_finite_float_json"],
                           capture_output=True).stdout
            if emitted != gzip.decompress((HERE / "issued.c.gz").read_bytes()):
                raise ValueError("the reissued W23 formatter differs from the measured C export")
            (out / "json.c").write_bytes(emitted)
            for cc, cxx in COMPILERS:
                checked, stock = out / (cc + "-opt-json.o"), out / (cc + "-opt-stock.o")
                call([cc, "-O2", "-I", core / "runtime", "-c", out / "json.c", "-o", checked])
                call([cxx, "-O2", "-std=c++17", "-c", HERE / "original-d70f.cc", "-o", stock])
                for name in ("cost", "observe"):
                    driver = out / (cc + "-" + name + ".o")
                    call([cc, "-O2", "-c", HERE / (name + ".c"), "-o", driver])
                    call([cxx, "-O2", "-no-pie", driver, checked, stock, "-o", out / (cc + "-" + name)])
            out.rename(target)
    return target


def oracle_stream(args, marked):
    target = args.tokens or args.cache / "oracle/go-tokens.txt"
    if args.tokens is None:
        with issuer_lock(target):
            if not target.is_file():
                with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                    stage = Path(temporary)
                    shutil.copy2(HERE / "inputs.py", stage)
                    call([sys.executable, "-I", "-S", "-B", stage / "inputs.py"], stdout=subprocess.PIPE)
                    call([args.go, "build", "-o", stage / "go-json", HERE / "oracle.go"])
                    with (stage / "inputs.txt").open("rb") as source, (stage / "tokens.txt").open("wb") as out:
                        call([stage / "go-json"], stdin=source, stdout=out)
                    (stage / "tokens.txt").rename(target)
    records = target.read_bytes().splitlines()
    finite = [line for line in records if line.split()[1] != b"-"]
    if (len(records) != ORIGINAL["input_rows"] or len(finite) != ORIGINAL["finite_rows"]
            or finite[::ORIGINAL["selection_stride"]][:4096] != marked.splitlines()):
        raise ValueError("the complete oracle stream selects different marked inputs")
    return target


def measurement(exe, arm, inputs, profile, expected):
    command = [exe, arm]
    if exe.name.endswith("-observe"):
        command.append("count")
    run = call(["valgrind", "--tool=callgrind", "--collect-atstart=no", "--callgrind-out-file=" + str(profile),
                *command], input=inputs, capture_output=True)
    if run.stdout.decode().strip() != expected:
        raise ValueError((exe.name, arm, run.stdout))
    lines = profile.read_text().splitlines()
    events = next(line.split()[1:] for line in lines if line.startswith("events:"))
    totals = next(list(map(int, line.split()[1:])) for line in lines if line.startswith("totals:"))
    return {"argv": [exe.name, *command[1:]], "stdout": expected, "events": dict(zip(events, totals))}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--original", action="store_true", help="restore the 4,096 original marked calls and driver")
    p.add_argument("--history", action="store_true", help="read the four original marked counters")
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/finite-decimal")
    p.add_argument("--issuer-cache", type=Path)
    p.add_argument("--core", type=Path, help="the prepared W23 Core issuer and runtime")
    p.add_argument("--lake", default=os.environ.get("VIVE_BENCH_LAKE", "lake"))
    p.add_argument("--go", default="go", help="Go compiler for the original full oracle stream")
    p.add_argument("--tokens", type=Path, help="prepared original 200,914-row Go oracle stream")
    p.add_argument("--cpu", type=int)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    result = {"study": "defradb-finite-decimal-instructions", "source": ORIGINAL["application"]}
    if args.history:
        result["historical"] = ORIGINAL
    else:
        args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
        args.issuer_cache = (args.issuer_cache or args.cache).resolve()
        args.cache.mkdir(parents=True, exist_ok=True)
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        product = products(args)
        result["prepared"] = str(product)
        if not args.prepare_only:
            complete = gzip.decompress((HERE / "marked.tsv.gz").read_bytes())
            marked = complete if args.original else b"\n".join(complete.splitlines()[:64]) + b"\n"
            count_input = oracle_stream(args, complete).read_bytes() if args.original else marked
            tokens = [s.split()[1] for s in marked.splitlines()]
            expected = f"{len(tokens)} {sum(len(s) + s[-1] for s in tokens)}"
            result["marked_inputs"] = len(tokens)
            result["rendered"] = [s.decode() for s in marked.splitlines()]
            result["observations"] = []
            with tempfile.TemporaryDirectory(prefix="finite-decimal-ir-") as temporary:
                for cc, _ in COMPILERS:
                    for arm in ("original", "vive"):
                        rendered = call([product / (cc + "-observe"), arm, "render"],
                                        input=marked, capture_output=True).stdout
                        if rendered != marked:
                            raise ValueError(("complete rendered bytes", cc, arm))
                        name = "cost" if args.original else "observe"
                        row = measurement(product / (cc + "-" + name), arm, count_input,
                                          Path(temporary) / (cc + "-" + arm + ".cg"), expected)
                        result["observations"].append({"compiler": cc, "arm": arm, **row})
    output = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
