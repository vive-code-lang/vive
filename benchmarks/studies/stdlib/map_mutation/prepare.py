"""Reissue the original checked mutable-iterator workers and their native controls."""

import fcntl
from functools import cache
import gzip
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.stable_retain.prepare import stage_issuer

HISTORICAL = "07792f6db13fe13dd6ad50cdb73853e8dcd395a9"
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
ORIGINAL_DIR = {"first": "cost", "selected": "find-final-cost", "find": "find",
                "groups": "groups", "direct-find": "direct-find", "ascending": "ascending", "density": "density"}
FLAGS = ["-O3", "-march=x86-64-v3"]


@cache
def graph():
    with gzip.open(HERE / "source-graphs.json.gz", "rt") as stream:
        return json.load(stream)


@cache
def originals():
    with gzip.open(HERE / "source/originals.json.gz", "rt") as stream:
        return json.load(stream)


def run(argv, **options):
    return subprocess.run([str(a) for a in argv], check=True, text=True, **options)


def module(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    imported = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(imported)
    return imported


def tree(args, policy, edition):
    dest = args.cache / "source" / policy / edition
    dest.mkdir(parents=True, exist_ok=True)
    with (dest / ".source-lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        ready = dest / ".ready"
        if not ready.is_file():
            for name, blob in graph()["variants"][policy]["files"].items():
                path = dest / name
                path.parent.mkdir(parents=True, exist_ok=True)
                body = graph()["git_blobs"][blob]
                if edition == "after" and path.suffix == ".vive":
                    body = re.sub(r"^import storage\s*\n", "", body, flags=re.M)
                path.write_text(body)
            ready.touch()
    return dest / "core"


def issuer(args, edition):
    pin = FROZEN.get(edition, HISTORICAL)
    if args.issuer_root:
        return args.issuer_root / pin / "core"
    dest = args.cache / "issuers" / pin
    dest.parent.mkdir(parents=True, exist_ok=True)
    with (dest.parent / (pin + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (dest / "core/.lake/build/bin/nativeC").is_file():
            core = stage_issuer(args.repo, dest, pin, {})
            run([args.lake, "build", "nativeC"], cwd=core)
    return dest / "core"


def instrument(unit, source, src, core, args):
    worker = core / "bench/slice-match/query-only/Worker.lean"
    if not worker.is_file():
        worker = src / "bench/slice-match/query-only/Worker.lean"
    env = os.environ | {"LEAN_PATH": str(core / ".lake/build/lib/lean"), "VIVE_STDLIB": str(src / "std")}
    for name in ("edit_keys", "edit_values"):
        symbol = run([args.lean, "--run", worker, source, "edited", name], env=env, capture_output=True).stdout.strip()
        declaration = "static inline bool " + symbol + "("
        if unit.count(declaration) != 2:
            raise ValueError(f"cannot mark {name} at the checked specialization {symbol}")
        unit = unit.replace(declaration, "__attribute__((noinline)) bool " + name + "(")
        unit = unit.replace(symbol + "(", name + "(")
    return unit


def products(args, policy, edition, kind, roles):
    if args.original_products:
        folder = args.original_products / ("xatu-map-mut-" + ORIGINAL_DIR[policy] + "-0779") / kind
        return {role: folder / role for role in roles}
    src = tree(args, policy, edition)
    bench = src / "bench/map-mut"
    directory = args.cache / "products" / edition / policy / kind
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        driver = directory / "main.o"
        if not driver.exists():
            run([args.cc, *FLAGS, "-std=c11", "-c", bench / "cost.c", "-o", driver])
        for role in roles:
            target = directory / role
            if target.is_file():
                continue
            if role == "vive":
                core = issuer(args, edition)
                source = module(bench / "client.py").fixture(directory, kind)
                if edition == "after":
                    source.write_text(re.sub(r"^import storage\s*\n", "", source.read_text(), flags=re.M))
                env = os.environ | {"VIVE_STDLIB": str(src / "std")}
                unit = run([core / ".lake/build/bin/nativeC", "export", source, "edited", "vive_edited"],
                           env=env, capture_output=True).stdout
                unit = instrument(unit, source, src, core, args)
                path = directory / "unit.c"
                path.write_text(unit)
                run([args.cc, *FLAGS, "-std=c11", "-I", core / "runtime", path, driver, "-o", target])
            elif role == "cpp":
                owned = ["-DOWNED"] if kind == "owner" else []
                run([args.cxx, *FLAGS, "-std=c++20", "-stdlib=libstdc++", *owned, bench / "cost.cpp", driver, "-o", target])
            else:
                library = directory / "stock.a"
                cfg = ["--cfg", "owned_items"] if kind == "owner" else []
                run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-C", "opt-level=3",
                     "-C", "target-cpu=x86-64-v3", "-C", "panic=abort", *cfg, bench / "cost.rs", "-o", library])
                run([args.cc, driver, library, "-ldl", "-lm", "-lpthread", "-o", target])
    return {role: directory / role for role in roles}


def resident_control(args, kind, physical):
    if args.original_products:
        return args.original_products / "xatu-map-mut-resident-control-0779" / kind / physical / "control"
    first = products(args, "first", "historical", kind, ["vive"])["vive"].parent
    directory = args.cache / "controls" / kind / physical
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        output = directory / "control"
        if output.is_file():
            return output
        unit = (first / "unit.c").read_text()
        bucket = re.search(r"typedef struct \{\s+uint64_t f0;\s+(?:uint64_t|vv_owner) f1;\s+(?:uint64_t|vv_owner) f2;\s*\} (vv_type_\d+);", unit)[1]
        template = (HERE / "source/resident.c.in").read_text().replace("BUCKET", bucket)
        for keys, name in ((1, "edit_keys"), (0, "edit_values")):
            body = template.replace("KEYS", str(keys))
            signature = rf"(__attribute__\(\(noinline\)\) bool {name}\([^\n]+\) \{{)\n.*?\n\}}(?=\n\n)"
            unit, count = re.subn(signature, lambda match: match[1] + "\n" + body + "}", unit, flags=re.S)
            if count != 1:
                raise ValueError(f"missing historical mutable worker {name}")
        path = directory / "unit.c"
        path.write_text(unit)
        run([args.cc, *FLAGS, "-std=c11", "-I", issuer(args, "historical") / "runtime",
             "-DOWNED=" + str(int(kind == "owner")), "-DVACATE=" + str(int(physical == "vacated")),
             path, first / "main.o", "-o", output])
        return output
