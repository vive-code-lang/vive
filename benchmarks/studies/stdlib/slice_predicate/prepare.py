"""Build the original resident split callers and controlled state_query placements."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.utf8_marked.prepare import archive, issuer

SOURCE = "eebada3541d45fa6d6353baa7e7e0364f5f552c3"
SCALAR_FIXTURE = "5b33a3790720247261598a4805085bb7278a0b1b"
HISTORICAL = "cea48e724c203c2e491000de69fe9cd63ecdcc62"
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
REVISIONS = {"historical": (SOURCE, HISTORICAL), "before": (BEFORE, BEFORE), "after": (AFTER, AFTER)}
KINDS = ("split_word", "split_owner")
LAYOUTS = ("clock-first", "kernel-first")
PATHS = ("core/std", "core/runtime", "core/bench/slice-split", "core/bench/slice-match/query-only",
         "core/bench/slice-chunks/traversal", "core/bench/owned-vector", "core/bench/algorithms/measure.py",
         "core/bench/btree-into/sample_clear.py", "core/bench/lifecycles.py")
FLAGS = ["-O3", "-std=c11", "-march=x86-64-v3"]
PLACEMENT = json.loads((HERE / "observations/placement.json").read_text())


def call(*args, **kwargs):
    return subprocess.check_output(list(map(str, args)), text=True, **kwargs)


def stage_tree(args, revision, paths):
    target = args.cache / "inputs" / revision
    if not target.is_dir():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
            tree = Path(tmp) / "source"
            archive(args.repo, revision, paths, tree)
            tree.rename(target)
    return target / "core"


def stage(args):
    revision, _ = REVISIONS[args.edition]
    if args.edition != "historical":
        stage_tree(args, SCALAR_FIXTURE, ["core/bench/slice-chunks/traversal/fixture.c"])
    return stage_tree(args, revision, PATHS)


def region(path):
    row = next(line.split() for line in call("nm", "-S", "--defined-only", path).splitlines()
               if line.split()[-1:] == ["state_query"])
    address, size = (int(word, 16) for word in row[:2])
    text = re.search(r"\[\s*\d+\]\s+\.text\s+\S+\s+([\da-fA-F]+)\s+([\da-fA-F]+)",
                     call("readelf", "-WS", path))
    base, file_offset = (int(word, 16) for word in text.groups())
    with path.open("rb") as data:
        data.seek(file_offset + address - base)
        return address, data.read(size)


def relink(args, driver, bridge, kernel, path, layout, padding=()):
    objects = (driver, bridge, *padding, kernel) if layout == "clock-first" else (*padding, kernel, bridge, driver)
    call(args.cc, "-Wl,-u,state_query", *objects, "-pthread", "-lm", "-ldl", "-o", path)


def placements(args, products, driver, bridge, obj, pattern):
    offset, body = region(obj)
    if body.hex() != PLACEMENT["state_query_bytes"]:
        raise ValueError(f"{pattern} state_query differs from the original 193-byte symbol")
    entries = []
    for binding in (r for r in PLACEMENT["bindings"] if r["pattern"] == pattern):
        residue, layout = binding["residue"], binding["layout"]
        subject = products / f"{pattern}-{residue}-{layout}"
        padding = products / f"{pattern}-{residue}-padding"
        asm = padding.with_suffix(".s")
        asm.write_text(f'.text\n.p2align 6\n.fill {(residue-offset)%64},1,0x90\n.section .note.GNU-stack,"",@progbits\n')
        call(args.cc, "-c", asm, "-o", padding.with_suffix(".o"))
        relink(args, driver, bridge, obj, subject, layout, (padding.with_suffix(".o"),))
        address, actual = region(subject)
        if actual != body or address % 64 != residue:
            raise ValueError(f"{subject} linked a different query or address residue")
        entries.append({"pattern": pattern, "layout": layout, "address": address, "mod64": residue, "bytes": len(actual)})
    return entries


def prepare(args, family):
    source = stage(args)
    products = args.cache / "actors" / args.edition / family
    receipt = products / "build.json"
    if receipt.is_file():
        return source, products
    _, pin = REVISIONS[args.edition]
    core = args.core or issuer(args, pin)
    products.mkdir(parents=True, exist_ok=True)
    if family == "predicate" and not call(args.rustc, "--version").startswith("rustc 1.88.0 "):
        raise ValueError("the original predicate control uses Rust 1.88.0")
    driver_source = source / "bench/owned-vector/driver.c"
    driver, bridge = products / "driver.o", products / "bridge.o"
    call(args.cc, *FLAGS, "-DPREPARE=prepare_query", "-DKERNEL=run_query", "-c", driver_source, "-o", driver)
    call(args.cc, *FLAGS, "-c", source / "bench/slice-match/query-only/bridge.c", "-o", bridge)
    call(args.cc, *FLAGS, "-DOWNED_ALLOC_AUDIT=1", "-DPREPARE=prepare_query", "-DKERNEL=run_query",
         "-c", driver_source, "-o", products / "audit-driver.o")
    call(args.cc, *FLAGS, "-c", source / "bench/owned-vector/alloc_audit.c", "-o", products / "audit.o")
    fixture = source / "bench/slice-chunks/traversal/fixture.c"
    if args.edition != "historical":
        # The two frozen compilers lower the private read-only mode as a scalar.
        fixture = args.cache / "inputs" / SCALAR_FIXTURE / "core/bench/slice-chunks/traversal/fixture.c"
    query = source / "bench/slice-split/query"
    source_file = query / ("workload.vive" if family == "predicate" else "equal.vive")
    bindings, workers = [], {}
    for kind in (KINDS if family == "predicate" else ("split_word",)):
        sub = products / kind
        sub.mkdir(exist_ok=True)
        worker = call(args.lake, "env", "lean", "--run", source / "bench/slice-match/query-only/Worker.lean",
                      source_file, kind, "traverse", cwd=core).strip()
        workers[kind] = worker
        (sub / "unit.c").write_text(call(core / ".lake/build/bin/nativeC", "export", source_file, kind, "vive_" + kind))
        for pattern in (("predicate",) if family == "predicate" else ("unique", "repeated")):
            source_fixture = fixture
            if pattern == "repeated":
                source_fixture = sub / "repeated-fixture.c"
                source_fixture.write_text(fixture.read_text().replace("i*UINT64_C(33)+7", "(i & 3)+7"))
            obj = sub / (pattern + ".o")
            call(args.cc, *FLAGS, "-I", core / "runtime", "-I", sub, "-DOWNER=" + str(int(kind.endswith("owner"))),
                 "-DTRAVERSE=" + worker, "-DVIVE_OBSERVE=0", "-c", source_fixture, "-o", obj)
            if family == "placement":
                bindings.extend(placements(args, products, driver, bridge, obj, pattern))
        if family == "predicate":
            stock = sub / "stock.a"
            call(args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3",
                 "-Cpanic=abort", *(["--cfg", "owner"] if kind.endswith("owner") else []), query / "stock.rs", "-o", stock)
            for role, kernel in (("vive", obj), ("rust", stock)):
                for layout in LAYOUTS:
                    relink(args, driver, bridge, kernel, products / f"{kind}-{role}-{layout}", layout)
                call(args.cc, products / "audit-driver.o", bridge, products / "audit.o", kernel,
                     "-pthread", "-lm", "-ldl", "-o", products / f"{kind}-{role}-audit")
    receipt.write_text(json.dumps({"source": REVISIONS[args.edition][0], "issuer": pin, "workers": workers,
                                  "fixture": SCALAR_FIXTURE if args.edition != "historical" else SOURCE,
                                  "cc": call(args.cc, "--version").splitlines()[0], "bindings": bindings}, indent=2) + "\n")
    return source, products


def options(parser):
    parser.add_argument("--edition", choices=REVISIONS, default="historical")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_SLICE_PREDICATE_CACHE", "/tmp/vive-slice-predicate")))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--core", type=Path, help="already built matching Core issuer and runtime")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("predicate", "placement"))
    parser.add_argument("--sources-only", action="store_true")
    options(parser)
    args = parser.parse_args()
    if args.family == "placement" and args.edition != "historical":
        parser.error("the four-offset control uses the original 193-byte query")
    print(stage(args) if args.sources_only else prepare(args, args.family)[1])
