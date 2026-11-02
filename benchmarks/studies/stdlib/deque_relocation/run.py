"""Replay wrapped deque growth in both ELF link orders and the sparse reserve control."""
from collections import deque
from itertools import permutations
from pathlib import Path
import argparse
import csv
import filecmp
import gzip
import json
import os
import platform
import random
import re
import shutil
from statistics import median
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.defradb.fifo_build import git_archive
from benchmarks.studies.runtime.common import Native

SOURCE = "6bdff7cfa9fdd028245c5d5c85e61fdf527759a4"
CARRY = "affe2628167e4c2b5fbd711057b8f799f30bc305"
PATHS = ("core/std", "core/runtime", "core/bench/deque-gap/wrap.vive",
         "core/bench/deque-gap/wrap_words.vive", "core/bench/deque-gap/wrap_owners.vive",
         "core/bench/deque-gap/reserve_loop.vive", "core/bench/deque-gap/controls.cpp",
         "core/bench/deque-gap/controls.rs", "core/bench/deque-gap/results/clang-storage-relocation.tsv")
KINDS = ("wrap_words", "wrap_owners", "reserve_loop")
LAYOUTS = ("clock-first", "kernel-first")
MASK = (1 << 64) - 1


def historical_tree(out):
    repo = Path(os.environ.get("VIVE_BENCH_HISTORY_DIR", ROOT))
    exported = repo / SOURCE
    if exported.is_dir():
        for name in PATHS:
            src, dst = exported / name, out / name
            if src.is_dir(): shutil.copytree(src, dst, dirs_exist_ok=True)
            else:
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
    else:
        git_archive(repo, SOURCE, out, *PATHS)
    return out / "core"


def expected(kind, n, mode):
    value = 0
    if kind != "reserve_loop":
        ring = deque(range(n))
        ring.rotate(-(n // 4 * mode))
        ring.append(n)
        for i in range(n + 1):
            key = ring.pop() if i & 1 else ring.popleft()
            value = (33 * value + key) & MASK
            if kind == "wrap_owners": value = (33 * value + (key ^ 90)) & MASK
        return value
    capacity, position, state = 16, 0, 19
    for i in range(n):
        state = (1664525 * state + 1013904223) & MASK
        count, cut = (state >> 9) & 15, state & 31
        if mode and i % 256 == 0: count, cut = capacity + 1, 0
        admitted = cut <= capacity
        if admitted and count > capacity:
            if position >= cut: position += count - capacity
            capacity = count
        value = (value * 33 + admitted) & MASK
    return ((value * 33 + capacity) * 33 + position + 41) & MASK


def command(argv):
    p = subprocess.run(list(map(str, argv)), capture_output=True, text=True)
    if p.returncode: raise RuntimeError(f"{' '.join(map(str, argv))}\n{p.stderr or p.stdout}")
    return p


def compile_units(args, out):
    core = historical_tree(out / "historical-source")
    bench = core / "bench/deque-gap"
    retained = json.loads(gzip.decompress((HERE / "emitted.json.gz").read_bytes()))
    flags = ["-O3", "-march=x86-64-v3"]
    def object_file(name, path, *, cxx=False, extra=()):
        obj = out / (name + ".o")
        command([args.cxx if cxx else args.cc, *flags, "-std=c++20" if cxx else "-std=c11", *extra, "-c", path, "-o", obj])
        return obj
    objects = {}
    for role, units in retained.items():
        directory = out / ("issued-" + role)
        directory.mkdir(exist_ok=True)
        for kind, body in units.items():
            src = directory / (kind + ".c")
            src.write_text(body)
            symbol = "vive_gap_loop" if kind == "reserve_loop" else "vive_" + kind
            objects[role, kind] = symbol, object_file(role + "-" + kind, src, extra=["-I", core / "runtime"])
    for role, compiler in (("before", args.before_core), ("after", args.after_core)):
        if compiler is None: continue
        directory = out / role
        directory.mkdir(exist_ok=True)
        native = Native(compiler, directory, args)
        root = historical_tree(directory / "source")
        if not native.storage_directive:
            for file in root.rglob("*.vive"):
                lines = file.read_text().splitlines(keepends=True)
                if "import storage\n" in lines:
                    file.write_text("".join(l for l in lines if l != "import storage\n"))
        for kind in KINDS:
            proc = "gap_loop" if kind == "reserve_loop" else kind + "_run"
            source = native.export(kind, root / "bench/deque-gap" / (kind + ".vive"), proc)
            objects[role, kind] = "vive_" + kind, native.object(source, kind, flags=["-march=x86-64-v3"])
    cpp = object_file("cpp-wrap", bench / "controls.cpp", cxx=True)
    gap = object_file("cpp-gap", HERE / "gap.cpp", cxx=True)
    for kind in KINDS:
        objects["cpp", kind] = ("run_gap_loop", gap) if kind == "reserve_loop" else ("run_" + kind, cpp)
    rust_runtime = {}
    for name, src in (("wrap", bench / "controls.rs"), ("gap", HERE / "gap.rs")):
        crate = "relocation_" + name
        command([args.rustc, "--edition=2021", "--crate-type=staticlib", "--crate-name", crate,
                 "--emit=obj,link", "-Ccodegen-units=1", "-Copt-level=3", "-Cpanic=abort",
                 "-Ctarget-cpu=x86-64-v3", src, "--out-dir", out])
        for kind in KINDS:
            if (name == "gap") == (kind == "reserve_loop"):
                objects["rust", kind] = ("run_gap_loop" if name == "gap" else "run_" + kind, out / (crate + ".o"))
                rust_runtime[kind] = out / ("lib" + crate + ".a")
    observer = ROOT / "core/bench/owned-vector"
    audit = object_file("glibc-audit", observer / "alloc_audit.c") if "allocation" in args.metrics else None
    executables, symbols, links = {}, {}, []
    for (role, kind), (symbol, body) in objects.items():
        modes = ("elapsed", "allocation") if audit and kind != "reserve_loop" else ("elapsed",)
        for metric in modes:
            host = object_file(role + "-" + kind + "-" + metric, HERE / "clock.c",
                               extra=["-DENTRY=" + symbol, "-I", observer] + (["-DALLOCATIONS"] if metric == "allocation" else []))
            orders = LAYOUTS if kind != "reserve_loop" and metric == "elapsed" else LAYOUTS[:1]
            for layout in orders:
                exe = out / "-".join((role, kind, layout, metric))
                ordered = [host, body] if layout == "clock-first" else [body, host]
                libs = [rust_runtime[kind], "-pthread", "-ldl", "-lm"] if role == "rust" else []
                command([args.cxx if role == "cpp" else args.cc, *ordered, *([audit] if metric == "allocation" else []),
                         *libs, "-o", exe])
                executables[role, kind, layout, metric], symbols[role, kind] = exe, symbol
                if metric == "elapsed":
                    addresses = {m[2]: int(m[0], 16) for line in command(["nm", "-n", exe]).stdout.splitlines()
                                 if len(m := line.split()) == 3 and m[2] in ("main", symbol)}
                    if (addresses["main"] < addresses[symbol]) != (layout == "clock-first"):
                        raise RuntimeError(f"Link order did not place {symbol} on the requested side of main in {exe}")
                    links.append(dict(role=role, kind=kind, layout=layout, main=addresses["main"], entry=addresses[symbol]))
    return bench, executables, symbols, links


def sibling_ticks(cpu):
    prefix = "cpu" + str(cpu) + " "
    words = next(l for l in Path("/proc/stat").read_text().splitlines() if l.startswith(prefix)).split()[1:]
    return sum(int(words[k]) for k in (0, 1, 2, 5, 6, 7))


def child(exe, n, mode, reps, digest, *, observe=False, prefix=(), sibling=None):
    first = sibling_ticks(sibling) if sibling is not None else None
    p = command([*prefix, exe, n, mode, reps, digest, int(observe)])
    ticks = sibling_ticks(sibling) - first if first is not None else None
    wall, thread, total = map(int, p.stdout.split())
    return dict(wall_ns=wall, thread_ns=thread, digest=total, sibling_busy_ticks=ticks,
                batch_admitted=not reps or thread >= wall * .98 and ticks in (0, None)), p.stderr


def regrade_original(table, tape):
    receipt = json.loads((HERE / "original.json").read_text())["clock"]
    for r in table:
        kind, repeats = r["case"], int(r["repeats"])
        if int(r["digest"]) != (tape[kind, 65536, 2] * repeats & MASK):
            raise RuntimeError(f"Original lifecycle digest differs for {kind}")
        admitted = int(r["thread_ns"]) >= .98 * int(r["wall_ns"]) and int(r["sibling_busy_ticks"]) == 0
        if admitted != (r["batch_admitted"] == "True"):
            raise RuntimeError(f"Original admission differs for {kind}")
    measured = [r for r in table if r["stage"] == "full"]
    admitted_groups = 0
    for i in range(0, len(measured), 3):
        group = measured[i:i + 3]
        admitted = all(r["batch_admitted"] == "True" for r in group)
        if len({(r["case"], r["layout"], r["group"]) for r in group}) != 1 or {r["arm"] for r in group} != {"base", "trial", "cpp"}:
            raise RuntimeError("Original group is incomplete")
        if any((r["group_admitted"] == "True") != admitted for r in group):
            raise RuntimeError("Original group admission differs")
        admitted_groups += admitted
    accepted = [r for r in measured if r["group_admitted"] == "True"]
    summaries = {}
    for name, historical in receipt["summary"].items():
        groups = {}
        for r in accepted:
            if r["case"] + "/" + r["layout"] == name:
                groups.setdefault(r["group"], {})[r["arm"]] = int(r["wall_ns"]) / int(r["repeats"])
        summary = dict(balanced_blocks=len(groups),
                       median_ns={role: median(g[role] for g in groups.values()) for role in ("base", "trial", "cpp")},
                       paired_trial_over={role: median(g["trial"] / g[role] for g in groups.values()) for role in ("base", "cpp")})
        if summary != historical: raise RuntimeError(f"Original accepted group summary differs for {name}")
        summaries[name] = summary
    pilots = sum(r["stage"] == "pilot" for r in table)
    return dict(digest_and_admission_checks=len(table), pilots=pilots, measured=len(table)-pilots,
                accepted_processes=len(accepted), admitted_groups=admitted_groups,
                attempted_groups=len(measured) // 3, paired=summaries)


def execute(args, out):
    bench, executables, symbols, links = compile_units(args, out)
    table = list(csv.DictReader((bench / "results/clang-storage-relocation.tsv").open(), delimiter="\t"))
    sizes = [0, 1, 31, 257, 4096, 65536]
    tape = {(k, n, m): expected(k, n, m) for k in KINDS for n in sizes for m in (range(2) if k == "reserve_loop" else range(4))}
    original_regrade = regrade_original(table, tape)
    roles = list(dict.fromkeys(k[0] for k in executables))
    checks, allocations, guest, samples = [], [], [], []
    for role in roles:
        for kind in KINDS:
            exe = executables[role, kind, "clock-first", "elapsed"]
            for n in (0, 1, 31, 257):
                for mode in range(2 if kind == "reserve_loop" else 4):
                    digest = tape[kind, n, mode]
                    child(exe, n, mode, 0, digest, observe=True)
                    checks.append(dict(role=role, kind=kind, n=n, mode=mode, digest=digest))
    n = 65536 if args.profile == "original" else 4096
    for role in roles:
        for kind in KINDS:
            exe = executables[role, kind, "clock-first", "elapsed"]
            modes = (0, 1) if kind == "reserve_loop" else (2,)
            for mode in modes:
                digest = tape[kind, n, mode]
                if "instructions" in args.metrics:
                    cg = out / ("callgrind." + role + "." + kind + "." + str(mode))
                    prefix = [args.valgrind, "--tool=callgrind", "--quiet", "--collect-atstart=no",
                              "--toggle-collect=" + symbols[role, kind], "--callgrind-out-file=" + str(cg)]
                    child(exe, n, mode, 0, digest, observe=True, prefix=prefix)
                    ir = int(re.search(r"^totals: (\d+)", cg.read_text(), re.M)[1])
                    if not ir: raise RuntimeError("Empty guest instruction region")
                    guest.append(dict(role=role, kind=kind, n=n, mode=mode, ir=ir, digest=digest))
                if "allocation" in args.metrics and kind != "reserve_loop":
                    audit = executables[role, kind, "clock-first", "allocation"]
                    _, data = child(audit, n, mode, 0, digest, observe=True)
                    malloc, calloc, new, free, resized, payloads = map(int, data.split())
                    if malloc + calloc + new != free or kind == "wrap_owners" and payloads != n + 1:
                        raise RuntimeError(f"Unbalanced {role} {kind} lifetime")
                    allocations.append(dict(role=role, kind=kind, n=n, malloc=malloc, calloc=calloc,
                                            realloc_null=new, frees=free, resizes=resized, requests_of_16_bytes=payloads))
    rng = random.Random(args.seed)
    if "elapsed" in args.metrics:
        for cohort, arms in (("historical", ["base", "broad", "cpp"]),
                             ("selected", [r for r in ("before", "after", "cpp", "rust") if r in roles])):
            count = args.blocks if args.blocks is not None else (6 if cohort == "historical" else 2 * len(arms))
            orders = list(permutations(arms)) if cohort == "historical" else [arms[i:] + arms[:i] for i in range(len(arms))]
            rng.shuffle(orders)
            for kind in KINDS[:2]:
                for layout in LAYOUTS:
                    historical = [x for x in table if x["case"] == kind and x["layout"] == layout]
                    full_reps = int(next(x for x in historical if x["stage"] == "full")["repeats"])
                    reps = full_reps if args.profile == "original" else (384 if kind == "wrap_words" else 64)
                    digest = tape[kind, n, 2]
                    if count:
                        pilot_reps = int(next(x for x in historical if x["stage"] == "pilot")["repeats"])
                        for role in arms:
                            obs, _ = child(executables[role, kind, layout, "elapsed"], n, 2, pilot_reps, digest, sibling=args.sibling)
                            samples.append(dict(cohort=cohort, kind=kind, layout=layout, stage="pilot", group=-1,
                                                attempt=0, role=role, repeats=pilot_reps, **obs))
                    for group in range(count):
                        attempt = 0
                        while True:
                            batch = []
                            for role in orders[group % len(orders)]:
                                obs, _ = child(executables[role, kind, layout, "elapsed"], n, 2, reps, digest, sibling=args.sibling)
                                batch.append(dict(cohort=cohort, kind=kind, layout=layout, stage="full", group=group,
                                                  attempt=attempt, role=role, repeats=reps, **obs))
                            admitted = all(x["batch_admitted"] for x in batch)
                            samples.extend(dict(group_admitted=admitted, **x) for x in batch)
                            if admitted: break
                            attempt += 1
    identical = []
    for kind in KINDS[:2]:
        for layout in LAYOUTS:
            same = filecmp.cmp(executables["broad", kind, layout, "elapsed"], executables["selected", kind, layout, "elapsed"], shallow=False)
            if not same: raise RuntimeError(f"Historical broad/final wrapped products differ for {kind}, {layout}")
            identical.append(dict(kind=kind, layout=layout, original_broad_and_final_elf_equal=same))
    sparse_same = filecmp.cmp(executables["base", "reserve_loop", "clock-first", "elapsed"],
                              executables["selected", "reserve_loop", "clock-first", "elapsed"], shallow=False)
    matched = []
    if "before" in roles:
        for kind in KINDS:
            for layout in (LAYOUTS[:1] if kind == "reserve_loop" else LAYOUTS):
                same = filecmp.cmp(executables["before", kind, layout, "elapsed"],
                                   executables["after", kind, layout, "elapsed"], shallow=False)
                matched.append(dict(kind=kind, layout=layout, elf_equal=same))
    return dict(source=SOURCE, public_carry=CARRY, profile=args.profile, seed=args.seed, cpu=args.cpu, sibling=args.sibling,
                n=n, original_regrade=original_regrade, checks=checks, original_broad_and_final=identical, sparse_base_and_final_elf_equal=sparse_same,
                before_and_after=matched, link_positions=links,
                allocation=allocations, guest=guest, samples=samples)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--before-core", type=Path, default=os.getenv("VIVE_BENCH_BEFORE_CORE"))
    p.add_argument("--after-core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")))
    p.add_argument("--cc", default=os.getenv("CC", "clang"))
    p.add_argument("--cxx", default=os.getenv("CXX", "clang++"))
    p.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    p.add_argument("--valgrind", default="valgrind")
    p.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    p.add_argument("--metrics", default="elapsed,allocation,instructions")
    p.add_argument("--blocks", type=int)
    p.add_argument("--seed", type=int, default=20261102)
    p.add_argument("--cpu", type=int)
    p.add_argument("--sibling", type=int)
    p.add_argument("--out", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if platform.system() != "Linux" or platform.machine() not in ("x86_64", "amd64"):
        p.error("The original Clang storage outlining and ELF placement receiver requires x86-64 Linux")
    args.metrics = set(args.metrics.split(","))
    if not args.metrics <= {"checks", "elapsed", "allocation", "instructions"}: p.error("unknown metric")
    if args.cpu is not None: os.sched_setaffinity(0, {args.cpu})
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vive-deque-relocation-") as scratch:
        out = (args.out or Path(scratch)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        data = execute(args, out)
    data["elapsed_seconds"] = time.monotonic() - start
    body = json.dumps(data, separators=(",", ":")) + "\n"
    if args.output: args.output.write_text(body)
    else: print(body, end="")


if __name__ == "__main__":
    main()
