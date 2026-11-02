"""Count allocations and marked guest instructions on already-prepared collection queries."""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import products

HERE = products.HERE
ARCHIVE = {
    "deque-range": products.DEQUE.parent / "results/traversal-allocations.tsv",
    "slice-match": products.SLICE / "results/query-allocations.tsv",
    "slice-match-three-way": products.SLICE / "results/three-way-allocations.tsv",
}
INSTRUCTIONS = products.SLICE / "results/three-way-instructions.tsv"
HEAP = ("malloc", "calloc", "initial_realloc", "frees", "resizes", "sixteen_byte")
DELTA = ("live_blocks", "live_requested_bytes", "live_usable_bytes", "total_requested_bytes", "peak_requested_bytes")
SMALL = {0: 0, 4096: 32, 65536: 512}
MASK = (1 << 64) - 1


def table(path):
    with path.open() as f:
        return [{k: v if k in ("kind", "arm") else int(v) for k, v in row.items()}
                for row in csv.DictReader(f, delimiter="\t")]


def invoke(command):
    p = subprocess.run(list(map(str, command)), text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError(f"{command}\n{p.stderr or p.stdout}")
    return p


def heap_result(exe, n, mode, repeats, expected):
    p = invoke([exe, n, mode, repeats])
    observation = list(map(int, p.stdout.split()))
    fields = list(map(int, p.stderr.split()))
    if observation[0] != (repeats * expected) & MASK:
        raise ValueError((exe, n, mode, expected, observation))
    if len(fields) != 10 or len(observation) != 6:
        raise ValueError(f"incomplete glibc observation from {exe}: {fields}, {observation}")
    deltas = dict(zip(DELTA, observation[1:]))
    if fields[6:] != [deltas[k] for k in ("total_requested_bytes", "peak_requested_bytes", "live_requested_bytes", "live_usable_bytes")]:
        raise ValueError(f"interposer and query snapshots disagree for {exe}")
    return {"digest": expected, **dict(zip(HEAP, fields[:6])), **deltas}


def observe_control(out, args):
    exe = out / "query-observer-control"
    products.call([args.cc, "-std=c11", "-O2", "-fno-builtin", HERE / "observer_control.c",
                   out / "heap-driver.o", out / "audit.o", "-o", exe])
    row = heap_result(exe, 7, 2, 1, 11)
    expected = [1, 1, 1, 3, 1, 2, 0, 0, 0, 104, 80]
    if [row[k] for k in (*HEAP, *DELTA)] != expected:
        raise ValueError(f"prepared heap observer control differs: {row}")
    return row


def measure(out, metadata, selected, args):
    if args.cpus:
        os.sched_setaffinity(0, {int(n) for n in args.cpus.split(",")})
    control = observe_control(out, args)
    oracles = {"range": runpy.run_path(str(products.DEQUE / "measure.py"))["expected"],
               "query": runpy.run_path(str(products.SLICE / "measure.py"))["answer"]}
    selected_rows = {name: table(ARCHIVE[name]) for name in selected}
    ir_rows = table(INSTRUCTIONS) if "slice-match-three-way" in selected else []
    def key(row):
        return row["kind"], row["n"] if args.original else SMALL[row["n"]], row["mode"], row["arm"]
    def keys(rows):
        result = {key(row) for row in rows}
        if "vive-before" in metadata["issuers"]:
            result.update((kind, n, mode, "vive-before") for kind, n, mode, arm in tuple(result) if arm == "vive")
        return sorted(result)
    def expected(kind, n, mode):
        return oracles[kind.split("_")[0]](n, mode)

    def heap(task):
        kind, n, mode, arm = task
        return task, heap_result(out / f"{kind}-{arm}-heap", n, mode, 3, expected(kind, n, mode))
    def instructions(task):
        kind, n, mode, arm = task
        profile = out / f"callgrind-{kind}-{n}-{mode}-{arm}.out"
        p = invoke([args.valgrind, "--tool=callgrind", "--collect-atstart=no", "--toggle-collect=state_query",
                    "--callgrind-out-file=" + str(profile), out / f"{kind}-{arm}-ir", n, mode, 1])
        if int(p.stdout.strip()) != expected(kind, n, mode):
            raise ValueError(f"guest digest differs for {task}")
        lines = profile.read_text().splitlines()
        if "events: Ir" not in lines:
            raise ValueError(f"missing marked instruction event for {task}")
        ir = int(next(line.split()[1] for line in lines if line.startswith("totals: ")))
        if not ir:
            raise ValueError(f"the state_query marker was not entered for {task}")
        return task, ir

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        heaps = dict(pool.map(heap, keys([row for rows in selected_rows.values() for row in rows])))
        guest = dict(pool.map(instructions, keys(ir_rows)))
    studies = {}
    for name, rows in selected_rows.items():
        values = []
        for historic in rows:
            kind, n, mode, arm = key(historic)
            for actual in ([arm, "vive-before"] if arm == "vive" and "vive-before" in metadata["issuers"] else [arm]):
                live = heaps[kind, n, mode, actual]
                values.append({"kind": kind, "n": n, "archived_n": historic["n"], "mode": mode, "arm": actual,
                               "changed_heap_fields": [f for f in HEAP if live[f] != historic[f]], **live})
        studies[name] = {"original_table_rows": len(rows), "live_rows": len(values), "queries_per_prepared_fixture": 3, "heap": values}
    if ir_rows:
        values = []
        for historic in ir_rows:
            kind, n, mode, arm = key(historic)
            for actual in ([arm, "vive-before"] if arm == "vive" and "vive-before" in metadata["issuers"] else [arm]):
                values.append({"kind": kind, "n": n, "archived_n": historic["n"], "mode": mode, "arm": actual,
                               "Ir": guest[kind, n, mode, actual], "archived_Ir": historic["Ir"]})
        studies["slice-match-three-way"]["instructions"] = values
    return {"size_profile": "original" if args.original else "bounded", "machine": platform.machine(),
            "glibc": platform.libc_ver(), "affinity": sorted(os.sched_getaffinity(0)),
            "products": metadata, "positive_control": control, "unique_heap_observations": len(heaps),
            "unique_marked_instruction_observations": len(guest), "studies": studies}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("study", choices=(*ARCHIVE, "all"))
    cli.add_argument("--core", type=Path, default=products.CORE)
    cli.add_argument("--before-core", type=Path, help="also observe the earlier checked issuer")
    cli.add_argument("--lake")
    cli.add_argument("--original", action="store_true", help="use the archived 4,096/65,536 inputs instead of 32/512")
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--cpus", help="optional comma-separated Linux CPU IDs for untimed observers")
    cli.add_argument("--cc", default="clang")
    cli.add_argument("--cxx", default="clang++")
    cli.add_argument("--rustc", default="rustc")
    cli.add_argument("--valgrind", default="valgrind")
    reuse = cli.add_mutually_exclusive_group()
    reuse.add_argument("--prepare", type=Path, help="write portable checked units and stop before Linux linking")
    reuse.add_argument("--prepared", type=Path, help="use checked units from --prepare")
    reuse.add_argument("--built", type=Path, help="observe executables from a previous --out")
    cli.add_argument("--out", type=Path, help="retain linked clients and Callgrind profiles in a new directory")
    args = cli.parse_args()
    selected = list(ARCHIVE) if args.study == "all" else [args.study]
    templates = [r for name in selected for r in table(ARCHIVE[name])]
    kinds = sorted({r["kind"] for r in templates})
    cores = {"vive": args.core}
    if args.before_core:
        cores["vive-before"] = args.before_core
    if args.prepare:
        print(json.dumps(products.prepare(cores, args.prepare.resolve(), kinds, args.lake, args.jobs), indent=2))
        return
    if platform.system() != "Linux" or platform.machine() != "x86_64" or platform.libc_ver()[0] != "glibc":
        raise SystemExit("Observe these x86-64-v3 clients on Linux glibc. Use --prepare to export checked units on this host.")
    destination = nullcontext(args.built or args.out) if args.built or args.out else tempfile.TemporaryDirectory(prefix="vive-prepared-queries-")
    with destination as directory:
        out = Path(directory).resolve()
        if args.built:
            metadata = json.loads((out / "products.json").read_text())
        else:
            out.mkdir(parents=True, exist_ok=True)
            prepared = args.prepared.resolve() if args.prepared else out / "prepared"
            if not args.prepared:
                products.prepare(cores, prepared, kinds, args.lake, args.jobs)
            issuers = json.loads((prepared / "issuers.json").read_text())
            arms = sorted({r["arm"] for r in templates} | set(issuers))
            metadata = products.build(prepared, out, kinds, arms, args)
        print(json.dumps(measure(out, metadata, selected, args), indent=2))


if __name__ == "__main__":
    main()
