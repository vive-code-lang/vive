"""Observe complete priority-heap append, bulk construction, sorted extraction and online work."""
import argparse
from contextlib import redirect_stdout
import csv
import gzip
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from unittest.mock import patch

import prepare

QUICK = [("append_words", 3), ("heap_build_owners", 1), ("heap_sorted_words", 3), ("heap", 1)]
ARMS = ("vive", "previous", "rust", "cpp")


def grade_history(tape, oracle):
    timings = tape["timings"]
    children = {}
    for event in tape["dispatch"]:
        if event["event"] == "launch":
            children[event["pid"]] = event
        elif event["event"] == "output":
            child = children[event["pid"]]
            app, n, mode, repeats = child["argv"]
            kind = app.rsplit("-", 1)[0]
            digest, elapsed = map(int, event["stdout"].split())
            expected = oracle(kind, int(n), int(mode)) * int(repeats) & ((1 << 64) - 1)
            if event["status"] or digest != expected:
                raise ValueError(("original child", event["pid"], kind))
            child["elapsed"] = elapsed
    pilots = len(children) - len(timings)
    for child, row in zip(list(children.values())[pilots:], timings):
        if (child["argv"] != [row["case"] + "-" + row["app"], row["n"], row["mode"], row["repeats"]]
                or child["elapsed"] != int(row["elapsed_ns"])
                or int(row["digest"]) != oracle(row["case"], int(row["n"]), int(row["mode"]))):
            raise ValueError(("original timing row", row))
    for row in tape["allocations"]:
        if int(row["digest"]) != oracle(row["case"], int(row["n"]), int(row["mode"])):
            raise ValueError(("original allocation row", row))
    return {"geometries": len({(x["case"], x["n"], x["mode"]) for x in timings}),
            "timed_children": len(timings), "pilots": pilots, "allocation_rows": len(tape["allocations"])}


def observe(args, algorithms, oracle, product, tape, modes, sizes, roles):
    fields = ("malloc", "calloc", "initial_realloc", "frees", "resizes", "size16")
    original = {(r["case"], int(r["n"]), int(r["mode"]), r["app"]): r for r in tape["allocations"]}
    group = {kind: folder for folder, kinds in prepare.SOURCES["roots"].items() for kind in kinds}
    receipts = []
    with tempfile.TemporaryDirectory(prefix="priority-heap-") as temporary:
        directory = Path(temporary)
        for kind, mode in modes:
            for name, actual in roles.items():
                alias = directory / (kind + "-" + name)
                for suffix in ("", "-audit"):
                    link = Path(str(alias) + suffix)
                    if not link.exists():
                        link.symlink_to(product / group[kind] / (kind + "-" + actual + suffix))
                for n in sizes:
                    _, output = algorithms.invoke(directory, kind, n, mode, name, audit=True, oracle=oracle)
                    counts = list(map(int, output.split()))
                    expected = original[kind, n, mode, actual if actual in ARMS else "vive"]
                    if counts != [int(expected[f]) for f in fields]:
                        raise ValueError(("allocator", kind, n, mode, actual, counts, expected))
                    receipts.append({"case": kind, "n": n, "mode": mode, "arm": actual,
                                     "digest": oracle(kind, n, mode), **dict(zip(fields, counts))})
        algorithms.SIZES = sizes
        algorithms.SEED = args.seed
        children = []
        def capture(*argv):
            started = time.time_ns()
            process = subprocess.Popen([str(arg) for arg in argv], text=True, stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE)
            mask = sorted(os.sched_getaffinity(process.pid))
            stdout, stderr = process.communicate()
            result = subprocess.CompletedProcess(argv, process.returncode, stdout, stderr)
            result.check_returncode()
            children.append({"pid": process.pid, "argv": [Path(argv[0]).name, *map(str, argv[1:])],
                             "affinity": mask, "start_utc_ns": started, "end_utc_ns": time.time_ns(),
                             "status": process.returncode, "stdout": stdout, "stderr": stderr})
            return result
        with patch.object(algorithms, "run", capture), redirect_stdout(io.StringIO()):
            algorithms.measure(directory, args.cpu, modes, oracle=oracle, repeats=1, apps=tuple(roles),
                               target_ms=180 if args.original else args.target_ms)
        with (directory / "timings.tsv").open() as stream:
            timings = list(csv.DictReader(stream, delimiter="\t"))
        for row in timings:
            row["app"] = roles[row["app"]]
        return {"roles": roles, "allocations": receipts, "timings": timings, "children": children,
                "pilots": len(children) - len(timings)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", action="store_true", help="regrade the retained elapsed and allocator rows")
    parser.add_argument("--original", action="store_true", help="run the original 180-ms, 52-cell comparison")
    parser.add_argument("--full", action="store_true", help="run every geometry with bounded child durations")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--target-ms", type=int, default=3)
    parser.add_argument("--seed", type=int, default=20261026)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path)
    prepare.arguments(parser)
    args = parser.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    args.issuer_cache = (args.issuer_cache or args.cache).resolve()
    trees = prepare.source(args)
    algorithms, oracles = prepare.modules(trees)
    def oracle(kind, n, mode):
        return oracles[kind](kind, n, mode)
    tape = json.load(gzip.open(prepare.HERE / "history.json.gz", "rt"))
    result = {"source": prepare.SOURCES["candidate"], "parent": prepare.SOURCES["parent"],
              "issuer": prepare.SOURCES["issuer"]}
    if args.history:
        result["original"] = grade_history(tape, oracle)
    else:
        product = prepare.products(args, trees, algorithms, not args.original)
        result["prepared"] = str(product)
        if not args.prepare_only:
            args.cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
            modes = sorted({(r["case"], int(r["mode"])) for r in tape["allocations"]})
            if not args.original and not args.full:
                modes = QUICK
            sizes = (4096, 65536) if args.original or args.full else (4096,)
            if args.original:
                modes = [(kind, mode) for kinds in prepare.SOURCES["roots"].values() for kind in kinds
                         for mode in range(2 if kind == "heap" else 4)]
            result["original_roles"] = observe(args, algorithms, oracle, product, tape, modes, sizes,
                                               dict(zip(ARMS, ARMS)))
            if not args.original:
                result["frozen_roles"] = observe(args, algorithms, oracle, product, tape, modes, sizes,
                                                 dict(zip(ARMS, ("after", "before", "rust", "cpp"))))
    output = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
