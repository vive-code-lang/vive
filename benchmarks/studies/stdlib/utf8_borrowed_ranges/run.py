"""Measure full UTF-8 range requests and the range loop on the original byte inputs."""
import argparse
import csv
import gzip
import json
from pathlib import Path
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib import paired_clock
from benchmarks.studies.stdlib.utf8_borrowed_ranges.prepare import CACHE, ISSUERS, REPO, SOURCE, clocks, markers, producer

with gzip.open(HERE / "original.json.gz", "rt") as stream:
    ORIGINAL = json.load(stream)
GOLDS = {(n, shape, rounds): value for n, shape, rounds, value in ORIGINAL["reference_outputs"]}


def grade(family):
    record = ORIGINAL | {"table": [r | {"vive_ns": r["raw_ns"]} for r in ORIGINAL["table"]]}
    return paired_clock.validate(family, record)


def resolve(args, role, layout):
    directory = args.archived_products or clocks(REPO.resolve(), args.cache.resolve())
    return directory / ("raw" if role == "candidate" else role) / layout


def instruction_study(mode, argv):
    parser = argparse.ArgumentParser(description="Check whole UTF-8 requests and their isolated range-loop instruction counts.")
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--archived-products", type=Path, help="original profiling executables named vive, rust and icu")
    parser.add_argument("--original-traces", type=Path, help="regrade the actual original Callgrind files")
    parser.add_argument("--size", type=int, choices=(64, 65536), default=65536)
    parser.add_argument("--shape", choices=("ascii", "mixed"), default="ascii")
    parser.add_argument("--rounds", type=int, choices=(64, 4096), default=64)
    parser.add_argument("--all", action="store_true", help="include both sizes, input shapes and query counts")
    parser.add_argument("--check-only", action="store_true", help="run the full result controls without profiling")
    parser.add_argument("--out", type=Path, help="save the Callgrind files, TSV and report.json")
    args = parser.parse_args(argv)
    component = "utf8-borrow" if mode == "borrowed" else "utf8-view"
    table = ROOT / "core/bench" / component / "results/instructions.tsv"
    with table.open() as stream:
        original = {(int(r["n"]), int(r["shape"] == "mixed"), int(r["rounds"])): r
                    for r in csv.DictReader(stream, delimiter="\t")}
    chosen = list(original) if args.all else [(args.size, int(args.shape == "mixed"), args.rounds)]
    tools = producer()
    result = {"source": SOURCE, "issuer": ISSUERS[mode], "input_mode": mode, "inputs": len(chosen)}
    if args.original_traces:
        checks = 0
        for n, shape, rounds in chosen:
            prior = original[n, shape, rounds]
            for role in tools["ROLES"]:
                for scope, symbol in tools["SCOPES"]:
                    path = args.original_traces / f"{role}-{n}-{shape}-{rounds}-{scope}.callgrind"
                    _, total, edges = tools["read"](path, ["range_loop"] if scope == "whole" else [])
                    if total != int(prior[role + "_" + scope]):
                        raise ValueError(f"changed original {role}/{scope} trace for {n, shape, rounds}")
                    if scope == "whole" and edges["range_loop"] != int(prior[role + "_views"]):
                        raise ValueError(f"changed original whole-call range_loop edge in {path}")
                    checks += 1
        result["regraded_original_Ir"] = checks
    else:
        programs = args.archived_products or markers(REPO.resolve(), args.cache.resolve(), mode)
        if args.check_only:
            if args.all:
                chosen = [key for key in GOLDS if key[0] in (0, 7, 64, 65536)]
            result["inputs"] = len(chosen)
            for key in chosen:
                for role in tools["ROLES"]:
                    if int(tools["run"]([programs / role, *map(str, key)])) != GOLDS[key]:
                        raise ValueError(f"{role} changed the complete range result for {key}")
            result["checked_outputs"] = len(chosen) * len(tools["ROLES"])
        else:
            with tempfile.TemporaryDirectory() as temporary:
                raw = args.out or Path(temporary)
                start = time.monotonic()
                rows, profiles, controls = tools["measure"](programs, raw, chosen, expected=GOLDS)
                result["execution_seconds"] = time.monotonic() - start
                comparisons = []
                for row in rows:
                    key = row["n"], int(row["shape"] == "mixed"), row["rounds"]
                    for role in tools["ROLES"]:
                        for scope, _ in tools["SCOPES"]:
                            field = role + "_" + scope
                            comparisons.append({"n": row["n"], "shape": row["shape"], "rounds": row["rounds"],
                                                "role": role, "region": scope, "original_Ir": int(original[key][field]),
                                                "observed_Ir": row[field]})
                result.update(checked_outputs=len(controls), guest_counts=len(profiles),
                              exact_original_Ir=sum(r["observed_Ir"] == r["original_Ir"] for r in comparisons),
                              matched_nested_edges=len(controls), observations=comparisons)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    if sys.argv[1:2] in (["borrowed"], ["owned"]):
        instruction_study(sys.argv[1], sys.argv[2:])
    else:
        paired_clock.run(("clocks",), {"clocks": "ascii-64"}, grade, resolve, "VIVE_UTF8_RANGE_CACHE",
                         "benchmarks/utf8-ranges", comparisons=("historical",))
