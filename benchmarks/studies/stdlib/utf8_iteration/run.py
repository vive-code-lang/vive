"""Replay checked, Rust and ICU UTF-8 iterator instruction counts on the original frames."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.utf8_iteration.prepare import CACHE, ORIGINAL, REPO, producer, programs


def case_key(row, tools):
    return (int(row["n"]), tools["SHAPES"].index(row["input"]), tools["DIRECTIONS"].index(row["direction"]),
            tools["ITERATORS"].index(row["iterator"]))


def original_marks(directory, selected, tools):
    saved = {(role, n, shape, style, family, scope): (pid, total, gold)
             for pid, role, n, shape, style, family, scope, total, gold
             in json.loads((directory / "profiles.json").read_text())}
    for key, row in selected.items():
        n, shape, style, family = key
        worker = "byte_stream" if family == 2 else "char_stream"
        gold = tools["expected"](*key)
        for role in tools["ROLES"]:
            for scope in ("whole", "iteration"):
                trace = directory / f"{role}-{n}-{shape}-{style}-{family}-{scope}.callgrind"
                pid, value, edges = tools["read"](trace, [worker] if scope == "whole" else [])
                if (pid, value, gold) != saved[role, *key, scope] or value != int(row[role + "_" + scope]):
                    raise ValueError(f"the saved result, PID or instruction count changed in {trace}")
                if scope == "whole" and edges[worker] != int(row[role + "_iteration"]):
                    raise ValueError(f"the enclosing call edge changed in {trace}")
    return {"regraded_original_Ir": 6 * len(selected), "regraded_call_edges": 3 * len(selected)}


def frames(directory, inputs, tools, jobs):
    def check(key):
        n, shape, style, family = key
        contents = tools["expected_frame"](*key)
        expected = struct.pack("<Q", len(contents) // 16) + contents + b"\xa5" * (16 * n + 1 - len(contents))
        data = tools["input_bytes"](n, shape)
        for role in tools["ROLES"]:
            result = subprocess.run([directory / (role + "-frames"), str(n), str(style), str(family)],
                                    input=data, capture_output=True, check=True)
            if result.stderr or result.stdout != expected:
                raise ValueError(f"{role} changed the count, emitted records or unwritten bytes for {key}")
        return {"input": list(key), "records": len(contents) // 16, "bytes_per_provider": len(expected),
                "digest": tools["expected"](*key)}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = list(pool.map(check, inputs))
    return {"complete_frames": len(rows) * len(tools["ROLES"]), "frames": rows}


def measured(directory, raw, selected, tools, jobs):
    rows, controls, marks = tools["measure"](directory, raw, selected, jobs=jobs)
    observations = []
    for row in rows:
        key = case_key(row, tools)
        for role in tools["ROLES"]:
            for region in ("whole", "iteration"):
                field = role + "_" + region
                observations.append({"input": list(key), "role": role, "region": region,
                                     "observed_Ir": row[field], "original_Ir": int(selected[key][field])})
    return {"checked_output_digests": len(controls), "guest_counts": len(marks),
            "matched_call_edges": len(controls),
            "exact_original_Ir": sum(r["observed_Ir"] == r["original_Ir"] for r in observations),
            "observations": observations}


def main():
    tools = producer()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--treatment", choices=(*ORIGINAL, "all"), default="reverse-ascii")
    parser.add_argument("--size", type=int, choices=(4096, 65536), default=4096)
    parser.add_argument("--shape", choices=tools["SHAPES"], default="mixed")
    parser.add_argument("--direction", choices=tools["DIRECTIONS"], default="reverse")
    parser.add_argument("--iterator", choices=tools["ITERATORS"], default="char_indices")
    parser.add_argument("--all", action="store_true", help="run all 36 historical counter inputs")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--cache", type=Path, default=CACHE)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--original-traces", type=Path, help="regrade original traces and their recorded digests")
    mode.add_argument("--archived-programs", type=Path, help="one treatment's original executables named vive, rust and icu")
    mode.add_argument("--check-only", action="store_true", help="compare every output byte, record count and poison suffix")
    parser.add_argument("--out", type=Path, help="retain raw Callgrind files and report.json")
    args = parser.parse_args()
    if args.archived_programs and args.treatment == "all":
        parser.error("--archived-programs selects one treatment")
    treatments = list(ORIGINAL) if args.treatment == "all" else [args.treatment]
    result = {"treatments": {}}
    with tempfile.TemporaryDirectory() as temp:
        out = args.out or Path(temp)
        out.mkdir(parents=True, exist_ok=True)
        for name in treatments:
            source = ORIGINAL[name]
            table = {case_key(row, tools): row for row in source["rows"]}
            key = (args.size, tools["SHAPES"].index(args.shape), tools["DIRECTIONS"].index(args.direction),
                   tools["ITERATORS"].index(args.iterator))
            selected = table if args.all else {key: table[key]}
            start = time.monotonic()
            if args.original_traces:
                data = original_marks(args.original_traces / source["directory"], selected, tools)
            else:
                directory = args.archived_programs or programs(REPO.resolve(), args.cache.resolve(), name)
                if args.check_only:
                    inputs = product((0, 16, 4096, 65536), range(2), range(3), range(3)) if args.all else selected
                    data = frames(directory, inputs, tools, args.jobs)
                else:
                    data = measured(directory, out / name, selected, tools, args.jobs)
            result["treatments"][name] = data | {"source": source["source"], "issuer": source["issuer"],
                                                 "seconds": time.monotonic() - start}
        (out / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({name: {k: v for k, v in row.items() if k not in ("observations", "frames")}
                      for name, row in result["treatments"].items()}, indent=2))


if __name__ == "__main__":
    main()
