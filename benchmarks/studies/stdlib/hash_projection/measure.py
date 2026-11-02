"""Measure prepared hash operations under the source treatment and marked client that produced each count."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from prepare import ROOT, clocks, products, read


def instructions(path):
    text = path.read_text()
    rows = re.findall(r"^totals:\s*(\d+)", text, re.M) or re.findall(r"^summary:\s*(\d+)", text, re.M)
    return int(rows[-1])


def run(cell, program, frames, expected, trace, valgrind):
    args = [frames / value["frame"] if isinstance(value, dict) else value for value in cell["argv"]]
    result = subprocess.run(
        [valgrind, "--quiet", "--tool=callgrind", "--instr-atstart=no", "--callgrind-out-file=" + str(trace), program, *args],
        text=True, capture_output=True, check=True,
    )
    words = result.stdout.split()
    if cell["returns_clock"]:
        calls, width, wall, cpu = map(int, words)
        if min(wall, cpu) <= 0:
            raise ValueError(f"empty clock for {program}")
        output = f"{calls} {width}"
    else:
        output = " ".join(words)
    if output != expected:
        raise ValueError(f"output differs for {program}, argv={cell['argv']}, trace={trace}")
    return instructions(trace)


def main():
    history = read("originals")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=sorted(history["defaults"]))
    parser.add_argument("--treatment", help="original source treatment, such as libc-seek-profile")
    parser.add_argument("--case", help="substring of an original shape and role, such as keys-sparse257")
    parser.add_argument("--list", action="store_true", help="show original source treatments and marked observations")
    parser.add_argument("--all", action="store_true", help="run all original source treatments for this operation")
    parser.add_argument("--history-only", action="store_true", help="read the recorded marked values without building products")
    parser.add_argument("--expect-original", action="store_true", help="require the original guest instruction totals")
    parser.add_argument("--jobs", type=int, default=1, help="independent Callgrind processes")
    parser.add_argument("--traces", type=Path, help="keep named Callgrind traces for annotation")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_HASH_HISTORY_CACHE", ROOT / ".research-cache/hash-occupancy")))
    parser.add_argument("--issuer-root", type=Path, default=os.environ.get("VIVE_HASH_HISTORY_ISSUERS"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--valgrind", default="valgrind")
    args = parser.parse_args()
    marks = {label: row for label, row in history["marks"].items() if row["operation"] == args.operation}
    if args.list:
        for treatment in sorted({label.split("/")[0] for label in marks}):
            print(treatment, sum(label.startswith(treatment + "/") for label in marks), sep="\t")
        return
    if args.treatment or args.case:
        marks = {label: row for label, row in marks.items()
                 if (not args.treatment or label.split("/")[0] == args.treatment)
                 and (not args.case or args.case in label.split("/")[-1])}
    elif not args.all:
        marks = {label: marks[label] for label in history["defaults"][args.operation]}
    if not marks:
        parser.error("no original mark matches this selection")
    args.cache = args.cache.resolve()
    selected = {row["cell"]: history["cells"][row["cell"]] for row in marks.values()}
    report = {"operation": args.operation, "original_marks": len(marks), "distinct_source_inputs": len(selected)}
    if args.history_only:
        report["original"] = {label: row["Ir"] for label, row in marks.items()}
    else:
        linked = products(args, {row["actor"] for row in selected.values()})
        frames = args.cache / "marked/frames"
        for name, body in history["frames"].items():
            clocks.put(frames, name, body)
        with tempfile.TemporaryDirectory() as tmp:
            traces = args.traces or Path(tmp)
            traces.mkdir(parents=True, exist_ok=True)
            def observe(item):
                name, cell = item
                return name, run(cell, linked[cell["actor"]], frames, history["outputs"][cell["expected"]],
                                 traces / (name + ".callgrind"), args.valgrind)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                measured = dict(pool.map(observe, selected.items()))
        report["measurements"] = {
            label: {"cell": row["cell"], "original_Ir": row["Ir"], "observed_Ir": measured[row["cell"]],
                    "delta": measured[row["cell"]] - row["Ir"]}
            for label, row in marks.items()
        }
        changed = [label for label, row in report["measurements"].items() if row["delta"]]
        report["changed_marks"] = changed
        if args.expect_original and changed:
            raise ValueError(f"{len(changed)} marked counts changed; first is {changed[0]}")
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
