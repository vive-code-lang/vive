"""Count complete ordered projections or their separate construction, traversal and drop regions."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.ordered_projection_marks.prepare import CACHE, ORIGINAL, REPO, actor

DEFAULTS = {"whole": ("projection-cost",), "phases": (
    "actual-forwarding-control-cost", "checked-forwarded-cost", "tree-cxx-products")}


def selected(args, parser):
    families = ORIGINAL["families"]
    available = {name for name, family in families.items()
                 if (ORIGINAL["cells"][family["occurrences"][0][1]]["phase"] == "whole") == (args.scope == "whole")}
    if args.list:
        for name in sorted(available):
            family = families[name]
            print(f"{name}\t{len(family['occurrences'])} original marks\t{family['source'][:10]}")
        return []
    names = args.family or (sorted(available) if args.all else DEFAULTS[args.scope])
    if any(name not in available for name in names):
        parser.error("choose a family from " + ", ".join(sorted(available)))
    inputs = args.input or (None if args.all else ["keys-mixed"])
    phases = args.phase or (None if args.all or args.scope == "whole" else ["traverse"])
    if args.scope == "whole" and args.phase:
        parser.error("--phase selects a separate construction, traversal or drop mark")
    rows = []
    for name in names:
        for label, uid, count in families[name]["occurrences"]:
            cell = ORIGINAL["cells"][uid]
            if (inputs is None or cell["input"] in inputs) and (phases is None or cell["phase"] in phases):
                rows.append({"family": name, "case": label, "operation": uid, "actor": cell["actor"], "original_Ir": count})
    if not rows:
        parser.error("no original marks matched the selected family, input and phase")
    return rows


def count(path):
    text = path.read_text()
    if re.search(r"^events: (.*)$", text, re.M)[1] != "Ir":
        raise ValueError(f"{path} has another event set")
    value = int(re.search(r"^totals: (\d+)$", text, re.M)[1])
    if not 0 < value < 1 << 63:
        raise ValueError(f"{path} has an invalid guest instruction count")
    return value


def original_marks(rows, root):
    for row in rows:
        family = ORIGINAL["families"][row["family"]]
        stem = root / family["packet"] / row["family"] / row["case"]
        cell = ORIGINAL["cells"][row["operation"]]
        if count(stem.with_suffix(".callgrind")) != row["original_Ir"]:
            raise ValueError(f"original instruction count changed for {stem}")
        if stem.with_suffix(".stdout").read_text() != ORIGINAL["outputs"][cell["expected"]]:
            raise ValueError(f"original complete output changed for {stem}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=DEFAULTS)
    parser.add_argument("--family", action="append")
    parser.add_argument("--input", action="append", choices=sorted({c["input"] for c in ORIGINAL["cells"].values()}))
    parser.add_argument("--phase", action="append", choices=("build", "traverse", "drop"))
    parser.add_argument("--all", action="store_true", help="include every original family, input and phase in this scope")
    parser.add_argument("--list", action="store_true", help="list the historical source treatments")
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--archived-products", type=Path, help="root of the original packet directories")
    parser.add_argument("--regrade-only", action="store_true", help="verify selected raw traces and outputs in --archived-products")
    parser.add_argument("--check-only", action="store_true", help="run and compare the complete output without Callgrind")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--out", type=Path, help="save raw Callgrind files and report.json")
    args = parser.parse_args()
    rows = selected(args, parser)
    if args.list:
        return
    operations = list(dict.fromkeys(r["operation"] for r in rows))
    programs = list(dict.fromkeys(ORIGINAL["cells"][uid]["actor"] for uid in operations))
    result = {"scope": args.scope, "families": sorted({r["family"] for r in rows}),
              "original_marks": len(rows), "distinct_operations": len(operations), "programs": len(programs)}
    if args.regrade_only:
        if not args.archived_products:
            parser.error("--regrade-only requires the original packet root in --archived-products")
        original_marks(rows, args.archived_products)
        result["regraded_original_marks"] = len(rows)
    else:
        start = time.monotonic()
        with ThreadPoolExecutor(max_workers=args.jobs) as pool, tempfile.TemporaryDirectory() as temporary:
            if args.archived_products:
                binaries = {name: args.archived_products / ORIGINAL["actors"][name]["origins"][0] for name in programs}
            else:
                binaries = dict(zip(programs, pool.map(lambda name: actor(REPO.resolve(), args.cache.resolve(), name),
                                                        programs), strict=True))
            result["program_prepare_seconds"] = time.monotonic() - start
            result["program_files"] = {name: str(path) for name, path in binaries.items()}
            raw = args.out or Path(temporary)
            raw.mkdir(parents=True, exist_ok=True)

            def measure(uid):
                cell = ORIGINAL["cells"][uid]
                trace = raw / (uid + ".callgrind")
                command = [] if args.check_only else ["valgrind", "--quiet", "--tool=callgrind", "--instr-atstart=no",
                                                       "--callgrind-out-file=" + str(trace)]
                process = subprocess.run([*command, binaries[cell["actor"]], *cell["argv"]],
                                         input=ORIGINAL["frames"][cell["frame"]], capture_output=True, text=True, check=True)
                if process.stderr or process.stdout != ORIGINAL["outputs"][cell["expected"]]:
                    raise ValueError(f"{uid} changed the complete {cell['input']} output: {process.stderr[:300]}")
                return None if args.check_only else count(trace)

            started = time.monotonic()
            observed = dict(zip(operations, pool.map(measure, operations), strict=True))
            result["execution_seconds"] = time.monotonic() - started
            result["verified_complete_outputs"] = len(operations)
            if not args.check_only:
                for row in rows:
                    row["observed_Ir"] = observed[row["operation"]]
                result["exact_original_marks"] = sum(r["observed_Ir"] == r["original_Ir"] for r in rows)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "report.json").write_text(json.dumps(result | {"marks": rows}, indent=2) + "\n")
    if len(rows) <= 12:
        result["marks"] = rows
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
