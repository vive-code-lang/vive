"""Compare a linked query-crate driver's JSONL output with the independent corpus."""
import argparse
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--driver", type=Path, required=True)
parser.add_argument("--cases", type=Path, required=True)
parser.add_argument("--report", type=Path, required=True)
parser.add_argument("--implementation", choices=["rust", "vive"], default="rust")
args = parser.parse_args()
raw_cases = args.cases.read_bytes()
run = subprocess.run([str(args.driver)], input=raw_cases, capture_output=True, check=True)
cases = raw_cases.splitlines()
results = run.stdout.splitlines()
if len(results) != len(cases):
    raise AssertionError(("result count", len(results), len(cases)))
counts = {"rejected": 0, "forward": 0, "reverse": 0}
for case_line, result_line in zip(cases, results):
    case = json.loads(case_line)
    result = json.loads(result_line)
    if result["id"] != case["id"] or result["actual"] != case["expected"]:
        raise AssertionError({"case": case, "result": result})
    usable, reverse = result["actual"]
    counts["reverse" if reverse else "forward" if usable else "rejected"] += 1
report = {
    "rust_revision": "76e33a06a85d4e5108a59f2aac92070df70e51de",
    "function": "query::planner::index_selection::can_be_ordered_by_index",
    "implementation": args.implementation,
    "cases": len(cases),
    "outcomes": counts,
    "scope": "actual linked query crate and original string inputs; independent expected results; " +
             ("Vive C export replaces the public helper with no Rust fallback; " if args.implementation == "vive" else "original Rust helper; ") +
             "no performance measurement",
}
args.report.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
