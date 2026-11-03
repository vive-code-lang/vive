"""Measure native object size and downstream compiler time on a prepared suite run."""
import argparse
import json
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval
from benchmarks.studies.core.optimizer.probe import text_bytes


def compile_command(commands, arm, product, output):
    if arm == "rust":
        command = next(row.copy() for row in commands if "--emit" in row)
        command[command.index("--emit") + 1] = f"obj={output}"
    else:
        command = next(row.copy() for row in commands if "-c" in row and product["object"] in row)
        command[command.index("-o") + 1] = str(output)
    return command


def measure(args):
    built = json.loads((args.built / "build.json").read_text())
    cases = {c["name"]: c["kernel"] for c in built["manifest"]["cases"]}
    selected = {cases[name] for name in args.case}
    rng = random.Random(args.seed)
    kernels = {}
    with tempfile.TemporaryDirectory() as scratch:
        for key, product in built["products"].items():
            folder = Path(product["driver"]).parent
            commands = json.loads((folder / "commands.json").read_text())
            arms = product["arms"]
            row = {"text_bytes": {arm: text_bytes(Path(detail["object"])) for arm, detail in arms.items()}}
            source = Path(product["inputs"])
            row["emitted_c_bytes"] = {arm: (source / (arm + ".c")).stat().st_size for arm in ("before", "after")}
            kernels[key] = row
            if key not in selected:
                continue
            invocations = {arm: compile_command(commands, arm, detail, Path(scratch) / (arm + ".o"))
                           for arm, detail in arms.items()}
            # In every four-block cycle each arm occupies each order position once.
            observations = []
            for trial in range(args.blocks + 1):
                if trial % 4 == 1 or trial == 0:
                    base = list(arms)
                    rng.shuffle(base)
                offset = (trial - 1) % 4
                order = base[offset:] + base[:offset]
                timings = {}
                for arm in order:
                    start = time.perf_counter_ns()
                    subprocess.run(invocations[arm], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
                    timings[arm] = time.perf_counter_ns() - start
                if trial:
                    observations.append({"order": order, "ns": timings})
            ratios = [s["ns"]["after"] / s["ns"]["before"] for s in observations]
            row.update(compile_samples=observations,
                       median_ms={arm: statistics.median(s["ns"][arm] for s in observations) / 1e6 for arm in arms},
                       after_over_before={"median": statistics.median(ratios), "interval95": median_interval(ratios)})
    return {"compilers": built["manifest"]["compilers"], "toolchains": built["toolchains"],
            "system": platform.system(), "architecture": platform.machine(), "seed": args.seed,
            "blocks": args.blocks, "kernels": kernels}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, required=True)
    parser.add_argument("--case", action="append", default=[], help="Time compilation for this native workload")
    parser.add_argument("--blocks", type=int, default=8, choices=(4, 8, 16, 32))
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    args.report.write_text(json.dumps(measure(args), indent=2) + "\n")


if __name__ == "__main__":
    main()
