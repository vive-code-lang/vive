"""Measure the four owner447-selected first-plan cells in 31 paired rounds."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binaries", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--repeats", type=int, default=31,
                        help="paired rounds across all three variants (default: 31)")
    parser.add_argument("--cpu", type=int, default=95)
    parser.add_argument("--logs", type=Path)
    args = parser.parse_args()
    binaries = args.binaries.resolve()
    output = args.output.resolve()
    logs = args.logs.resolve() if args.logs else output.parent / (output.stem + "-logs")
    output.parent.mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)
    os.sched_setaffinity(0, {args.cpu})
    variants = ["rust-original", "rust-shortcircuit", "vive-host"]
    # Owner447 requested only the two 16-field forward workloads in both modes.
    cases = [
        dict(workload=f"{site}-16-forward", site=site, order_fields=16,
             case="forward", mode=mode)
        for site in ("root", "child")
        for mode in ("retained-planner", "fresh-planner")
    ]
    build_metadata = binaries / "builds.json"
    report = {
        "scope": (
            "Shared-host process-first-plan samples for root-16-forward and child-16-forward "
            "in retained/fresh modes, after input/schema fixture construction. "
            "Each process plans exactly one selected workload/mode before verification or warmup. "
            "Retained mode excludes Planner construction; fresh mode includes schema clone and "
            "Planner construction/drop. Both exclude plan-result drop, verification, execution, "
            "and process startup. No database/storage timing claim."
        ),
        "rust_revision": "76e33a06a85d4e5108a59f2aac92070df70e51de",
        "profile": "release: opt-level=3, lto=true, codegen-units=1, overflow-checks=true",
        "host": platform.platform(),
        "machine": platform.machine(),
        "cpu_model": next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")),
        "affinity": sorted(os.sched_getaffinity(0)),
        "rustc": subprocess.check_output([
            "/root/.rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc", "--version"
        ], text=True).strip(),
        "build_metadata_path": str(build_metadata),
        "builds": json.loads(build_metadata.read_text()),
        "runner_command": [sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]],
        "started_at": datetime.now(timezone.utc).isoformat(),
        "repeats": args.repeats,
        "workloads": 2,
        "selected_cells": [{"workload": case["workload"], "mode": case["mode"]} for case in cases],
        "selection": "Owner447 requested exactly root-16-forward and child-16-forward, each retained-planner and fresh-planner.",
        "cell_count": len(cases),
        "modes": 2,
        "variants": variants,
        "fresh_process_per_sample": True,
        "expected_processes": args.repeats * len(cases) * len(variants),
        "default_expected_processes": 372,
        "logs": str(logs),
        "complete": False,
        "invocations": [],
        "timings": [],
    }

    def checkpoint():
        output.write_text(json.dumps(report, indent=2) + "\n")

    checkpoint()
    for repeat in range(args.repeats):
        for case_order in range(len(cases)):
            case = cases[(case_order + repeat) % len(cases)]
            for variant_order in range(len(variants)):
                variant = variants[(variant_order + repeat + case_order) % len(variants)]
                command = [str(binaries / variant), "--implementation", variant,
                           "--first-call", "--workload", case["workload"],
                           "--mode", case["mode"], "--repeat-start", str(repeat)]
                sequence = len(report["invocations"])
                stem = f"{sequence:04}-r{repeat}-{case['workload']}-{case['mode']}-{variant}"
                stdout_log = logs / (stem + ".jsonl")
                stderr_log = logs / (stem + ".stderr")
                run = subprocess.run(command, text=True, capture_output=True)
                stdout_log.write_text(run.stdout)
                stderr_log.write_text(run.stderr)
                invocation = {
                    "sequence": sequence, "repeat": repeat, "case_order": case_order,
                    "variant_order": variant_order, "implementation": variant,
                    "workload": case["workload"], "mode": case["mode"],
                    "command": command, "exit_code": run.returncode,
                    "stdout": str(stdout_log), "stderr": str(stderr_log),
                }
                report["invocations"].append(invocation)
                try:
                    run.check_returncode()
                    lines = run.stdout.splitlines()
                    assert len(lines) == 1, (command, len(lines))
                    row = json.loads(lines[0])
                    for field, expected in case.items():
                        assert row[field] == expected, (command, field, row[field], expected)
                    assert row["implementation"] == variant
                    assert row["repeat"] == repeat
                    assert row["iterations"] == 1
                    assert row["sample_kind"] == "process-first-plan"
                    assert row["plan_drop_included"] is False
                    assert row["planner_construction_and_drop_included"] is (case["mode"] == "fresh-planner")
                    assert isinstance(row["elapsed_ns"], int) and row["elapsed_ns"] > 0
                    assert "verified process-first plan after timing" in run.stderr
                except Exception as error:
                    invocation["validation_error"] = str(error)
                    checkpoint()
                    raise
                report["timings"].append(row)
                checkpoint()
        print(f"round {repeat + 1}/{args.repeats}: {len(report['timings'])} validated first-plan samples", flush=True)
    report["complete"] = True
    report["finished_at"] = datetime.now(timezone.utc).isoformat()
    checkpoint()
    print(f"completed {len(report['timings'])} paired fresh-process planner samples", flush=True)


if __name__ == "__main__":
    main()
