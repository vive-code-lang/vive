"""Run separately compiled real-planner variants in paired, rotating rounds."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binaries", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--iterations", type=int, default=5000)
    parser.add_argument("--repeats", type=int, default=7)
    parser.add_argument("--cpu", type=int, default=95)
    args = parser.parse_args()
    os.sched_setaffinity(0, {args.cpu})
    variants = ["rust-original", "rust-shortcircuit", "vive-host"]
    report = {
        "scope": "Actual root/child plan construction and drop; fresh mode also clones schemas and constructs/drops Planner. Input Select construction, verification, document fetch and execution excluded from timing.",
        "rust_revision": "76e33a06a85d4e5108a59f2aac92070df70e51de",
        "profile": "release: opt-level=3, lto=true, codegen-units=1, overflow-checks=true",
        "host": platform.platform(),
        "affinity": sorted(os.sched_getaffinity(0)),
        "rustc": subprocess.check_output(["/root/.rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc", "--version"], text=True).strip(),
        "iterations": args.iterations,
        "repeats": args.repeats,
        "complete": False,
        "invocations": [],
        "timings": [],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    logs = args.output.parent / "planner-run-logs"
    logs.mkdir(exist_ok=True)
    for repeat in range(args.repeats):
        for offset in range(len(variants)):
            variant = variants[(offset + repeat) % len(variants)]
            command = [str(args.binaries / variant), "--implementation", variant,
                       "--iterations", str(args.iterations), "--repeats", "1",
                       "--repeat-start", str(repeat)]
            run = subprocess.run(command, text=True, capture_output=True)
            (logs / f"{repeat}-{variant}.stderr").write_text(run.stderr)
            (logs / f"{repeat}-{variant}.jsonl").write_text(run.stdout)
            run.check_returncode()
            rows = [json.loads(line) for line in run.stdout.splitlines()]
            assert len(rows) == 40, (variant, repeat, len(rows))
            assert len({(r["workload"], r["mode"]) for r in rows}) == 40
            for row in rows:
                assert row["implementation"] == variant and row["repeat"] == repeat
                assert row["iterations"] == args.iterations and row["elapsed_ns"] > 0
                report["timings"].append(row)
            report["invocations"].append({"repeat": repeat, "order": offset,
                                           "implementation": variant, "command": command})
            args.output.write_text(json.dumps(report, indent=2) + "\n")
            print(f"round {repeat + 1}/{args.repeats}: {variant}, {len(rows)} rows", flush=True)
    report["complete"] = True
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"completed {len(report['timings'])} paired planner rows", flush=True)


if __name__ == "__main__":
    main()
