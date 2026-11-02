#!/usr/bin/env python3
"""Measure two public declaration clients and Surface's snapshot and source adapters."""
import argparse
import json
import os
from pathlib import Path
import platform
import runpy
import statistics
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from benchmarks.measure import host
from benchmarks.studies.surface.artifacts.stage import (
    DECLARATION_CANDIDATE, DECLARATION_PARENT, ROOT, ensure_binaries, stage,
)

STUDY = "declaration-snapshot"


def commands(candidate, parent_cli, lean, fixture):
    cli = candidate / "core/.lake/build/bin/declarations"
    tools = candidate / "surface/tools"
    return [
        ("parent-public", [parent_cli, fixture]),
        ("candidate-public", [cli, fixture]),
        ("adapter-snapshot", [lean, "--run", tools / "provider_snapshot.lean", "--", fixture]),
        ("compiled-snapshot", [cli, "--snapshot", fixture]),
        ("adapter-sources", [lean, "--run", tools / "provider_sources.lean", "--", fixture]),
        ("compiled-sources", [cli, "--sources", fixture]),
    ]


def observe(sources, lake, blocks, rss_control=False, cc="cc"):
    parent_cli = sources / DECLARATION_PARENT[:9] / "core/.lake/build/bin/declarations"
    candidate = sources / DECLARATION_CANDIDATE[:9]
    core = candidate / "core"
    prefix = Path(subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=core, text=True).strip())
    lean = prefix / "bin/lean"
    os.environ.update(LEAN_SYSROOT=str(prefix), LEAN_PATH=str(core / ".lake/build/lib/lean"),
                      VIVE_STDLIB=str(core / "std"))
    os.chdir(core)
    measure = runpy.run_path(str(candidate / "surface/bench/provider_queries.py"))["measured_process"]
    fixtures = {"cursor": core / "examples/resource/cursor.vive",
                "file-policy": candidate / "surface/tests/resources/cleanup-policy.vive"}
    all_commands = {}
    rows = []
    summary = {}
    qualified = {}
    rss_unit_bytes = 1 if platform.system() == "Darwin" else 1024
    for name, fixture in fixtures.items():
        arms = commands(candidate, parent_cli, lean, fixture)
        all_commands[name] = dict(arms)
        expected = {}
        for block in range(blocks):
            order = arms if block % 12 < 6 else list(reversed(arms))
            offset = block % len(arms)
            for position, (arm, command) in enumerate(order[offset:] + order[:offset]):
                start = time.monotonic_ns()
                status, stdout, stderr, usage = measure(command)
                elapsed = time.monotonic_ns() - start
                if status or stderr:
                    raise RuntimeError(f"{name} {arm} exited {status}: {stderr}")
                kind = arm.rsplit("-", 1)[1]
                if stdout != expected.setdefault(kind, stdout):
                    raise ValueError(f"{name}: {arm} returned different {kind} bytes")
                rows.append({"fixture": name, "arm": arm, "block": block, "position": position,
                             "elapsed_ns": elapsed, "peak_rss_bytes": usage.ru_maxrss * rss_unit_bytes,
                             "stdout_bytes": len(stdout.encode())})
        snapshot = json.loads(expected["snapshot"])
        source_envelope = json.loads(expected["sources"])
        if snapshot.pop("interface") != json.loads(expected["public"]) or snapshot != source_envelope:
            raise ValueError(f"{name}: the snapshot disagrees with the ordinary interface or source query")
        if Path(source_envelope["entry"]) != fixture.resolve() or any(
                Path(filename).read_bytes() != text.encode() for filename, text in source_envelope["sources"]):
            raise ValueError(f"{name}: the query disagrees with the original source bytes")
        qualified[name] = expected
        summary[name] = {}
        for arm, _ in arms:
            selected = [row for row in rows if row["fixture"] == name and row["arm"] == arm]
            summary[name][arm] = {"median_ms": statistics.median(r["elapsed_ns"] for r in selected) / 1e6,
                                  "median_peak_rss_bytes": statistics.median(r["peak_rss_bytes"] for r in selected),
                                  "stdout_bytes": selected[0]["stdout_bytes"]}
    report = {"study": STUDY, "source_revisions": {"parent": DECLARATION_PARENT, "candidate": DECLARATION_CANDIDATE},
            "lean": subprocess.check_output([lean, "--version"], text=True).strip(), "platform": platform.platform(),
            "blocks": blocks, "rows": rows, "per_fixture": summary, "exact_outputs_equal": True,
            "qualified_stdout": qualified,
            "executable_bytes": {"parent": parent_cli.stat().st_size,
                                 "candidate": (core / ".lake/build/bin/declarations").stat().st_size}}
    if rss_control:
        from benchmarks.studies.surface.declarations.rss_control import measure_footprints
        report["rss_control"] = measure_footprints(measure, all_commands, qualified, cc)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_BENCH_CACHE", ROOT / ".research-cache/benchmarks")))
    p.add_argument("--lake", default="lake", help="Lean 4.19.0 lake executable")
    p.add_argument("--blocks", type=int, default=1, help="six fresh children per fixture per block; use 12 for the original schedule")
    p.add_argument("--cpu", type=int, help="pin the measured children to one Linux CPU")
    p.add_argument("--stage-only", action="store_true")
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--rss-control", action="store_true", help="compare the historical RSS observation with a small native launcher")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"), help="C compiler for the optional RSS control")
    p.add_argument("--output", type=Path, help="save all individual observations")
    args = p.parse_args()
    if args.blocks < 1:
        p.error("--blocks must be positive")
    destination = args.output.resolve() if args.output else None
    sources = args.cache.resolve() / "historical/surface-declarations"
    stage(args.repo.resolve(), sources, [STUDY])
    if args.stage_only:
        print(sources)
        return
    ensure_binaries(sources, STUDY, args.lake)
    if args.prepare_only:
        print(sources)
        return
    machine = host(args.cpu)
    report = observe(sources, args.lake, args.blocks, args.rss_control, args.cc)
    report["host"] = machine
    if destination:
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key not in ("rows", "qualified_stdout")} | {"processes": len(report["rows"])}, indent=2))


if __name__ == "__main__":
    main()
