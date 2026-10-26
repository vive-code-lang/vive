"""Run the acquired-input release's file-alias suite on all eight matched clients."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


ARMS = ("public", "diagnostic", "public-sanitized", "diagnostic-sanitized")


def run(source, stock, pairs, out):
    out.mkdir(parents=True, exist_ok=False)
    baseline = None
    reports = {}
    for arm in ARMS:
        reports[arm] = {}
        for language in ("vive", "c"):
            case = out / arm / language
            case.mkdir(parents=True)
            report = case / "report.json"
            env = dict(os.environ)
            if "sanitized" in arm:
                env["ASAN_OPTIONS"] = f"halt_on_error=1:log_path={case}/asan"
                env["UBSAN_OPTIONS"] = f"halt_on_error=1:print_stacktrace=1:log_path={case}/ubsan"
            command = [sys.executable, source / "ports/ffmpeg/io_alias_check.py", "--stock-build", stock,
                       "--app", pairs / arm / language / "vive-ffmpeg", "--report", report]
            with (case / "checker.log").open("wb") as log:
                result = subprocess.run(command, env=env, stdout=log, stderr=subprocess.STDOUT)
            findings = [p.name for pattern in ("asan.*", "ubsan.*") for p in case.glob(pattern)]
            data = report.read_bytes() if report.exists() else None
            if baseline is None and data is not None:
                baseline = data
            reports[arm][language] = {"exit": result.returncode, "cases": len(json.loads(data)) if data else 0,
                                      "equal_to_reference": data is not None and data == baseline,
                                      "sanitizer_reports": sorted(findings)}
            print(arm, language, reports[arm][language], flush=True)
    (out / "status.json").write_text(json.dumps(reports, indent=2) + "\n")
    return all(r["exit"] == 0 and r["cases"] == 150 and r["equal_to_reference"] and not r["sanitizer_reports"]
               for arm in reports.values() for r in arm.values())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("source-root", "stock-build", "pairs", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    raise SystemExit(not run(args.source_root.resolve(), args.stock_build.resolve(),
                             args.pairs.resolve(), args.out.resolve()))
