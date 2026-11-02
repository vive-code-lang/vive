#!/usr/bin/env python3
"""Time FFmpeg's registered FLAC encoder or recompute the original paired report."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from products import ROLES, ROOT, directory, sources


import sibling_ticks


def check_observations(rows, original, host):
    recorded = {(row["ch"], row["block"], role): (out["size"], out["digest"])
                for row in original["observations"] for role, out in row["outputs"].items()}
    matched = {role: 0 for role in ROLES}
    for row in rows:
        for role, out in row["outputs"].items():
            if out["ns"] <= 0 or (out["ticks"] > 0) != (host == "Darwin"):
                raise ValueError(f"Unexpected registered clock for {role}: {out}")
            wire = out["size"], out["digest"]
            if wire == recorded[row["ch"], row["block"], role]:
                matched[role] += 1
            elif role != "stock" or host == "Darwin":
                raise ValueError(f"Encoded packet bytes/CRC totals changed for {role} in {row['ch']}x{row['block']}")
    return matched


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_FFMPEG_CACHE", tempfile.gettempdir())))
    parser.add_argument("--scope", choices=("quick", "original"), default="quick")
    parser.add_argument("--recorded", action="store_true", help="recompute the 256 saved intervals and paired statistics")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--seed", type=int, default=20261026)
    parser.add_argument("--cpu", type=int, help="pin Linux processes to this physical CPU")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--oracle-python", default=sys.executable, help="Python with the SoundFile/libsndfile binding")
    parser.add_argument("--artifacts", type=Path)
    args = parser.parse_args()
    root = directory(args.cache)
    root.mkdir(parents=True, exist_ok=True)
    selected = sources(args.repo.resolve(), root)["stereo_intervals"]
    sys.path.insert(0, str(selected / "ports/ffmpeg/upstream"))
    import flac_encode_compare as operator

    original = json.loads((selected / "ports/ffmpeg/results/flac-encode/planner.json").read_text())
    folder = (args.artifacts or root / "observations").resolve()
    folder.mkdir(parents=True, exist_ok=True)
    if args.recorded:
        rows = original["observations"]
        rebuilt = operator.report(rows, original["pairs"], original["target"], args.cc)["summaries"]
        if rebuilt != original["summaries"] or len(rows) != 64:
            raise ValueError("Original FLAC paired statistics changed")
        result = {"source": "original recorded M5 intervals", "roles": list(ROLES), "groups": len(rows),
                  "intervals": sum(len(r["outputs"]) for r in rows), "original": original}
    else:
        actors = root / "actors"
        products = json.loads((actors / "products.json").read_text())
        programs = {role: actors / ("api-" + role) for role in ROLES}
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        other = sibling_ticks.sibling_of(args.cpu)
        checks = folder / "qualification"
        helper = Path(__file__).with_name("qualify.py")
        qualification = json.loads(subprocess.check_output([args.oracle_python, helper,
                                      selected / "ports/ffmpeg/upstream", actors, checks, args.cc]))
        inputs = {(ch, block): checks / f"input-{ch}-{block}.raw" for ch, block in operator.CASES}
        if qualification["capacity_checks"] != original["capacity_checks"]:
            raise ValueError("Capacity or untouched-refusal counts differ from the original")
        result = {"source": products["provider"], "products": products, "qualification": qualification,
                  "scope": args.scope, "cpu": args.cpu, "sibling_cpu": other,
                  "affinity": sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None}
        if not args.check_only:
            pairs = original["pairs"] if args.scope == "original" else 2
            operator.SEED = args.seed
            before = sibling_ticks.sample(other)
            rows = operator.measure(programs, inputs, pairs, original["target"])
            after = sibling_ticks.sample(other)
            result["sibling_jiffies"] = sibling_ticks.delta(other, before, after)
            result["matched_original_payload_totals"] = check_observations(rows, original, platform.system())
            result["measured"] = operator.report(rows, pairs, original["target"], args.cc)
            result["qualification_compiler"] = result["measured"]["compiler"]
            result["measured"]["compiler"] = products["compiler"]
            result["intervals"] = sum(len(r["outputs"]) for r in rows)
    output = folder / "report.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['source']}, {result.get('intervals', 0)} warmed intervals, {output}")


if __name__ == "__main__":
    main()
