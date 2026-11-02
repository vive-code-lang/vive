#!/usr/bin/env python3
"""Replay the complete return, published pixels and buffer ownership of a real FFmpeg filter call."""
import argparse
import gzip
import json
import os
from pathlib import Path
import resource
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
CACHE = Path(os.environ.get("VIVE_FFMPEG_CACHE", ROOT / ".research-cache/ffmpeg"))
CLAMP_OPTIONS = {
    "default": (0, 0, 0, 0, {}),
    "scalar": (7, 37, 0, 0, {"SCALAR": "1"}),
    "guard": (7, 37, 0, 0, {"GUARD": "1"}),
    "props": (0, 0, 1, 0, {}),
    "clone": (17, 13, 1, 1, {}),
    "runtime": (60000, 4096, 0, 0, {"RUNTIME_OPTIONS": "1"}),
    "planes": (7, 37, 0, 0, {"MASKED_ZERO_PLANES": "1"}),
    "short-other": (7, 37, 0, 0, {"MASKED_SHORT_INPUT": "1"}),
    "short-covered": (7, 37, 0, 0, {"MASKED_SHORT_INPUT": "2", "MASKED_COVERING_REF": "1"}),
    "short-unused": (7, 37, 0, 0, {"MASKED_SHORT_INPUT": "2", "MASKED_ZERO_PLANES": "1"}),
}


def program(cache, origin, arm, client):
    return cache / "historical/reservation-products/masked-difference" / origin / arm / client


def command(kind, key):
    if kind == "threshold":
        return key.split("|"), {}
    fmt, width, negative, held, label = key.split("|")
    under, over, fault, disabled, extra = CLAMP_OPTIONS[label]
    argv = ["maskedclamp", fmt, negative, "0" if label == "guard" else "1", held, str(fault), str(disabled)]
    return argv, extra | {"UNDER": str(under), "OVER": str(over), "CLAMP_WIDTH": width}


def run(cache, origin, arm, kind, keys):
    results = {}
    for key in keys:
        argv, env = command(kind, key)
        proc = subprocess.run([program(cache, origin, arm, "held"), *argv], env=os.environ | env,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=65)
        results[key] = {"status": proc.returncode, "wire": proc.stdout.decode()}
    return results


def save(report, output):
    if output:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(json.dumps(report, indent=2) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("filter", choices=("clamp", "threshold", "clamp-width"))
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--origin", action="append", choices=("git", "official"))
    parser.add_argument("--arm", action="append")
    parser.add_argument("--case", action="append")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--original-products", type=Path, help="raw directory from the original source-host archive")
    parser.add_argument("--first", action="store_true", help="use the first two-input release in --original-products")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    kind = "clamp" if args.filter == "clamp-width" else args.filter
    rows = json.loads(gzip.decompress((HERE/"source/frame-results.json.gz").read_bytes()))[kind]
    origins = args.origin or (["git", "official"] if args.full else ["git"])
    if args.original_products:
        if args.filter == "clamp-width":
            parser.error("use the width-specific positive and inverse FFmpeg registrations")
        sys.path.insert(0, str(HERE))
        from original_products import replay
        report = replay(args.original_products.resolve(), kind, args.first, origins, args.arm, args.case,
                        args.full, command)
        save(report, args.out)
        print(f"{kind}: {report['complete_wires']} original registered callback results")
        return
    all_keys = list(rows["checked"])
    if args.case:
        keys = args.case
    elif args.full:
        keys = all_keys
    elif kind == "clamp":
        keys = ["gray|7|0|0|default", "gray|7|5|1|runtime", "gray16le|17|7|1|short-other"]
    else:
        # Normal output, a checked refusal, a property-allocation failure, and an enabled inverse.
        targets = [all_keys[0], next(k for k in all_keys if rows["native"][k] != rows["saturated"][k]),
                   next(k for k in all_keys if "ret=-12 " in rows["saturated"][k]["wire"]),
                   next(k for k in all_keys if rows["inverse"][k] != rows["saturated"][k])]
        keys = list(dict.fromkeys(targets))
    reports = {}
    for origin in origins:
        if args.filter == "clamp-width":
            positive = run(args.cache, origin, "clamp-positive", "clamp", keys)
            inverse = run(args.cache, origin, "clamp-inverse", "clamp", keys)
            expected = json.loads(gzip.decompress((HERE/"history.json.gz").read_bytes()))["clamp_width"]["changed_registered"]
            changed = sorted(k for k in keys if positive[k] != inverse[k])
            if changed != sorted(set(expected) & set(keys)):
                raise ValueError((origin, "source-width intervention", changed, expected))
            for key in keys:
                if positive[key] != rows["checked"][key]:
                    raise ValueError((origin, "positive", key, positive[key], rows["checked"][key]))
            reports[origin] = {"calls": 2 * len(keys), "changed": changed}
            continue
        expected = ({"clamp-stock": "stock", "clamp-native": "native", "clamp-checked": "checked", "clamp-before": "checked", "clamp-after": "checked"}
                    if kind == "clamp" else {"stock": "stock", "native": "native", "checked": "checked",
                    "counted": "saturated", "guarded": "saturated", "saturated": "saturated", "inverse": "inverse",
                    "before": "saturated", "after": "saturated"})
        arms = args.arm or (list(expected)[:3] if kind == "clamp" else ["native", "saturated", "inverse"])
        for arm in arms:
            measured = run(args.cache, origin, arm, kind, keys)
            for key, observed in measured.items():
                gold = rows[expected[arm]][key]
                if observed != gold:
                    raise ValueError((origin, arm, key, observed, gold))
            reports[origin + "/" + arm] = {"calls": len(keys), "statuses": {str(s): sum(v["status"] == s for v in measured.values())
                                              for s in sorted({v["status"] for v in measured.values()})}}
    save({"filter": args.filter, "complete_wires": sum(v["calls"] for v in reports.values()), "profiles": reports}, args.out)
    print(f"{args.filter}: {sum(v['calls'] for v in reports.values())} complete registered callback results")


if __name__ == "__main__":
    main()
