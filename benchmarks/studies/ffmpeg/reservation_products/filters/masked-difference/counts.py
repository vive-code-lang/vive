#!/usr/bin/env python3
"""Compare marked FFmpeg process_frame instructions with the same native pixel oracle."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from frames import CACHE, program, save


def observe(cache, origin, arm, key, work, marked):
    fmt, size, mode, hold = key.split("-")
    width, height = size.split("x")
    absolute = mode == "mode0"
    wire = work/(origin+"-"+arm+"-"+key+".raw")
    args = [program(cache, origin, arm, "cost"), fmt, mode[-1], "17" if absolute else "31",
            "3" if absolute else "0", hold[-1], width, "plain", "0"]
    if marked:
        args = [sys.executable, HERE.parent/"marked.py", "function=process_frame", *args]
    result = subprocess.check_output(args, env=os.environ | {"HEIGHT": height, "WIRE": str(wire)})
    return wire.read_bytes(), json.loads(result)["guest_instructions"] if marked else None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=CACHE)
    p.add_argument("--origin", action="append", choices=("git", "official"))
    p.add_argument("--arm", action="append")
    p.add_argument("--case", action="append")
    p.add_argument("--rounds", type=int, default=1)
    p.add_argument("--full", action="store_true")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    past = json.loads(gzip.decompress((HERE/"history.json.gz").read_bytes()))["origins"]
    keys = args.case or (list(past["official"]["original_marked_counts"]) if args.full else ["gray-31x17-mode1-held0"])
    origins = args.origin or (["official", "git"] if args.full else ["git"])
    arms = args.arm or ["native", "saturated", "before", "after"]
    rows = []
    with tempfile.TemporaryDirectory(prefix="vive-masked-counts-") as directory:
        work = Path(directory)
        for origin in origins:
            for key in keys:
                gold, _ = observe(args.cache, origin, "native", key, work, False)
                for block in range(args.rounds):
                    for arm in (arms if block % 2 == 0 else reversed(arms)):
                        pixels, count = observe(args.cache, origin, arm, key, work, True)
                        if pixels != gold:
                            raise ValueError((origin, arm, key, "full pixel plane differs"))
                        old = past[origin]["original_marked_counts"][key].get("original" if arm == "stock" else arm)
                        rows.append({"origin": origin, "case": key, "arm": arm, "block": block,
                                     "bytes": len(gold), "guest_instructions": count, "original": old})
    save({"region": "process_frame", "rows": rows}, args.out)
    print(f"{len(rows)} marked registered callback observations with complete pixel planes")


if __name__ == "__main__":
    main()
