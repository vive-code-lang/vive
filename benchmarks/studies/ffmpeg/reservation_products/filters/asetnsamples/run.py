#!/usr/bin/env python3
"""Dispatch the R37 instruction counter, historical records or complete conformance replay."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2])]

if __name__ == "__main__":
    if "--conformance" in sys.argv:
        import conformance
        sys.argv.remove("--conformance")
        conformance.main()
    elif "--history" in sys.argv:
        p = argparse.ArgumentParser()
        p.add_argument("--history", action="store_true")
        p.add_argument("--output", type=Path)
        a = p.parse_args()
        data = (HERE / "history.json").read_text()
        if a.output:
            a.output.write_text(data)
        else:
            print(data, end="")
    else:
        from reservation_products import guest
        sys.argv.insert(1, "asetnsamples")
        guest.main()
