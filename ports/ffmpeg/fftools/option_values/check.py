"""Compare actual option registries, time parsing, ownership and refusal paths."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from native_fixture import compare_fixture


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    trace = compare_fixture(args.stock, args.candidate, "ffmpeg_opt", Path(__file__).with_name("probe.c"))
    print(trace.decode(), end="")
