"""Compare masked and contiguous transfer loops with the same stock Rust program."""
import argparse
from pathlib import Path

from measure import model
from paired_lifecycle import compare_products


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("masked", "chunks", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--target-ms", type=int, default=175)
    args = parser.parse_args()
    compare_products(args.out.resolve(), ("masked", args.masked), ("chunks", args.chunks),
                     ("ring_word", "ring_owner"), range(10), model, args.cpu, args.target_ms, 614883)
