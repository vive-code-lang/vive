"""Compare both push implementations with the original Rust transfer executable."""
import argparse
from pathlib import Path

from measure import model
from paired_lifecycle import compare_products


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("direct", "hot", "out"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--target-ms", type=int, default=175)
    args = parser.parse_args()
    compare_products(args.out.resolve(), ("direct", args.direct), ("hot", args.hot),
                     ("transfer_word", "transfer_owner"), range(9), model, args.cpu,
                     args.target_ms, 2031769)


if __name__ == "__main__":
    main()
