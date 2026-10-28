"""Compare Vive, stock Rust boxed slices and the original fixed-array Rust control."""
import argparse
from itertools import product
from pathlib import Path
import shutil

from measure import model
from paired_lifecycle import LAYOUTS, SIZES, measure, strategy_ratios


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixed", type=Path, required=True, help="products from the fixed-array Rust workload")
    parser.add_argument("--current", type=Path, required=True, help="products from the published boxed-slice workload")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--target-ms", type=int, default=175)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    kinds = ("suffix_word", "suffix_owner")
    sources = {"fixed": (args.fixed, "rust"), "vive": (args.current, "vive"), "rust": (args.current, "rust")}
    for kind, layout, arm in product(kinds, LAYOUTS, sources):
        directory, lang = sources[arm]
        shutil.copy2(directory / f"{kind}-{lang}-{layout}", out / f"{kind}-{arm}-{layout}")
    measure(out, args.cpu, list(product(kinds, SIZES, range(8), LAYOUTS)),
            lambda kind, n, mode: model(n, mode)[0], args.target_ms,
            modes=dict.fromkeys(sources, 0), seed=807383, name="strategies")
    strategy_ratios(out, "fixed", "vive")
