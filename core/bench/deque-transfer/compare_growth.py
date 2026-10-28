"""Compare three growth implementations and Rust in two native link layouts."""
import argparse
from importlib import import_module
from itertools import product
from pathlib import Path
import shutil

from measure import model
from paired_lifecycle import LAYOUTS, SIZES, measure, strategy_ratios


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("preserve", "full", "spare", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--legacy", action="store_true")
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--target-ms", type=int, default=175)
    args = parser.parse_args()
    if args.legacy:
        kinds, modes = ("wrap_words", "wrap_owners"), range(4)
        digest = import_module("bench.deque-gap.measure").digest
    else:
        kinds, modes = ("ring_word", "ring_owner"), range(10)
        def digest(kind, n, mode):
            return model(n, mode)[0]

    out = args.out.resolve()
    out.mkdir(parents=True)
    sources = {"preserve": (args.preserve, "vive"), "full": (args.full, "vive"),
               "spare": (args.spare, "vive"), "rust": (args.preserve, "rust")}
    for kind, layout, arm in product(kinds, LAYOUTS, sources):
        folder, lang = sources[arm]
        shutil.copy2(folder / f"{kind}-{lang}-{layout}", out / f"{kind}-{arm}-{layout}")
    measure(out, args.cpu, list(product(kinds, SIZES, modes, LAYOUTS)), digest, args.target_ms,
            modes=dict.fromkeys(sources, 0), seed=614957 if args.legacy else 614951, name="strategies")
    for arm in ("full", "spare"):
        strategy_ratios(out, "preserve", arm)
        (out / "strategies-ratios.tsv").rename(out / f"{arm}-ratios.tsv")
