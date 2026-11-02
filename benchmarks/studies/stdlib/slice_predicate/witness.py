"""Check the original predicate call order, source addresses, chunks and owner cleanup against Rust."""
import argparse
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import HISTORICAL, call, issuer, options, stage
from run import source_module


def bounded_corpus():
    cases = set()
    for n in (0, 1, 4, 17):
        for kind in range(4):
            for pred in range(4):
                for walk in ((0, 2, 3) if kind < 2 else (0,)):
                    for limit in ((2**64 - 1,) if kind < 2 else (0, 1, 4)):
                        cases.add((n, 0, n, kind, limit, walk, pred, n + 2))
        cases.add((n, n + 1, 0, 0, 2**64 - 1, 0, 0, 3))
    cases = sorted(cases)
    trials = [(c, -1) for c in cases]
    for n in (0, 1, 4, 17):
        case = (n, 0, n, 0, 2**64 - 1, 0, 3, n + 2)
        trials.extend((case, denial) for denial in range(n + 2))
    return cases, trials


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--all", action="store_true", help="run the full original behavioral corpus")
    args = parser.parse_args()
    if args.edition != "historical":
        parser.error("this behavioral witness uses the original predicate observer and its Rust 1.88 control")
    source = stage(args)
    core = args.core or issuer(args, HISTORICAL)
    if not (core / ".lake/build/bin/vive").exists():
        call(args.lake, "build", "vive", cwd=core)
    lean = Path(shutil.which(args.lake) or args.lake).resolve().parent
    os.environ["PATH"] = str(lean) + os.pathsep + os.environ["PATH"]
    lean_path = call(args.lake, "env", "printenv", "LEAN_PATH", cwd=core).strip().split(os.pathsep)
    os.environ["LEAN_PATH"] = os.pathsep.join(str((core / p).resolve()) for p in lean_path)
    os.environ["CC"], os.environ["RUSTC"] = args.cc, args.rustc
    if not call(args.rustc, "--version").startswith("rustc 1.88.0 "):
        parser.error("the stock predicate witness uses Rust 1.88.0")
    check = source_module("original_split_trace", source / "bench/slice-split/check.py")
    check.BIN = core / ".lake/build/bin"
    with tempfile.TemporaryDirectory() as tmp:
        check.check(Path(tmp), False, corpus=check.cases_and_denials if args.all else bounded_corpus)


if __name__ == "__main__":
    main()
