"""Time the native export stage of the two-stream FFmpeg build."""

import argparse
import csv
from pathlib import Path
import subprocess
from time import perf_counter


def workload(source_root):
    rows = list(csv.reader(Path(__file__).with_name("ffmpeg.tsv").read_text().splitlines(), delimiter="\t"))
    groups = {}
    singles = []
    for module, proc, *grants in rows:
        source = source_root / module
        flags = tuple(arg for grant in grants for arg in ("--trust-foreign-module", source_root / grant))
        pair = [proc, "vive_" + proc]
        groups.setdefault((source, flags), []).extend(pair)
        singles.append((source, *pair, *flags))
    return singles, groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--reference", type=Path, help="independent single-export compiler")
    parser.add_argument("--source-root", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--rounds", type=int, default=8)
    args = parser.parse_args()
    singles, groups = workload(args.source_root)
    out = args.out
    for mode in ("single", "batch"):
        (out / mode).mkdir(parents=True, exist_ok=True)

    def single(compiler, dest):
        for source, proc, symbol, *flags in singles:
            with (dest / (symbol + ".c")).open("wb") as stream:
                subprocess.run([compiler, "export", source, proc, symbol, *flags], stdout=stream, check=True)

    def batch():
        for (source, flags), pairs in groups.items():
            subprocess.run([args.compiler, "export-many", source, out / "batch", *pairs, *flags], check=True)

    def check(dest):
        for _, _, symbol, *_ in singles:
            name = symbol + ".c"
            if (dest / name).read_bytes() != (out / "batch" / name).read_bytes():
                raise ValueError(f"{name} differs between {dest} and batch")

    batch()
    single(args.compiler, out / "single")
    check(out / "single")
    if args.reference:
        (out / "reference").mkdir(exist_ok=True)
        single(args.reference, out / "reference")
        check(out / "reference")
    with (out / "times.tsv").open("w") as stream:
        timings = csv.writer(stream, delimiter="\t", lineterminator="\n")
        timings.writerow(["round", "order", "mode", "elapsed_s"])
        for i in range(args.rounds):
            modes = ("single", "batch") if i % 2 == 0 else ("batch", "single")
            for pos, mode in enumerate(modes):
                start = perf_counter()
                if mode == "batch":
                    batch()
                else:
                    single(args.compiler, out / "single")
                timings.writerow([i + 1, pos + 1, mode, f"{perf_counter() - start:.6f}"])
                stream.flush()
            check(out / "single")
    print(f"{len(singles)} exports matched across {len(groups)} source/grant groups. Timings in {out / 'times.tsv'}")


if __name__ == "__main__":
    main()
