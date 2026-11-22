"""Compare complete, single-threaded processes. Run all checks outside the clock."""
from contextlib import nullcontext
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import time

from benchmarks.process_memory import RssLauncher

HERE = Path(__file__).resolve().parent
ITERATION = {
    "binary-trees": 18, "fannkuch-redux": 11, "fasta": 2_500_000,
    "k-nucleotide": 2_500_000, "mandelbrot": 4000, "n-body": 5_000_000,
    "pidigits": 3000, "regex-redux": 500_000, "reverse-complement": 2_500_000,
    "spectral-norm": 3000,
}


def controls(directory):
    cxx, rust = os.environ.get("CXX", "clang++"), os.environ.get("RUSTC", "rustc")
    for cc in [os.environ.get("CC", "clang"), cxx, rust]:
        print(subprocess.check_output([cc, "--version"], text=True).splitlines()[0], flush=True)
    subprocess.run([cxx, "-O3", "-ffp-contract=off", "-std=c++20", HERE / "control.cpp",
                    HERE / "dna.cpp", "-o", directory / "cpp"], check=True)
    subprocess.run([rust, "--edition=2021", "-Copt-level=3", HERE / "control.rs",
                    "-o", directory / "rust"], check=True)


def compare(args, names, sizes, directory, validate):
    controls(directory)
    launcher = RssLauncher(directory, os.environ.get("CC", "clang"))
    with (args.csv or directory / "samples.csv").open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(["workload", "n", "round", "language", "wall_s", "rss_bytes", "output_bytes"])
        for name in names:
            runs = {"vive": [directory / name], "cpp": [directory / "cpp", name],
                    "rust": [directory / "rust", name]}
            if args.previous:
                runs["previous"] = [args.previous.resolve() / name]
            for command in runs.values():
                validate(name, launcher.command(command))

            small, full = sizes[name]
            n = full if args.full else ITERATION[name]
            source = directory / f"dna-{n}"
            if small is None and not source.exists():
                with source.open("wb") as stream:
                    subprocess.run([directory / "fasta", str(n)], stdout=stream, check=True)

            order = list(runs)
            samples = {lang: [] for lang in runs}
            expected = directory / "expected"
            actual = directory / "observed"
            for r in range(args.repeat or len(order)):
                shift = r % len(order)
                for lang in order[shift:] + order[:shift]:
                    cmd = runs[lang] + ([] if small is None else [str(n)])
                    stdin = source.open("rb") if small is None else nullcontext()
                    with stdin as src, actual.open("wb") as dst:
                        start = time.perf_counter()
                        subprocess.run(launcher.command(cmd), stdin=src, stdout=dst, check=True)
                        wall = time.perf_counter() - start
                    rss = launcher.peak_bytes()
                    if r == 0 and lang == order[0]:
                        actual.replace(expected)
                    else:
                        subprocess.run(["cmp", expected, actual], check=True)
                    writer.writerow([name, n, r+1, lang, wall, rss, expected.stat().st_size])
                    file.flush()
                    samples[lang].append((wall, rss))
            for lang, trials in samples.items():
                wall, rss = zip(*trials)
                print(f"{name}\tN={n}\t{lang}\t{median(wall):.3f} s wall\t"
                      f"{median(rss)/2**20:.2f} MiB peak\t{len(trials)} matches", flush=True)
            if name == "fasta":
                expected.replace(source)
