"""Build and exercise the Computer Language Benchmarks Game programs."""
import argparse
from contextlib import nullcontext
from functools import cache
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "examples/benchmarks-game"
DOWNLOAD = "https://benchmarksgame-team.pages.debian.net/benchmarksgame/download/"

# (sample argument, large argument). None means read the FASTA sample from
# stdin. In that case the large argument sets the FASTA generator's size.
SIZES = {
    "binary-trees": (10, 21),
    "fannkuch-redux": (7, 12),
    "fasta": (1000, 25_000_000),
    "k-nucleotide": (None, 25_000_000),
    "mandelbrot": (200, 16_000),
    "n-body": (1000, 50_000_000),
    "pidigits": (30, 10_000),
    "regex-redux": (None, 5_000_000),
    "reverse-complement": (None, 25_000_000),
    "spectral-norm": (100, 5500),
}

# Small, offline examples exercise partial rows, ties, mixed case and a
# pattern spanning two lines. An integer is argv[1]. Bytes go to stdin.
PROBES = {
    "binary-trees": (4, b"stretch tree of depth 7\t check: 255\n"
                        b"64\t trees of depth 4\t check: 1984\n"
                        b"16\t trees of depth 6\t check: 2032\n"
                        b"long lived tree of depth 6\t check: 127\n"),
    "fannkuch-redux": (7, b"228\nPfannkuchen(7) = 16\n"),
    "fasta": (4, b">ONE Homo sapiens alu\nGGCCGGGC\n"
                 b">TWO IUB ambiguity codes\ncttBtatcatat\n"
                 b">THREE Homo sapiens frequency\nccgatcctcagaaatagcta\n"),
    "k-nucleotide": (b">THREEish\nN\n>THREE sample\ngGt\na\n>end\nN\n",
                     b"G 50.000\nA 25.000\nT 25.000\n\nGG 33.333\nGT 33.333\nTA 33.333\n\n"
                     b"1\tGGT\n1\tGGTA\n0\tGGTATT\n0\tGGTATTTTAATT\n0\tGGTATTTTAATTTATAGT\n"),
    "mandelbrot": (9, b"P4\n9 9\n" + bytes.fromhex("0000 0200 0780 0f80 3f80 3f80 0f80 0780 0200")),
    "n-body": (1000, b"-0.169075164\n-0.169087605\n"),
    "pidigits": (38, b"3141592653\t:10\n5897932384\t:20\n6264338327\t:30\n95028841  \t:38\n"),
    "regex-redux": (b">agggtaaa\nagggt\naaattTacccttttacccttHaNaNDWaSaTBYY\n",
                    b"agggtaaa|tttaccct 2\n[cgt]gggtaaa|tttaccc[acg] 0\n"
                    b"a[act]ggtaaa|tttacc[agt]t 0\nag[act]gtaaa|tttac[agt]ct 0\n"
                    b"agg[act]taaa|ttta[agt]cct 0\naggg[acg]aaa|ttt[cgt]ccct 0\n"
                    b"agggt[cgt]aa|tt[acg]accct 0\nagggta[cgt]a|t[acg]taccct 0\n"
                    b"agggtaa[cgt]|[acg]ttaccct 0\n\n51\n39\n11\n"),
    "reverse-complement": (b">a\naCG\nuM\n>b\nR" + b"a" * 60,
                           b">a\nKACGT\n>b\n" + b"T" * 60 + b"\nY\n"),
    "spectral-norm": (100, b"1.274219991\n"),
}


def check(command, arg, expected):
    if isinstance(arg, bytes):
        actual = subprocess.check_output(command, input=arg)
    else:
        actual = subprocess.check_output([*command, str(arg)])
    if actual != expected:
        at = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                  min(len(actual), len(expected)))
        raise SystemExit(f"{command} differs at byte {at}\n"
                         f"expected {expected[at:at+32]!r}\n"
                         f"received {actual[at:at+32]!r}")


@cache
def reference(name, directory):
    slug = "revcomp" if name == "reverse-complement" else name.replace("-", "")
    file = slug + "-output.txt"
    if directory:
        return (directory / file).read_bytes()
    with urlopen(DOWNLOAD + file) as response:
        return response.read()


def full(exe, size, from_stdin, directory):
    if from_stdin:
        dna = directory / f"fasta-{size}"
        if not dna.exists():
            with dna.open("wb") as out:
                subprocess.run([directory / "fasta", str(size)], stdout=out, check=True)
        source = dna.open("rb")
        command = [exe]
    else:
        source = nullcontext()
        command = [exe, str(size)]
    # Retain FASTA for the consumers. All other programs reuse one output file.
    file = directory / (f"fasta-{size}" if exe.name == "fasta" else "output")
    with source as src, file.open("wb") as out:
        start = time.perf_counter()
        subprocess.run(command, stdin=src, stdout=out, check=True)
        elapsed = time.perf_counter() - start
    print(f"{exe.name}\tN={size}\t{elapsed:.3f} s native wall\t{file.stat().st_size} bytes",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", choices=SIZES, help="select one program")
    refs = parser.add_mutually_exclusive_group()
    refs.add_argument("--official", action="store_true", help="also fetch and check the Game's samples")
    refs.add_argument("--reference-dir", type=Path, help="check local copies of the *-output.txt files")
    parser.add_argument("--full", action="store_true", help="also time one run at each large size")
    parser.add_argument("--compare", action="store_true", help="compare native Vive, Clang C++ and Rust")
    parser.add_argument("--previous", type=Path, help="also compare older Vive binaries from DIR")
    parser.add_argument("--repeat", type=int, help="rounds per comparison (default one full rotation)")
    parser.add_argument("--csv", type=Path, help="record each comparison sample")
    args = parser.parse_args()
    if (args.previous or args.csv or args.repeat is not None) and not args.compare:
        parser.error("--previous, --csv and --repeat require --compare")
    if args.repeat is not None and args.repeat < 1:
        parser.error("--repeat must be positive")
    names = [args.bin] if args.bin else list(SIZES)
    with TemporaryDirectory(prefix="vive-game-") as temp:
        directory = Path(temp)
        binaries = list(names)
        if (args.full or args.compare) and args.bin and SIZES[args.bin][0] is None:
            binaries.append("fasta")
        for name in binaries:
            subprocess.run([ROOT / "vive", "build", PACKAGE, "--profile", "release",
                            "--bin", name, "-o", directory / name],
                           stdout=subprocess.DEVNULL, check=True)

        def validate(name, command):
            check(command, *PROBES[name])
            if args.official or args.reference_dir:
                arg = SIZES[name][0]
                if arg is None:
                    arg = reference("fasta", args.reference_dir)
                check(command, arg, reference(name, args.reference_dir))

        if args.compare:
            from compare import compare
            compare(args, names, SIZES, directory, validate)
            return
        for name in names:
            validate(name, [directory / name])
            checks = "probe + official sample" if args.official or args.reference_dir else "probe"
            print(f"{name}\t{checks} OK", flush=True)
            if args.full:
                small, large = SIZES[name]
                full(directory / name, large, small is None, directory)


if __name__ == "__main__":
    main()
