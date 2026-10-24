"""Run from the Lean project with lake, clang, clang++, rustc and GNU binutils on PATH."""

import argparse
import csv
import itertools
import os
from pathlib import Path
import random
import re
from statistics import median
import subprocess


BENCH = Path(__file__).resolve().parent
LANGS = ("colang", "cpp", "rust")
OPT = ["-O3", "-march=x86-64-v3", "-fno-pic", "-fno-pie"]


def output(*args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()


def build(out, epilogue):
    subprocess.run(["lake", "build", "kernelC"], cwd=BENCH.parent, check=True)
    with (out / "kernel.c").open("w") as source:
        subprocess.run([BENCH.parent / ".lake/build/bin/kernelC"], stdout=source, check=True)

    rust_version = output("rustc", "-vV")
    host = re.search(r"^host: (.+)$", rust_version, re.M)[1]
    lld = Path(output("rustc", "--print", "sysroot")) / "lib/rustlib" / host / "bin/rust-lld"
    print(output("clang", "--version").splitlines()[0], rust_version,
          output(lld, "-flavor", "gnu", "--version"), sep="\n")
    frontends = {
        "colang": ["clang", "-std=c11", *OPT, "-c", "kernel.c"],
        "cpp": ["clang++", "-std=c++20", *OPT, "-fno-exceptions", "-fno-rtti",
                "-c", BENCH / "kernels.cpp"],
        "rust": ["rustc", BENCH / "kernels.rs", "--crate-type=lib", "--edition=2021",
                 "-Copt-level=3", "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3",
                 "-Crelocation-model=static", "-Ccodegen-units=1"],
    }

    def run(*args):
        subprocess.run(args, cwd=out, check=True)

    run("clang", "-std=c11", *OPT, "-c", BENCH / "driver.c", "-o", "driver.o")
    sizes = []
    for lang, command in frontends.items():
        bc = lang + ".bc"
        if lang == "rust":
            run(*command, "--emit=llvm-bc", "-Cno-prepopulate-passes", "-o", bc)
            run(*command, "--emit=obj", "-o", lang + "-stock.o")
        else:
            run(*command, "-emit-llvm", "-Xclang", "-disable-llvm-passes", "-o", bc)
            run(*command, "-o", lang + "-stock.o")
        run(lld, "-flavor", "gnu", "-r", "--lto-O3", "--lto-CGO3",
            "--plugin-opt=mcpu=x86-64-v3", bc, "-o", lang + "-shared.o")
        pipelines = ["stock", "shared"]
        if epilogue and lang == "colang":
            run(*command, "-mllvm", "-epilogue-vectorization-minimum-VF=4", "-o", "colang-tail.o")
            pipelines.append("tail")
        for pipeline in pipelines:
            exe = lang + "-" + pipeline
            run("clang", "-no-pie", "-Wl,--gc-sections,--build-id=none", "driver.o",
                exe + ".o", "-o", exe)
            syms = output("nm", "-S", out / exe)
            code = [int(re.search(r" (\w+) T colang_" + k + "$", syms, re.M)[1], 16)
                    for k in ("affine", "axpy")]
            sections = output("size", "-A", out / exe)
            linked_text = int(re.search(r"^\.text\s+(\d+)", sections, re.M)[1])
            run("strip", "--strip-all", exe)
            sizes.append([pipeline, lang, *code, linked_text, (out / exe).stat().st_size])
    with (out / "sizes.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["pipeline", "lang", "affine_bytes", "axpy_bytes", "linked_text", "stripped_elf"])
        writer.writerows(sizes)


def measure(out, cpu, cases, images, blocks):
    os.sched_setaffinity(0, {cpu})
    langs = tuple(next(iter(images.values())))
    for binaries in images.values():
        for exe, kernel, n in itertools.product(
            binaries.values(), ("affine", "axpy"), (0, 1, 3, 7, 8, 31, 32, 33, 127)
        ):
            output(out / exe, kernel, str(n), "5")

    rng = random.Random(57017)
    groups = list(itertools.product(images, cases))
    orders = {group: list(itertools.permutations(langs)) for group in groups}
    with (out / "timings.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["block", "pipeline", "kernel", "words", "passes", "order",
                         *[lang + "_ns" for lang in langs]])
        for block in range(blocks):
            rng.shuffle(groups)
            for group in groups:
                pipeline, (kernel, n) = group
                cycle = len(orders[group])
                if block % cycle == 0:
                    rng.shuffle(orders[group])
                order = orders[group][block % cycle]
                passes = min(8_000_000, (1 << 27) // n)
                times = {lang: int(output(out / images[pipeline][lang], kernel, str(n), str(passes)))
                         for lang in order}
                writer.writerow([block, pipeline, kernel, n, passes, ",".join(order),
                                 *[times[lang] for lang in langs]])


def summarize(path, cases, images):
    with path.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    langs = tuple(next(iter(images.values())))
    print("pipeline kernel words | median ns/word", *langs, "| paired median ratios and trimmed spread")
    for pipeline, (kernel, n) in itertools.product(images, cases):
        group = [r for r in rows if (r["pipeline"], r["kernel"], int(r["words"])) == (pipeline, kernel, n)]
        per_word = [median(int(r[lang + "_ns"]) / (n * int(r["passes"])) for r in group)
                    for lang in langs]
        line = [pipeline, kernel, str(n), "|", *[f"{v:.3f}" for v in per_word], "|"]
        for lang in langs[1:]:
            ratios = sorted(int(r[langs[0] + "_ns"]) / int(r[lang + "_ns"]) for r in group)
            tail = len(ratios) // 10
            line.append(f"{median(ratios):.3f} [{ratios[tail]:.3f}, {ratios[-1-tail]:.3f}]")
        print(" ".join(line))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="directory for emitted C, binaries and result TSVs")
    parser.add_argument("--cpu", type=int, required=True, help="one available logical CPU")
    parser.add_argument("--words", type=int, nargs="+", default=[4093, 1048573],
                        help="positive word counts per slice")
    parser.add_argument("--epilogue", action="store_true",
                        help="pair a narrower SIMD remainder policy with all three stock builds")
    args = parser.parse_args()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    build(args.out, args.epilogue)
    if args.epilogue:
        images = {"remainder": {"tail": "colang-tail", **{k: k + "-stock" for k in LANGS}}}
        blocks = 24
    else:
        images = {p: {k: k + "-" + p for k in LANGS} for p in ("stock", "shared")}
        blocks = 30
    cases = list(itertools.product(("affine", "axpy"), args.words))
    measure(args.out, args.cpu, cases, images, blocks)
    summarize(args.out / "timings.tsv", cases, images)
