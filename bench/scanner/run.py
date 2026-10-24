"""Run the checked frame scanner and native slice baselines on Linux x86-64."""

import argparse
import csv
import ctypes as C
from functools import partial
import itertools
import os
from pathlib import Path
import random
import re
import subprocess
from statistics import median
from time import perf_counter_ns


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LANGS = ("colang", "cpp", "rust", "index")
LAYOUTS = ("caller_first", "scanner_first")
MASK = C.c_size_t(-1).value
OPT = ["-O3", "-march=x86-64-v3", "-fPIC", "-c"]


class Slice(C.Structure):
    _fields_ = [("data", C.c_char_p), ("length", C.c_size_t)]


def build(out):
    def run(*cmd):
        subprocess.run(cmd, cwd=out, check=True)

    subprocess.run(["lake", "build", "scanC"], cwd=ROOT, check=True)
    with (out / "scan.c").open("w") as source:
        subprocess.run([ROOT / ".lake/build/bin/scanC"], stdout=source, check=True)
    run("clang", "-std=c11", *OPT, HERE / "repeat.c", "-o", "repeat.o")
    run("clang", "-std=c11", *OPT, HERE / "batch.c", "-o", "batch.o")
    run("clang", "-std=c11", *OPT, "scan.c", "-o", "colang.o")
    run("clang", "-std=c11", *OPT, HERE / "evidence/index.c", "-o", "index.o")
    run("clang++", "-std=c++20", *OPT, "-fno-exceptions", "-fno-rtti", HERE / "scan.cpp", "-o", "cpp.o")
    run("rustc", HERE / "scan.rs", "--crate-type=lib", "--edition=2021", "--emit=obj",
        "-Copt-level=3", "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3", "-Crelocation-model=pic",
        "-Ccodegen-units=1", "-o", "rust.o")
    libraries = {}
    with (out / "sizes.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["layout", "lang", "address", "scanner_bytes", "linked_text", "stripped_shared_object"])
        for layout, lang in itertools.product(LAYOUTS, LANGS):
            lib = out / f"{layout}-{lang}.so"
            objects = ["repeat.o", lang + ".o"]
            if layout == "scanner_first":
                objects.reverse()
            run("clang", "-shared", "-nostdlib", "-Wl,-Bsymbolic,-z,defs,--gc-sections,--build-id=none",
                *objects, "batch.o", "-o", lib)
            syms = subprocess.check_output(["nm", "-S", lib], text=True)
            text = subprocess.check_output(["size", "-A", lib], text=True)
            address, size = re.search(r"^(\w+) (\w+) T colang_scan$", syms, re.M).groups()
            linked = int(re.search(r"^\.text\s+(\d+)", text, re.M)[1])
            run("strip", "--strip-all", lib)
            writer.writerow([layout, lang, address, int(size, 16), linked, lib.stat().st_size])
            dll = C.CDLL(str(lib))
            dll.colang_scan.argtypes = [C.c_void_p, C.c_size_t]
            dll.repeat_scan.argtypes = [C.c_void_p, C.c_size_t, C.c_size_t]
            dll.repeat_batch.argtypes = [C.POINTER(Slice), C.c_size_t, C.c_size_t]
            dll.colang_scan.restype = dll.repeat_scan.restype = dll.repeat_batch.restype = C.c_size_t
            libraries[layout, lang] = dll
    return libraries


def reference(data):
    end = count = 0
    while end < len(data):
        start = end
        end += 1 + data[start]
        if end > len(data):
            return ~start & MASK
        count += 1
    return count


def validate(libs):
    maximal = bytes([0, 1, 255, 255, *range(255), 0])
    vectors = itertools.chain((None,), (maximal[:i] for i in range(len(maximal) + 1)),
                              (bytes(x) for n in range(6)
                               for x in itertools.product((0, 1, 2, 255), repeat=n)))
    for i, data in enumerate(vectors, start=1):
        want = reference(data or b"")
        for lang, lib in libs.items():
            actual = lib.colang_scan(data, len(data or b""))
            if actual != want:
                raise ValueError((lang, data, actual, want))
    print(f"{i} oracle comparisons per implementation and link layout")


def samples():
    rng = random.Random(8851)
    frames = []
    for i in range(4096):
        width = rng.randrange(128, 256) if i % 16 == 0 else rng.randrange(32)
        frames.append(bytes([width]) + rng.randbytes(width))
    for label, visited in (("valid", 4096), ("early", 8), ("late", 4096)):
        data = b"".join(frames[:visited])
        if label != "valid":
            assert len(frames[visited - 1]) > 1
            data = data[:-1]
        yield label, visited, [data]

    # Each length from 1 through 32 occurs twice complete and twice truncated.
    mixed = []
    rng = random.Random(91029)
    for visited in range(1, 33):
        for truncated in (False, True, False, True):
            packet = bytearray()
            for i in range(visited):
                width = rng.randrange(1 if i == visited - 1 else 0, 32)
                packet.append(width)
                packet.extend(rng.randbytes(width))
            mixed.append(bytes(packet[:-1] if truncated else packet))
    rng.shuffle(mixed)
    yield "mixed", 4 * sum(range(1, 33)), mixed


def measure(out, libs):
    rng = random.Random(59179)
    cases = {}
    for name, visited, inputs in samples():
        batch = (Slice * len(inputs))(*(Slice(data, len(data)) for data in inputs))
        answers = [reference(data) for data in inputs]
        for layout in LAYOUTS:
            calls = {}
            for lang in LANGS:
                lib = libs[layout, lang]
                for data, want in zip(inputs, answers):
                    if lib.colang_scan(data, len(data)) != want:
                        raise ValueError((lang, name, want))
                if len(inputs) == 1:
                    calls[lang] = partial(lib.repeat_scan, inputs[0], len(inputs[0]))
                else:
                    calls[lang] = partial(lib.repeat_batch, batch, len(inputs))
            cases[name, layout] = visited, sum(map(len, inputs)), sum(answers), calls
    groups = list(cases)
    orders = {key: list(itertools.permutations(LANGS)) for key in groups}
    for order in orders.values():
        rng.shuffle(order)
    ratios = {key: {lang: [] for lang in LANGS[1:]} for key in groups}
    with (out / "timings.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["block", "case", "layout", "bytes", "headers", "reps", "order",
                         *(lang + "_ns" for lang in LANGS)])
        for block in range(len(orders[groups[0]])):
            rng.shuffle(groups)
            for key in groups:
                visited, nbytes, want, calls = cases[key]
                order = orders[key][block]
                reps = (1 << 22) // visited
                elapsed = {}
                for lang in order:
                    scan = calls[lang]
                    assert scan(8) == want * 8 & MASK
                    start = perf_counter_ns()
                    total = scan(reps)
                    elapsed[lang] = perf_counter_ns() - start
                    if total != want * reps & MASK:
                        raise ValueError((lang, key, total))
                writer.writerow([block, *key, nbytes, visited, reps, ",".join(order),
                                 *(elapsed[lang] for lang in LANGS)])
                for lang in LANGS[1:]:
                    ratios[key][lang].append(elapsed["colang"] / elapsed[lang])
    for key, comparisons in ratios.items():
        for lang, paired in comparisons.items():
            x = sorted(paired)
            print(*key, f"colang/{lang}: {median(x):.3f} [{x[2]:.3f}, {x[-3]:.3f}]")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cpu", required=True, type=int)
    args = parser.parse_args()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    libraries = build(args.out)
    os.sched_setaffinity(0, {args.cpu})
    validate(libraries)
    measure(args.out, libraries)
