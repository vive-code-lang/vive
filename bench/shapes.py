"""Measure callable generic query bodies and their dispatch tables on x86-64 Linux."""

import argparse
import csv
import ctypes
import itertools
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def cpp_source(kind, n):
    result = "n" if kind == "length" else "n * sizeof(T)"
    entries = ", ".join(f"query<Record<{k}>>" for k in range(1, n + 1))
    return f"""#include <cstddef>
template <size_t N> struct Record {{ unsigned char payload[N]; }};
template <class T> static size_t query(const void *, size_t n) {{ return {result}; }}
using Query = size_t (*)(const void *, size_t);
extern "C" Query const colang_table[] = {{{entries}}};
"""


def rust_source(kind, n):
    result = "n" if kind == "length" else "n.wrapping_mul(core::mem::size_of::<T>())"
    entries = ", ".join(f"query::<Record<{k}>>" for k in range(1, n + 1))
    return f"""#![no_std]
#[repr(transparent)]
struct Record<const N: usize>([u8; N]);
extern "C" fn query<T>(_: *const u8, n: usize) -> usize {{ {result} }}
type Query = extern "C" fn(*const u8, usize) -> usize;
#[no_mangle] pub static colang_table: [Query; {n}] = [{entries}];
"""


def measure(lib, kind, n):
    symbols = output("nm", "-S", lib).splitlines()
    sizes = {int(p[0], 16): int(p[1], 16) for line in symbols
             if len(p := line.split()) == 4 and p[2] in ("t", "T")}
    entry = next(s.split() for s in symbols if s.endswith(" colang_table"))
    sections = output("size", "-A", lib)
    text = int(re.search(r"^\.text\s+(\d+)", sections, re.M)[1])
    rela = int(re.search(r"^\.rela.dyn\s+(\d+)", sections, re.M)[1])
    subprocess.run(["strip", "--strip-all", lib], check=True)

    query = ctypes.CFUNCTYPE(ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t)
    image = ctypes.CDLL(str(lib))
    table = (query * n).in_dll(image, "colang_table")
    base = ctypes.addressof(table) - int(entry[0], 16)
    targets = {ctypes.cast(fn, ctypes.c_void_p).value - base for fn in table}
    # Call every entry through the published ABI on representable, valid slices.
    payload = (ctypes.c_ubyte * (n * 19))()
    for width, fn in enumerate(table, 1):
        for count in (0, 1, 19):
            expected = count if kind == "length" else count * width
            if fn(payload, count) != expected:
                raise ValueError(f"wrong {kind} for {width}-byte records")
    return len(targets), sum(sizes[t] for t in targets), text, int(entry[1], 16), rela, lib.stat().st_size


def run(out):
    subprocess.run(["lake", "build", "kernelC"], cwd=ROOT, check=True)
    emitter = ROOT / ".lake/build/bin/kernelC"
    host = re.search(r"^host: (.+)$", output("rustc", "-vV"), re.M)[1]
    lld = Path(output("rustc", "--print", "sysroot")) / "lib/rustlib" / host / "bin/gcc-ld/ld.lld"
    flags = ["-O3", "-march=x86-64-v3", "-fPIC", "-ffunction-sections", "-fdata-sections"]
    with (out / "shapes.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["query", "types", "language", "icf", "targets", "target_bytes",
                         "text_bytes", "table_bytes", "relocation_bytes", "stripped_dso_bytes"])
        for kind, n in itertools.product(("length", "bytes"), (1, 8, 32)):
            case = out / f"{kind}-{n}"
            case.mkdir(exist_ok=True)
            (case / "colang.c").write_text(output(emitter, "family", kind, str(n)) + "\n")
            (case / "cpp.cpp").write_text(cpp_source(kind, n))
            (case / "rust.rs").write_text(rust_source(kind, n))
            frontends = {
                "colang": ["clang", "-std=c11", *flags, "-c", "colang.c"],
                "cpp": ["clang++", "-std=c++20", *flags, "-c", "cpp.cpp"],
                "rust": ["rustc", "--edition=2021", "--crate-type=lib", "--emit=obj", "-Copt-level=3",
                         "-Ctarget-cpu=x86-64-v3", "-Crelocation-model=pic", "-Cpanic=abort", "rust.rs"],
            }
            for lang, cmd in frontends.items():
                obj = lang + ".o"
                subprocess.run([*cmd, "-o", obj], cwd=case, check=True)
                for icf in ("none", "all"):
                    lib = case / f"{lang}-{icf}.so"
                    subprocess.run(["clang", f"--ld-path={lld}", "-shared", "-nostdlib",
                                    f"-Wl,--gc-sections,--build-id=none,--icf={icf}", obj, "-o", lib],
                                   cwd=case, check=True)
                    writer.writerow([kind, n, lang, icf, *measure(lib, kind, n)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    directory = parser.parse_args().out.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    run(directory)
