"""Compare a monomorphized Rust trait and C++ template with the same checked call boundary."""
import csv
import argparse
import ctypes
import json
import os
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--out", required=True, type=Path)
parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
parser.add_argument("--nominal", type=int, choices=(1, 8, 32), nargs="+", default=(1, 8, 32))
args = parser.parse_args()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)
rust = args.rustc
mask = (1 << 64) - 1
word = ctypes.c_uint64


def cpp(n):
    markers = [f"struct Policy{i} {{}};" for i in range(1, n+1)]
    cases = [f"    case {i}: return finish<{'Word' if i==0 else 'Policy'+str(i)}>({i}, x, out);"
             for i in range(n + 1)]
    return "\n".join(["#include <stdint.h>", "namespace {", "struct Word {};", *markers, """
template<typename Policy>
bool mix(uint64_t x, uint64_t &y) {
    y = (x * 5 + 11) ^ 91;
    return true;
}

template<> bool mix<Word>(uint64_t x, uint64_t &y) {
    if (x == 0) return false;
    y = x ^ 17;
    return true;
}

template<typename Policy>
bool finish(uint64_t tag, uint64_t x, uint64_t *out) {
    uint64_t value;
    if (!mix<Policy>(x, value)) return false;
    *out = value + tag;
    return true;
}
}

extern "C" bool vive_dispatch(uint64_t tag, uint64_t x, uint64_t *out) {
    switch (tag) {""", *cases, "    default: return false;\n    }\n}\n"])


def rs(n):
    markers = [f"struct Policy{i}; impl Policy for Policy{i} {{}}" for i in range(1, n+1)]
    cases = [f"        {i} => finish::<{'Word' if i==0 else 'Policy'+str(i)}>({i}, x)," for i in range(n+1)]
    return "\n".join(["""#![no_std]
trait Policy {
    fn mix(x: u64) -> Option<u64> {
        Some(x.wrapping_mul(5).wrapping_add(11) ^ 91)
    }
}
struct Word;
impl Policy for Word {
    fn mix(x: u64) -> Option<u64> {
        (x != 0).then_some(x ^ 17)
    }
}
fn finish<P: Policy>(tag: u64, x: u64) -> Option<u64> {
    P::mix(x).map(|y| y.wrapping_add(tag))
}
""", *markers, """
#[no_mangle]
pub unsafe extern "C" fn vive_dispatch(tag: u64, x: u64, out: *mut u64) -> bool {
    let value = match tag {""", *cases, """        _ => None,
    };
    if let Some(v) = value {
        out.write(v);
        true
    } else {
        false
    }
}
"""])


def run(argv):
    return subprocess.check_output(list(map(str, argv)), text=True)


def check(lib, n):
    f = ctypes.CDLL(str(lib)).vive_dispatch
    f.argtypes, f.restype = [word, word, ctypes.POINTER(word)], ctypes.c_bool
    count = 0
    for tag in [*range(n + 2), mask]:
        for x in (0, 1, 42, mask):
            success = tag <= n and (x != 0 or tag != 0)
            expected = (x ^ 17) if tag == 0 else ((((x * 5 + 11) & mask) ^ 91) + tag) & mask
            result = word(0xfeed)
            assert f(tag, x, ctypes.byref(result)) == success
            assert result.value == (expected if success else 0xfeed)
            count += 1
    return count


commands = []
def execute(argv):
    commands.append([str(i) for i in argv])
    return run(argv)


rows = []
for n in args.nominal:
    cc_src, rs_src = out / f"control-{n}.cc", out / f"control_{n}.rs"
    cc_src.write_text(cpp(n))
    rs_src.write_text(rs(n))
    for label, compiler, level, linker in [
        ("cpp-clang", "clang++-18", "-O3", "clang-18"), ("cpp-clang", "clang++-18", "-Oz", "clang-18"),
        ("cpp-gcc", "g++", "-O3", "gcc"), ("cpp-gcc", "g++", "-Os", "gcc"),
        ("rust", rust, "3", "clang-18"), ("rust", rust, "z", "clang-18"),
    ]:
        stem = f"{label}-{n}-{level.strip('-')}"
        obj, lib = out / f"{stem}.o", out / f"{stem}.so"
        if label == "rust":
            execute([compiler, "--edition=2021", "--crate-type=lib", "--emit=obj", "-C", f"opt-level={level}",
                     "-C", "panic=abort", "-C", "relocation-model=pic", rs_src, "-o", obj])
        else:
            execute([compiler, "-std=c++17", level, "-fPIC", "-fno-exceptions", "-fno-rtti", "-c", cc_src, "-o", obj])
        execute([linker, "-shared", obj, "-o", lib])
        execute(["strip", "--strip-unneeded", lib])
        size = execute(["size", "-A", "-d", obj])
        (out / f"{stem}.sections").write_text(size)
        sections = {line.split()[0]: int(line.split()[1]) for line in size.splitlines()
                    if line.lstrip().startswith(".")}
        text = sum(v for k, v in sections.items() if k.startswith(".text"))
        code_data = sum(v for k, v in sections.items() if k.startswith((".text", ".rodata", ".data", ".bss")))
        count = check(lib, n)
        rows.append([n, label, level, count, text, code_data, obj.stat().st_size, lib.stat().st_size])
with (out / "external.tsv").open("w") as f:
    t = csv.writer(f, delimiter="\t", lineterminator="\n")
    t.writerow(["nominal_fallbacks", "language", "level", "histories", "text", "code_and_data", "object_file", "stripped_so"])
    t.writerows(rows)
(out / "external-commands.json").write_text(json.dumps(commands, indent=2) + "\n")
(out / "control-tools.txt").write_text(run([rust, "-vV"]) + run(["clang++-18", "--version"]) + run(["g++", "--version"]))
print(f"{len(rows)} external products, {sum(r[3] for r in rows)} observed C-ABI calls")
