"""Check exact binary64 bits in the reference machine and at the ordinary native export."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import random
import shutil
import subprocess


here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", type=Path, default=here.parents[2])
parser.add_argument("--lean", default=shutil.which("lean"))
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
core = args.core.resolve()
args.out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(core / ".lake/build/lib/lean"))
mask = (1 << 64) - 1


def bits(word):
    signed = word if word < 1 << 63 else word - (1 << 64)
    if signed == 0:
        return 0
    magnitude = abs(signed)
    exponent = magnitude.bit_length() - 1
    shift = exponent - 52
    if shift > 0:
        unit = 1 << shift
        significand, rem = divmod(magnitude, unit)
        if 2 * rem > unit or (2 * rem == unit and significand & 1):
            significand += 1
        if significand == 1 << 53:
            exponent += 1
            significand >>= 1
    else:
        significand = magnitude << -shift
    return (int(signed < 0) << 63) | ((exponent + 1023) << 52) | (significand - (1 << 52))


def inputs():
    words = {0, 1, mask, 0x80000000, 0xffffffff, 0xffffffff80000000,
             (1 << 63) - 1, 1 << 63, (1 << 63) + 1}
    for power in range(53, 64):
        half = 1 << (power - 53)
        ties = [half, 3 * half] + ([-(half // 2)] if power > 53 else [])
        for tie in ties:
            for offset in (-1, 0, 1):
                n = (1 << power) + tie + offset
                for signed in (n, -n):
                    if -(1 << 63) <= signed < 1 << 63:
                        words.add(signed & mask)
    rng = random.Random(15402)
    words.update(rng.getrandbits(64) for _ in range(1024))
    return sorted(words)


records = []


def run(label, command, text=None):
    argv = list(map(str, command))
    proc = subprocess.Popen(argv, cwd=core, env=env, text=True, stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stdout, stderr = proc.communicate(text)
    records.append(dict(label=label, argv=argv, pid=proc.pid, exit=proc.returncode, stdout=stdout, stderr=stderr))
    if proc.returncode:
        raise RuntimeError(f"{label}\n{stdout}{stderr}")
    return stdout


values = inputs()
expected = [bits(v) for v in values]
probe = core / "design/ieee/MachineProbe.lean"
source = here / "bits.vive"
run("source", ["git", "rev-parse", "HEAD"])
run("check", [core / ".lake/build/bin/vive", "check", source])
calls = "".join(f"signed_bits {v}\n" for v in values)
reference = list(map(int, run("reference", [args.lean, "--run", probe, source], calls).splitlines()))
assert reference == expected
cfile = args.out / "export.c"
cfile.write_text(run("export", [core / ".lake/build/bin/nativeC", "export", source, "signed_bits",
                               "vive_signed_bits"]))
shim = args.out / "rounding.c"
shim.write_text("""#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
extern bool vive_signed_bits(uint64_t, uint64_t *);
int probe_upward(uint64_t word, uint64_t *out) {
    int prior = fegetround();
    if (prior == -1 || fesetround(FE_UPWARD)) return -1;
    int ok = vive_signed_bits(word, out);
    return fesetround(prior) ? -1 : ok;
}
""")
outputs = {}
for compiler in ("clang-18", "gcc-13"):
    library = args.out / f"{compiler}.so"
    run(compiler, [compiler, "-std=c11", "-D_GNU_SOURCE", "-O3", "-fPIC", "-shared",
                   f"-I{core / 'runtime'}", cfile, shim, "-lm", "-o", library])
    dll = C.CDLL(str(library.resolve()))
    dll.vive_signed_bits.argtypes = dll.probe_upward.argtypes = [C.c_uint64, C.POINTER(C.c_uint64)]
    dll.vive_signed_bits.restype = C.c_bool
    dll.probe_upward.restype = C.c_int
    rows = []
    for value in values:
        output = C.c_uint64(0)
        assert dll.vive_signed_bits(value, C.byref(output))
        rows.append(output.value)
    assert rows == expected
    bad = C.c_uint64(0xdeadbeef)
    assert dll.probe_upward((-(2**53 + 1)) & mask, C.byref(bad)) == 0 and bad.value == 0xdeadbeef
    outputs[compiler] = rows
(args.out / "commands.json").write_text(json.dumps(records, indent=2) + "\n")
with (args.out / "cases.tsv").open("w") as file:
    file.write("word\toracle\treference\tclang\tgcc\n")
    for i, value in enumerate(values):
        file.write("\t".join(f"{n:016x}" for n in (value, expected[i], reference[i],
                                                  outputs["clang-18"][i], outputs["gcc-13"][i])) + "\n")
print(f"{len(values)} reference and {2*len(values)} native conversions agree; both upward-mode calls refused")
