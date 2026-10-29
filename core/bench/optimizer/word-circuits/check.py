"""Compare a recognized word circuit and a near-match through the checked and native entry points."""
import argparse
import ctypes
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
ORIGINAL = CORE.parent / "ports/defradb/sha256/sha256.vive"


def check_variant(tmp, name, source, worker, expected_constant, compiler, cc):
    file = tmp / (name + ".vive")
    source += f"\nproc run_block in data:mutbytes ok = err =\n  call {worker} data ?\n  return ok\nend\n"
    file.write_text(source)
    reference = subprocess.check_output(
        ["lake", "env", "lean", "--run", HERE / "Reference.lean", file, worker], cwd=CORE, text=True
    ).splitlines()
    assert reference[0] == expected_constant, (name, reference[0])
    unit = tmp / (name + ".c")
    with unit.open("w") as f:
        subprocess.run([compiler, "export", file, "run_block", "vive_run_block"], cwd=CORE, stdout=f, check=True)
    for opt in ("-O2", "-Os"):
        image = tmp / (name + opt + ".so")
        subprocess.run([cc, opt, "-std=c11", "-shared", "-fPIC", "-I", CORE / "runtime", unit, "-o", image], check=True)
        invoke = ctypes.CDLL(str(image)).vive_run_block
        invoke.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
        invoke.restype = ctypes.c_bool
        for row in reference[1:]:
            seed, count, ok, result = row.split(" ", 3)
            size = int(count)
            before = bytes((int(seed) + 17*i) % 256 for i in range(size))
            data = bytearray(b"\xa7" * 9 + before + b"\xa7" * 8)
            buf = (ctypes.c_ubyte * len(data)).from_buffer(data)
            observed = invoke(ctypes.byref(buf, 9), size)
            after = bytes(map(int, result.split(","))) if result else b""
            assert observed == (ok == "true") and data == b"\xa7"*9 + after + b"\xa7"*8, (name, opt, seed, size)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    original = ORIGINAL.read_text()
    renamed = original.replace("sha256_", "mix_").replace("round", "lap").replace("0x428a2f98", "0x0328251f")
    # This store changes observable state outside the chaining words and schedule.
    accumulate = "  call sha256_accumulate context 28 h ?\n"
    changed = original.replace(accumulate, accumulate + "  bytes.write context 32 u32be 235 ?\n")
    # The added high bit enters the low result of the following right shift.
    high = original.replace("shift_right:\n", "shift_right:\n  or value value 0x100000000\n")
    # The conventional choose and majority formulas have the same truth tables.
    choice = "  xor part f g\n  and part part e\n  xor part part g\n"
    majority = "  xor part a b\n  and part part c\n  and w a b\n  xor part part w\n"
    classic = original.replace(choice, "  and part e f\n  xor t2 e 0xffffffff\n  and t2 t2 g\n  xor part part t2\n")
    classic = classic.replace(majority, "  and part a b\n  and w a c\n  xor part part w\n  and w b c\n  xor part part w\n")
    near = classic.replace("  and w b c\n", "  or w b c\n")
    sums = "  add t1 t1 part\n  add t1 t1 h\n  add t1 t1 w\n  add t1 t1 k\n"
    grouped = "  add part part h\n  add t1 t1 w\n  add part part k\n  add t1 t1 part\n"
    with tempfile.TemporaryDirectory(prefix="vive-word-circuits-") as name:
        tmp = Path(name)
        for variant, source, worker, constant in (
            ("sha", original, "sha256_compress", str(0x428a2f98)),
            ("renamed", renamed, "mix_compress", str(0x0328251f)),
            ("extra-write", changed, "sha256_compress", "scalar"),
            ("high-shift", high, "sha256_compress", "scalar"),
            ("classic", classic, "sha256_compress", str(0x428a2f98)),
            ("different-majority", near, "sha256_compress", "scalar"),
            ("regrouped", original.replace(sums, grouped), "sha256_compress", str(0x428a2f98)),
            ("classic-regrouped", classic.replace(sums, grouped), "sha256_compress", str(0x428a2f98)),
        ):
            check_variant(tmp, variant, source, worker, constant, args.native_c.resolve(), args.cc)
    print("Eight circuit decisions, 192 complete reference frames and 384 native return/region/canary comparisons.")


if __name__ == "__main__":
    main()
