"""Compare a recognized word circuit and a near-match through the checked and native entry points."""
import argparse
import ctypes
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
PORT = CORE.parent / "ports/defradb"


def native_entries(tmp, file, worker, compiler, cc):
    symbol = "vive_" + worker
    unit = file.with_suffix(".c")
    with unit.open("w") as output:
        subprocess.run([compiler, "export", file, worker, symbol], cwd=CORE, stdout=output, check=True)
    for opt in ("-O2", "-Os"):
        image = tmp / (file.stem + opt + ".so")
        subprocess.run([cc, opt, "-std=c11", "-shared", "-fPIC", "-I", CORE / "runtime", unit, "-o", image], check=True)
        yield opt, getattr(ctypes.CDLL(str(image)), symbol)


def check_variant(tmp, name, source, worker, expected_constant, compiler, cc, family=()):
    file = tmp / (name + ".vive")
    source += f"\nproc run_block in data:mutbytes ok = err =\n  call {worker} data ?\n  return ok\nend\n"
    file.write_text(source)
    reference = subprocess.check_output(
        ["lake", "env", "lean", "--run", HERE / "Reference.lean", file, worker, *family], cwd=CORE, text=True
    ).splitlines()
    assert reference[0] == expected_constant, (name, reference[0])
    for opt, invoke in native_entries(tmp, file, "run_block", compiler, cc):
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


def check_stream(tmp, name, source, compiler, cc):
    file = tmp / (name + ".vive")
    file.write_text(source)
    worker = "sha256_update"
    rows = subprocess.check_output(
        ["lake", "env", "lean", "--run", HERE / "StreamReference.lean", file, worker], cwd=CORE, text=True
    ).splitlines()
    for opt, invoke in native_entries(tmp, file, worker, compiler, cc):
        invoke.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
        invoke.restype = ctypes.c_bool
        for row in rows:
            size, count, length, ok, output = row.split(" ")
            size, count, length = map(int, (size, count, length))
            initial = bytearray((17*i + 23) % 256 for i in range(size))
            initial[32:40] = count.to_bytes(8, "big")
            input_bytes = bytes((29*i + 7) % 256 for i in range(length))
            data = bytearray(b"\xa7"*9 + initial + b"\xa7"*8)
            inputs = bytearray(b"\x61"*5 + input_bytes + b"\x61"*7)
            dst = (ctypes.c_ubyte * len(data)).from_buffer(data)
            src = (ctypes.c_ubyte * len(inputs)).from_buffer(inputs)
            result = invoke(ctypes.byref(dst, 9), size, ctypes.byref(src, 5), length)
            expected = bytes(map(int, output.split(",")))
            assert result == (ok == "true") and data == b"\xa7"*9 + expected + b"\xa7"*8, (name, opt, row)
            assert inputs == b"\x61"*5 + input_bytes + b"\x61"*7


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    original = (PORT / "sha256/rounds.vive").read_text()
    renamed = original.replace("sha256_", "mix_").replace("round", "lap").replace("0x428a2f98", "0x0328251f")
    # This store changes observable state outside the chaining words and schedule.
    accumulate = "  call sha256_accumulate context 28 h ?\n"
    changed = original.replace(accumulate, accumulate + "  bytes.write context 32 u32be 235 ?\n")
    # Input word 8 equals 8 in the concrete sample, but it is arbitrary in the program.
    coincident = original.replace(accumulate, accumulate + "  bytes.write context 32 u32be 8 ?\n")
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
            ("sha", original, "sha256_compress_portable", str(0x428a2f98)),
            ("renamed", renamed, "mix_compress_portable", str(0x0328251f)),
            ("extra-write", changed, "sha256_compress_portable", "scalar"),
            ("coincident-write", coincident, "sha256_compress_portable", "scalar"),
            ("high-shift", high, "sha256_compress_portable", "scalar"),
            ("classic", classic, "sha256_compress_portable", str(0x428a2f98)),
            ("different-majority", near, "sha256_compress_portable", "scalar"),
            ("regrouped", original.replace(sums, grouped), "sha256_compress_portable", str(0x428a2f98)),
            ("classic-regrouped", classic.replace(sums, grouped), "sha256_compress_portable", str(0x428a2f98)),
        ):
            check_variant(tmp, variant, source, worker, constant, args.native_c.resolve(), args.cc)
        sha1 = (PORT / "sha1/rounds.vive").read_text()
        finish = "  call sha1_accumulate context 16 e ?\n"
        for name, source, worker, tag in (
            ("sha1", sha1, "sha1_compress_portable", "sha1"),
            ("sha1-renamed", sha1.replace("sha1_", "mix_"), "mix_compress_portable", "sha1"),
            ("sha1-constant", sha1.replace("0x6ed9eba1", "0x6ed9eba0"), "sha1_compress_portable", "scalar"),
            ("sha1-count", sha1.replace(finish, finish + "  bytes.write context 20 u32be 7 ?\n"), "sha1_compress_portable", "scalar"),
        ):
            check_variant(tmp, name, source, worker, tag, args.native_c.resolve(), args.cc, ("sha1",))
        reset = "  call sha256_compress context ?\n  set pos 40\n"
        stream = (PORT / "sha256/sha256.vive").read_text()
        (tmp / "block.vive").write_text((PORT / "sha256/block.vive").read_text())
        for name, source, rounds in (
            ("stream", stream, original),
            ("stream-regrouped", stream, classic.replace(sums, grouped)),
            ("shifted-reset", stream.replace(reset, reset.replace("pos 40", "pos 41")), original),
            ("observable-write", stream.replace(reset, reset + "  bytes.write context 32 u32be 235 ?\n"), original),
        ):
            (tmp / "rounds.vive").write_text(rounds)
            check_stream(tmp, name, source, args.native_c.resolve(), args.cc)
    print("Thirteen circuit decisions, 312 complete reference frames and 624 native return/region/canary comparisons.")
    print("Four block-consumer variants matched the reference on 64 complete native updates.")


if __name__ == "__main__":
    main()
