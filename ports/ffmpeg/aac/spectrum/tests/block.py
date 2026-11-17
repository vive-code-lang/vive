"""Compare complete AAC spectral blocks and coupling transactions under the stock and Surface decoders."""
import argparse
from io import BytesIO
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.native_probe import compile_unit, relink


def observe(build, out, fixed, flags):
    flavor = "fixed" if fixed else "float"
    obj = out / f"spectral-{flavor}.o"
    exe = out / f"spectral-{flavor}"
    compile_unit(build, f"libavcodec/aac/aacdec_{flavor}.c", HERE / "block_client.c",
                 obj, [*flags, f"-DAAC_TEST_FIXED={int(fixed)}"])
    relink(build, obj, exe, flags, probe=True)
    records = {}
    data = BytesIO(subprocess.check_output([exe]))
    while line := data.readline():
        family, case, phase, size = map(int, line.split())
        records[family, case, phase] = data.read(size)
    return records


def instrumented_nan_signs(left, right):
    # ASan on x86 Clang can flip the sign of the canonical NaN produced by
    # the native pulse expression. All observation fields and other bits count.
    header = 13 * 4
    if left[:header] != right[:header] or len(left) != len(right):
        return 0
    count = 0
    for (a,), (b,) in zip(struct.iter_unpack("=I", left[header:]), struct.iter_unpack("=I", right[header:])):
        if a != b:
            if {a, b} != {0x7fc00000, 0xffc00000}:
                return 0
            count += 1
    return count


def compare(original, candidate, name, instrumented=False):
    nan_signs = 0
    if original.keys() != candidate.keys():
        raise SystemExit(f"{name} executed a different set of blocks")
    for key, expected in original.items():
        actual = candidate[key]
        if expected != actual:
            if instrumented and name == "float" and key[0] == 0:
                signs = instrumented_nan_signs(expected, actual)
                if signs:
                    nan_signs += signs
                    continue
            first = next((i for i, (x, y) in enumerate(zip(expected, actual)) if x != y),
                         min(len(expected), len(actual)))
            print("stock  ", struct.unpack_from("=13I", expected), file=sys.stderr)
            print("checked", struct.unpack_from("=13I", actual), file=sys.stderr)
            raise SystemExit(f"{name} family/case/attempt {key} differs at byte {first}: "
                             f"{expected[first:first+8].hex()} vs {actual[first:first+8].hex()}")
    print(f"{name}: {sum(k[0] == 0 for k in original)} spectral blocks, "
          f"{sum(k[0] == 1 for k in original)} coupling blocks matched"
          + (f" with {nan_signs} instrumented canonical NaN signs differing" if nan_signs else ""))
    return nan_signs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitizers else []
    with TemporaryDirectory() as temp:
        out = Path(temp)
        (out / "stock").mkdir()
        (out / "candidate").mkdir()
        for fixed in (False, True):
            original = observe(args.stock.resolve(), out / "stock", fixed, flags)
            candidate = observe(args.candidate.resolve(), out / "candidate", fixed, flags)
            name = "fixed" if fixed else "float"
            if compare(original, candidate, name, instrumented=args.sanitizers):
                # Check the original encoding of every bit on the native build.
                compare(observe(args.stock.resolve(), out / "stock", fixed, []),
                        observe(args.candidate.resolve(), out / "candidate", fixed, []), name)


if __name__ == "__main__":
    main()
