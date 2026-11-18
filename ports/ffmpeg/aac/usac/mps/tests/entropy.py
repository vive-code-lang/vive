"""Compare bit positions, exact errors and complete MPS parameter state against FFmpeg."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from upstream.native_probe import compile_unit, relink


def histories(build, out, flags):
    obj, exe = out / "entropy.o", out / "entropy"
    compile_unit(build, "libavcodec/aac/aacdec_usac_mps212.c", HERE / "entropy_client.c", obj, flags)
    relink(build, obj, exe, flags, probe=True)
    with subprocess.Popen([exe], stdout=subprocess.PIPE) as proc:
        while header := proc.stdout.read(24):
            family, case, phase, status, bits, count = struct.unpack("=6i", header)
            yield (family, case, phase), (status, bits, proc.stdout.read(count))
        if result := proc.wait():
            raise SystemExit(f"MPS observer exited {result}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitizers else []
    # The reference shifts a negative signed IPD differential to attach its low bit.
    # The checked worker spells that operation as an unsigned fixed-width shift.
    stock_flags = [*flags, '-fno-sanitize=shift-base'] if args.sanitizers else flags
    with TemporaryDirectory() as tmp:
        original, candidate = Path(tmp) / "stock", Path(tmp) / "candidate"
        original.mkdir()
        candidate.mkdir()
        counts = [0, 0]
        for (key, ref), (other, got) in zip(histories(args.stock.resolve(), original, stock_flags),
                                              histories(args.candidate.resolve(), candidate, flags), strict=True):
            if key != other or ref != got:
                offset = next((i for i, (x, y) in enumerate(zip(ref[2], got[2])) if x != y), None)
                raise SystemExit(f"MPS {key}: stock {ref[:2]}, checked {got[:2]}, first changed state byte {offset}")
            counts[key[0]] += 1
    print(f"Matched {counts[0]} reshape runs and {counts[1]} entropy states, including bit positions and errors.")


if __name__ == "__main__":
    main()
