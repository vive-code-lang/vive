"""Compare public scaler lifecycle, color state, allocation failures and table aliases."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe


def run(exes):
    total = 0
    for cpu in ("0", "1"):
        records = [subprocess.check_output([exe, cpu], text=True).splitlines() for exe in exes]
        if records[0] != records[1]:
            i = next((i for i, pair in enumerate(zip(*records)) if pair[0] != pair[1]),
                     min(map(len, records)))
            raise ValueError(f"CPU dispatch {cpu}, record {i}, context {records[0][max(i-2,0):i]}: "
                             f"stock {records[0][i:i+1]}, Vive {records[1][i:i+1]}")
        total += len(records[0])
    print(f"{total} matching public state records under scalar and native CPU dispatch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--sanitize", action="store_true",
                        help="instrument the public caller and allocator redzones")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exes = [Path(tmp) / name for name in ("stock", "vive")]
        flags = ("-fsanitize=address", "-fno-omit-frame-pointer") if args.sanitize else ()
        probe(args.stock.resolve(), exes[0], args.cc, None, HERE / "probe.c", cflags=flags)
        probe(args.vive.resolve(), exes[1], args.cc, args.link.resolve(), HERE / "probe.c", cflags=flags)
        run(exes)
