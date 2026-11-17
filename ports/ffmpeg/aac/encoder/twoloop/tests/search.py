"""Compare two-loop quantizer decisions from registered AAC encoders on real PCM."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from upstream.native_probe import compile_unit, relink

HEADER = struct.Struct("=10I")
RECORD = HEADER.size + 2 * 128 + 4 * 128


def decisions(build, out):
    out.mkdir()
    obj = out / "search.o"
    exe = out / "search"
    compile_unit(build, "libavcodec/aaccoder.c", HERE / "search_client.c", obj)
    relink(build, obj, exe, probe=True)
    raw = subprocess.check_output([exe])
    if len(raw) % RECORD:
        raise ValueError("incomplete AAC search observation")
    return [raw[i:i + RECORD] for i in range(0, len(raw), RECORD)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        stock = decisions(args.stock.resolve(), Path(tmp) / "stock")
        checked = decisions(args.candidate.resolve(), Path(tmp) / "checked")
    if len(stock) != len(checked):
        raise SystemExit(f"Stock ran {len(stock)} searches, candidate ran {len(checked)}")
    for a, b in zip(stock, checked):
        if a != b:
            case, call = HEADER.unpack_from(a)[:2]
            byte = next(i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1])
            which = ("context", "zero flags", "codebooks", "scalefactors")[
                sum(byte >= bound for bound in (HEADER.size, HEADER.size + 128, HEADER.size + 256))]
            raise SystemExit(f"AAC search case {case}, call {call}, {which} differs at byte {byte}")
    short = sum(HEADER.unpack_from(row)[4] == 8 for row in stock)
    print(f"Matched {len(stock)} quantizer decisions ({short} short-window decisions) from 50 input frames.")


if __name__ == "__main__":
    main()
