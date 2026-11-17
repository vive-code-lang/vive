"""Compare complete packed rows, untouched bytes and error diffusion state."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from swscale.registered.check import probe, run

THREE = ("monow", "monob", "yuyv422", "yvyu422", "uyvy422", "ya8", "ya16le", "ya16be",
         "ayuv", "uyva", "vuya", "vuyx", "vyu444")
FILTERED = ("y210le", "y212le", "y216le", "xv30le", "v30xle", "xv36le", "xv36be",
            "ayuv64le", "ayuv64be", "xv48le", "xv48be")


def cases():
    for fmt in (*THREE, *FILTERED):
        for mode in ((0, 1, 2) if fmt in THREE else (0,)):
            for width in (0, 1, 2, 5, 7, 8, 9, 17, 31, 32):
                for variant, (alpha, phase) in enumerate(((0, 0), (1, 1), (2, 2047),
                                                         (1, 2048), (0, 4095), (1, 4096))):
                    for diffusion in ((0, 1) if fmt in ("monow", "monob") else (0,)):
                        seed = width * 103 + phase * 17 + mode * 7 + variant
                        yield fmt, mode, width, alpha, diffusion, phase, seed % 29, variant, seed


def compare(stock, checked):
    specs = list(cases())
    request = "".join(" ".join(map(str, spec)) + "\n" for spec in specs).encode()
    reference, actual = [subprocess.check_output([exe], input=request) for exe in (stock, checked)]
    stride = len(reference) // len(specs)
    if len(reference) != len(actual) or len(reference) != stride * len(specs):
        raise ValueError("different number of packed row records")
    if reference != actual:
        pos = next(i for i, (x, y) in enumerate(zip(reference, actual)) if x != y)
        case, off = divmod(pos, stride)
        raise ValueError(f"{specs[case]}, byte {off}: stock {reference[pos]}, Vive {actual[pos]}")
    return len(specs)


def public_cases():
    for fmt in (*THREE, *FILTERED):
        for src in ("yuv420p", "yuva444p", "gbrp16le"):
            for sw, sh, dw, dh, si, di, split, flags in (
                (35, 12, 19, 7, 0, 0, 0, 4), (17, 8, 26, 13, 5, 10, 4, 2),
                (21, 16, 15, 16, 0, 0, 0, 16), (32, 12, 17, 10, 0, 0, 0, 4 | 8192),
            ):
                yield src, fmt, sw, sh, si, di, 64, split, 0, dw, dh, flags


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        original, checked = Path(tmp) / "stock", Path(tmp) / "vive"
        probe(args.stock.resolve(), original, args.cc, None, source=HERE / "probe.c")
        probe(args.vive.resolve(), checked, args.cc, args.link.resolve(), source=HERE / "probe.c")
        count = compare(original, checked)
        public = [Path(tmp) / name for name in ("stock-public", "vive-public")]
        probe(args.stock.resolve(), public[0], args.cc, None)
        probe(args.vive.resolve(), public[1], args.cc, args.link.resolve())
        print(json.dumps(dict(run(*public, public_cases, backed=True), callback_rows=count), indent=2))
