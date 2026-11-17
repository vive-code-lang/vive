"""Compare VVC motion edges and damaged public streams with FFmpeg 8.1.1."""
from argparse import ArgumentParser
from filecmp import cmp
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def damaged_slices(data):
    starts = [(m.start(), m.end()) for m in re.finditer(b"\x00\x00\x01", data)]
    i = next(i for i, (_, p) in enumerate(starts) if ((data[p + 1] >> 3) & 31) < 12)
    start = starts[i][1]
    end = starts[i + 1][0] if i + 1 < len(starts) else len(data)
    yield "header-only", data[:start + 2]
    yield "truncated", data[:start + (end - start) // 2]
    yield "zero-payload", data[:start + 2] + bytes(end - start - 2) + data[end:]
    yield "invalid-header", data[:start + 1] + b"\x00" + data[start + 2:]


def decode(program, stream, output):
    with output.open("wb") as f:
        return subprocess.run([program, "-nostdin", "-v", "error", "-xerror", "-err_detect", "explode",
                               "-f", "vvc", "-i", stream, "-map", "0:v:0", "-fps_mode", "passthrough",
                               "-c:v", "rawvideo", "-f", "rawvideo", "-"],
                              stdout=f, stderr=subprocess.PIPE)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("samples", type=Path, help="root of the FFmpeg FATE samples")
    args = parser.parse_args()
    stock, candidate = args.stock.resolve(), args.candidate.resolve()
    subprocess.run(["make", "-f", "Makefile", "-f", Path(__file__).with_name("probe.mk").resolve(),
                    "vvc-motion-edge-probe", f"STOCK_SOURCE={(stock / 'src').resolve()}"],
                   cwd=candidate, check=True)
    subprocess.run([candidate / "vvc-motion-edge-probe"], check=True)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in ("WRAP_A_4", "SUBPIC_A_3", "RPR_A_4"):
            src = args.samples / "vvc-conformance" / (name + ".bit")
            for damage, contents in damaged_slices(src.read_bytes()):
                stream = work / f"{name}-{damage}.bit"
                stream.write_bytes(contents)
                expected, actual = work / f"{stream.stem}-stock.yuv", work / f"{stream.stem}-vive.yuv"
                a = decode(stock / "ffmpeg", stream, expected)
                b = decode(candidate / "ffmpeg", stream, actual)
                if a.returncode != b.returncode or not cmp(expected, actual, shallow=False):
                    raise SystemExit(f"{stream.name}: divergent output or exit status {a.returncode}/{b.returncode}")
                print(f"{stream.name}: matching exit {a.returncode}, {actual.stat().st_size} output bytes")
