"""Compare XEVE packets, side data, drain and decoded images through FFmpeg."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# depth, maximum B frames, rate control, SEI/hash flags, frames,
# failed packet allocation (-1 for normal), dimensions, profile.
CASES = {
    "baseline": (8, 0, 0, 0, 9, -1, 64, 64, "baseline"),
    "baseline-10": (10, 0, 0, 1, 7, -1, 96, 64, "baseline"),
    "main-B": (8, 3, 0, 0, 14, -1, 96, 64, "main"),
    "main-B-10": (10, 3, 0, 1, 14, -1, 128, 80, "main"),
    "one-B": (8, 1, 0, 0, 8, -1, 64, 64, "main"),
    "one-B-keyframe-boundary": (8, 1, 0, 0, 9, -1, 64, 64, "main"),
    "seven-B": (8, 7, 0, 0, 10, -1, 64, 64, "main"),
    "ABR": (8, 0, 1, 0, 9, -1, 96, 64, "main"),
    "CRF": (8, 0, 2, 0, 9, -1, 64, 64, "main"),
    "SEI": (8, 0, 0, 3, 3, -1, 64, 64, "baseline"),
    "unknown-option": (8, 0, 0, 4, 3, -1, 64, 64, "baseline"),
    "empty-drain": (8, 0, 0, 0, 0, -1, 64, 64, "baseline"),
    "invalid-B": (8, 2, 0, 0, 3, -1, 64, 64, "main"),
    "first-allocation": (8, 0, 0, 0, 8, 0, 64, 64, "baseline"),
    "delayed-allocation": (10, 3, 0, 0, 12, 2, 96, 64, "main"),
}


def encode(tool, output, settings):
    p = subprocess.run([tool, output, *map(str, settings)], capture_output=True, check=True)
    return output.read_bytes(), p.stdout, re.sub(rb' @ 0x[\da-fA-F]+', b'', p.stderr)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("--xevd", type=Path, help="reference xevd_app for comparing decoded planes")
    args = p.parse_args()
    binaries = []
    for b in (args.stock.resolve(), args.vive.resolve()):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "evc-xeve-client"], cwd=b, check=True)
        binaries.append(b / "evc-xeve-client")
    packets = decoded = bitstream_bytes = 0
    interrupted = {}
    with tempfile.TemporaryDirectory(prefix="vive-xeve-") as temp:
        root = Path(temp)
        for name, cfg in CASES.items():
            paths = [root / (name + "-" + suffix + ".evc") for suffix in ("stock", "vive")]
            runs = [encode(tool, path, cfg) for tool, path in zip(binaries, paths)]
            if runs[0] != runs[1]:
                differences = [k for k, (a, b) in zip(("bitstream", "packet/API state", "logs"), zip(*runs)) if a != b]
                raise ValueError(f"{name}: {differences}; native lengths {tuple(len(x[0]) for x in runs)}; "
                                 f"logs {runs[0][2][:240]!r} vs {runs[1][2][:240]!r}")
            stream, report, _ = runs[0]
            count = sum(line.startswith(b"packet ") for line in report.splitlines())
            packets += count
            bitstream_bytes += len(stream)
            # Preserve terminal errors from the real encoder as well as complete frames.
            completed = b"receive -541478725\n" in report and b"open 0\n" in report
            if not completed:
                interrupted[name] = count
            if completed and cfg[4] != count:
                raise ValueError(f"{name}: expected {cfg[4]} packets, got {count}: {report[:360]!r}")
            if args.xevd and completed and count:
                planes = []
                for path in paths:
                    out = path.with_suffix(".yuv")
                    subprocess.run([args.xevd, "-i", path, "-o", out, "-m", "1", "-v", "0",
                                    "--output-bit-depth", str(cfg[0])], capture_output=True, check=True)
                    planes.append(out.read_bytes())
                expected = cfg[6] * cfg[7] * 3 // 2 * count * (2 if cfg[0] > 8 else 1)
                if planes[0] != planes[1] or len(planes[0]) != expected:
                    raise ValueError(f"{name}: decoded plane bytes {tuple(map(len, planes))}, expected {expected}")
                decoded += count
    print(f"{len(CASES)} identical encode histories, {packets} packets, {bitstream_bytes} encoded bytes, "
          f"{decoded} reference-decoded frames compared")
    print(f"Matching refused or interrupted cases (packets emitted): {interrupted}")


if __name__ == "__main__":
    main()
