"""Compare registered HEVC context initialization, frame threading and decoder reuse with FFmpeg 8.1.1."""
import argparse
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
STREAMS = (
    "hevc/flush-reuse.hevc", "hevc/paramchange_yuv420p_yuv420p10.hevc",
    "hevc/extradata-reload-multi-stsd.mov", "hevc/hdr_vivid_h265_sample.hevc",
    "hevc/hdr10_plus_h265_sample.hevc", "hevc/dv84.mov", "hevc/multiview.mov",
    "hevc/alpha.mp4", "hevc/two_first_slice.mp4", "hevc/paired_fields.hevc",
    "hevc-conformance/RPLM_A_qualcomm_4.bit", "hevc-conformance/WPP_A_ericsson_MAIN10_2.bit",
)


def decode(build, path, workers):
    # The pinned FATE target stops before the damaged tail of this file.
    # Stock frame-thread runs can produce different pixels in that tail.
    duration = ["-t", "2"] if path.name == "two_first_slice.mp4" else []
    proc = subprocess.run([build / "ffmpeg", "-v", "error", "-threads", str(workers),
                           "-thread_type", "frame", "-i", path, "-map", "0:v:0",
                           *duration, "-fps_mode", "passthrough", "-f", "framemd5", "-"], capture_output=True)
    return proc.returncode, proc.stdout, re.sub(rb" @ 0x[0-9a-fA-F]+", b"", proc.stderr)


def compare(stock, checked, samples):
    copies = []
    for build in (stock, checked):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-threads-client"],
                       cwd=build, check=True)
        copies.append(subprocess.check_output([build / "hevc-threads-client"]))
    if copies[0] != copies[1]:
        raise RuntimeError(f"frame-thread ownership differs\nstock {copies[0]!r}\nchecked {copies[1]!r}")
    print(copies[1].decode(), end="")
    cases = frames = 0
    for name in STREAMS:
        for workers in (1, 2, 4):
            expected = decode(stock, samples / name, workers)
            actual = decode(checked, samples / name, workers)
            rows = sum(line[:1].isdigit() for line in expected[1].splitlines())
            if expected != actual or expected[0] or not rows:
                raise RuntimeError(f"{name} ({workers} threads): stock {expected[0]}, checked {actual[0]}, "
                                   f"{rows} frames\nstock {expected[2]!r}\nchecked {actual[2]!r}")
            frames += rows
            cases += 1
    print(f"{cases} frame-thread command comparisons, {frames} decoded-frame records")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("samples", type=Path)
    args = parser.parse_args()
    compare(args.stock.resolve(), args.checked.resolve(), args.samples.resolve())
