"""Compare public timestamp formatting and the FFmpeg diagnostic fields it supplies."""
import argparse
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def debug_timestamps(stock, vive):
    args = ["-nostats", "-hide_banner", "-loglevel", "verbose", "-debug_ts", "-copyts", "-itsoffset",
            "-0.125", "-f", "s16le", "-ar", "44100", "-ac", "1", "-i", "pipe:0", "-f", "framecrc", "pipe:1"]
    values = []
    for build in (stock, vive):
        run = subprocess.run([build / "ffmpeg", *args], input=bytes(range(256)) * 64,
                             capture_output=True, check=True)
        fields = re.findall(rb"\b(?:pkt_pts_time|pkt_dts_time|duration_time|off_time|frame_pts_time):\S+", run.stderr)
        values.append((run.stdout, fields))
    if values[0] != values[1] or not any(b"." in field for field in values[0][1]):
        raise ValueError(f"registered timestamp diagnostics differ: {[len(item[1]) for item in values]}")
    print(len(values[0][1]), "timestamped FFmpeg diagnostic fields matched")


def check(stock, vive, libraries, work, cc):
    work.mkdir(parents=True, exist_ok=True)
    traces = []
    for role, build, extra in (("stock", stock, ()), ("vive", vive, libraries)):
        exe = work / (role + "-timestamp")
        subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src", HERE / "public.c",
                        build / "libavutil/libavutil.a", *extra, "-lm", "-pthread", "-o", exe], check=True)
        run = subprocess.run([exe], check=True, capture_output=True)
        traces.append((run.stdout, run.stderr))
    if traces[0] != traces[1]:
        first = next((i for i,(a,b) in enumerate(zip(traces[0][0], traces[1][0])) if a != b), None)
        raise ValueError(f"timestamp public trace differs at byte {first}")
    print(traces[0][1].decode().strip(), len(traces[0][0]), "bytes matched")
    debug_timestamps(stock, vive)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "work"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    check(args.stock, args.vive, args.library, args.work, args.cc)
