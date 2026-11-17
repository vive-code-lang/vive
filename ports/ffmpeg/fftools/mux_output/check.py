"""Compare size-limited muxing to seekable files and pipes, and copied audio packet clocks."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from encode.check import video


def check(stock, candidate):
    frame_bytes = 32 * 24 * 3 // 2
    common = ["-nostdin", "-hide_banner", "-nostats", "-loglevel", "info", "-y", "-bitexact"]
    packet_stats = ["-stats_mux_pre", "packets.txt", "-stats_mux_pre_fmt", "{n} {pts} {dts} {size} {tb}"]
    with tempfile.TemporaryDirectory(prefix="ffmpeg-mux-output-") as folder:
        out = Path(folder)
        (out / "in.y4m").write_bytes(video(6))
        pcm = bytes((n * 13 + (n >> 8)) & 255 for n in range(24000))
        subprocess.run([stock, *common, "-f", "s16le", "-ar", "12000", "-ac", "1", "-i", "pipe:0",
                        "-c:a", "copy", "-fflags", "+bitexact", "sound.mkv"], input=pcm, cwd=out,
                       check=True, capture_output=True)
        cases = []
        for dest in ("out.raw", "pipe:1"):
            for size, frames in [(0, 0), (1, 1), (frame_bytes, 1), (frame_bytes+1, 2), (60000, 6)]:
                cmd = ["-i", "in.y4m", "-threads:v", "1", "-c:v", "rawvideo", *packet_stats,
                       "-fs", str(size), "-f", "rawvideo", dest]
                cases.append((f"{dest}-limit-{size}", cmd, dest, frames * frame_bytes))
        for fmt in ("s16le", "wav", "nut"):
            cases.append(("audio-" + fmt, ["-i", "sound.mkv", "-c:a", "copy", *packet_stats,
                          "-fflags", "+bitexact", "-f", fmt, "pipe:1"], "pipe:1",
                          len(pcm) if fmt == "s16le" else None))
        receipts = []
        for name, cmd, dest, expected in cases:
            profiles = []
            for exe in (stock, candidate):
                stats = out / "packets.txt"
                stats.unlink(missing_ok=True)
                run = subprocess.run([exe, *common, *cmd], cwd=out, capture_output=True)
                if run.returncode:
                    raise RuntimeError((name, run.returncode, run.stderr.decode(errors="replace")))
                summary = [line.split(b"] ", 1)[-1] for line in run.stderr.splitlines() if b"muxing overhead:" in line]
                data = run.stdout if dest == "pipe:1" else (out / dest).read_bytes()
                profiles.append((data, stats.read_bytes() if stats.exists() else b"", summary))
            stock_run, checked_run = profiles
            if stock_run != checked_run or (expected is not None and len(stock_run[0]) != expected):
                raise AssertionError((name, [(len(data), record, summary) for data, record, summary in profiles], expected))
            receipts.append(dict(case=name, bytes=len(checked_run[0]), packets=len(checked_run[1].splitlines())))
        return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.candidate.resolve()), indent=2))
