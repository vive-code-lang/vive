"""Compare registered audio/video clip reversal with stock FFmpeg and reversed source bytes."""
from pathlib import Path
import argparse
import struct
import subprocess
import tempfile

from avfilter.linked_tests import linked_tests


def observe(stock, candidate, args, data, expected):
    for dest, sink in (("raw", args["raw"]), ("framecrc", "framecrc")):
        runs = [subprocess.run([exe, "-nostdin", "-v", "error", "-copyts", "-filter_threads", "1",
                                *args["command"], "-enc_time_base", "filter", "-threads", "1",
                                "-f", sink, "pipe:1"], input=data, capture_output=True)
                for exe in (stock, candidate)]
        for run in runs:
            if run.returncode:
                raise ValueError(f"{args}: {run.stderr.decode()}")
        if runs[0].stdout != runs[1].stdout:
            raise ValueError(f"{args}: different {dest} output")
        if dest == "raw":
            if runs[1].stdout != expected:
                raise ValueError(f"{args}: incorrect samples or frame order")
        else:
            return len([line for line in runs[1].stdout.splitlines() if line.startswith(b"0,")])


def check(stock, candidate):
    runs = records = 0
    for layout, channels, count, size, formats in (
        ("stereo", 2, 37, 8, ("u8p", "u8", "s16p", "s16", "s32p", "s32", "s64p", "s64",
                               "fltp", "flt", "dblp", "dbl")),
        ("2.1", 3, 18, 4, ("u8", "s16")),
        ("hexadecagonal", 16, 17, 6, ("s16p", "dbl")),
        ("mono", 1, 323, 1, ("s16",)),
        ("mono", 1, 1, 1, ("s16",)),
    ):
        frames = [b"".join(struct.pack("<h", 256 * (((i * 7 + c * 13) % 113) - 56))
                           for c in range(channels)) for i in range(count)]
        for fmt in formats:
            graph = f"aformat=sample_fmts={fmt},asetnsamples=n={size}:p=0,asetpts=PTS*2+31,areverse"
            args = ["-f", "s16le", "-ch_layout", layout, "-ar", "48000", "-i", "pipe:0",
                    "-af", graph, "-c:a", "pcm_s16le"]
            observed = observe(stock, candidate, {"command": args, "raw": "s16le"},
                               b"".join(frames), b"".join(reversed(frames)))
            if observed != (count + size - 1) // size:
                raise ValueError(f"{fmt}: observed {observed} audio frames")
            records += observed
            runs += 2
    for count in (1, 8, 313):
        frames = [bytes((i * 7 + n * 13) % 256 for n in range(18)) for i in range(count)]
        args = ["-f", "rawvideo", "-pixel_format", "rgb24", "-video_size", "3x2",
                "-framerate", "25", "-i", "pipe:0", "-vf", "setpts=N*N+3,reverse",
                "-fps_mode", "passthrough", "-c:v", "rawvideo"]
        observed = observe(stock, candidate, {"command": args, "raw": "rawvideo"},
                           b"".join(frames), b"".join(reversed(frames)))
        if observed != count:
            raise ValueError(f"observed {observed} of {count} video frames")
        records += observed
        runs += 2
    print(f"reverse/areverse: {runs} equal raw/FRAMECRC outputs, {records} frame timing records")
    source = Path(__file__).with_name("queue_failure.c").resolve()
    with tempfile.TemporaryDirectory() as out:
        for exe in (stock, candidate):
            test, = linked_tests(exe.resolve().parent, Path(out), [source])
            result = subprocess.run([test])
            if exe == stock and result.returncode == 2:
                print("Stock filter required caller cleanup on queue growth failure (exit 2)")
            else:
                result.check_returncode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
