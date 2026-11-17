"""Compare multichannel delay samples, frame clocks and runtime commands in two registered FFmpegs."""
import argparse
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from y4m_build import ffmpeg_link


FORMATS = {"u8": (1, "u8p"), "s16le": (2, "s16p"), "s32le": (4, "s32p"),
           "f32le": (4, "fltp"), "f64le": (8, "dblp")}


def render(exe, fmt, channels, graph, output, data):
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_threads", "1",
                           "-f", fmt, "-ar", "8000", "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_" + fmt, "-f", output, "pipe:1"],
                          input=data, capture_output=True)


def delayed_pcm(data, fmt, channels, delays):
    width, _ = FORMATS[fmt]
    frame_width = channels * width
    size = len(data) // frame_width
    silence = b"\x80" if fmt == "u8" else bytes(width)
    out = bytearray()
    for n in range(size + max(delays)):
        for ch, lag in enumerate(delays):
            pos = n - lag
            if 0 <= pos < size:
                offset = pos * frame_width + ch * width
                out.extend(data[offset:offset + width])
            else:
                out.extend(silence)
    return bytes(out)


def check(stock, vive):
    comparisons = frames = rejected = 0
    for fmt, (width, planar) in FORMATS.items():
        # The onset and drain contain long silent blocks, unequal delays,
        # omitted trailing channels and unsigned-PCM's distinct zero point.
        for channels, chunk, delay, expected in [
            (1, 17, "adelay", [0]),
            (1, 41, "adelay=2051S", [2051]),
            (2, 13, "adelay=1.75|3S", [14, 3]),
            (10, 7, "adelay=0S|11S|3S:all=1", [0, 11] + [3] * 8),
            (4, 23, "adelay=2S|4S", [2, 4, 0, 0]),
            (2, 11, "adelay=3S|17S:enable='not(between(n,2,4))'", None),
            (2, 8, "asendcmd=c='0.002 adelay@x delays 21S|7S;0.006 adelay@x delays 4S|0S',"
                   "adelay@x=0S|3S", None),
        ]:
            data = random.Random(173 + width).randbytes(97 * channels * width)
            graph = f"aformat=sample_fmts={planar},asetnsamples=n={chunk}:p=0,{delay}"
            for output in (fmt, "framecrc"):
                baseline, selected = (render(exe, fmt, channels, graph, output, data)
                                      for exe in (stock, vive))
                for result in (baseline, selected):
                    if result.returncode:
                        raise RuntimeError(f"{fmt}, {graph}: {result.stderr.decode()}")
                if selected.stdout != baseline.stdout:
                    raise ValueError(f"{fmt}, {graph}, {output}: different output")
                if output == "framecrc":
                    rows = [line for line in baseline.stdout.splitlines() if line.startswith(b"0,")]
                    if not rows:
                        raise ValueError(f"{fmt}, {graph}: no frame records")
                    frames += len(rows)
                elif expected is not None:
                    if baseline.stdout != delayed_pcm(data, fmt, channels, expected):
                        raise ValueError(f"{fmt}, {graph}: wrong sample positions or padding")
                elif "asendcmd" in delay:
                    if baseline.stdout == delayed_pcm(data, fmt, channels, [0, 3]):
                        raise ValueError("neither command changed the delay")
                comparisons += 1
    for bad in ("-3S", "not-a-number"):
        runs = [render(exe, "s16le", 1, f"adelay={bad}", "s16le", bytes(16))
                for exe in (stock, vive)]
        if any(run.returncode == 0 or run.stdout for run in runs) or runs[0].returncode != runs[1].returncode:
            raise ValueError(f"adelay={bad}: expected matching format refusal")
        rejected += 1
    print(f"{comparisons} identical PCM/FRAMECRC streams, {frames} frame records, {rejected} configuration refusals")


def rounding(stock, vive):
    outputs = []
    with tempfile.TemporaryDirectory() as temp:
        for exe in (stock, vive):
            build = exe.resolve().parent
            probe = Path(temp) / "delay-rounding"
            link = ffmpeg_link(build)
            link[link.index("ffmpeg_g")] = str(probe)
            args = [arg for arg in link[1:] if not (arg.startswith("fftools/") and arg.endswith(".o"))]
            subprocess.run([link[0], "-I", build, "-I", build / "src", HERE / "check_rounding.c", *args],
                           cwd=build, check=True)
            outputs.append(subprocess.check_output([probe], text=True).splitlines())
    if outputs[0] != outputs[1]:
        raise ValueError(f"fractional delay differs between stock {outputs[0]} and Vive {outputs[1]}")
    print("Fractional delay in samples (nearest, downward, upward, toward zero):", ", ".join(outputs[0]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("--rounding", action="store_true",
                        help="link against both FFmpeg build trees and exercise four rounding modes")
    args = parser.parse_args()
    check(args.stock, args.vive)
    if args.rounding:
        rounding(args.stock, args.vive)
