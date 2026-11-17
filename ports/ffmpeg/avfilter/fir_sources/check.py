"""Compare registered FIR source PCM and frame records against FFmpeg 8.1.1."""
import argparse
from pathlib import Path
import struct
import subprocess


def render(exe, source, fmt="f32le", *, autoconvert=True):
    return subprocess.run([exe, "-nostdin", "-v", "error", "-filter_complex_threads", "1",
                           *([] if autoconvert else ["-noauto_conversion_filters"]),
                           "-filter_complex", source + "[out]", "-map", "[out]", "-c:a", "pcm_f32le",
                           "-f", fmt, "pipe:1"], capture_output=True)


def compare(stock, selected, source, frames):
    pcm = b""
    for fmt in ("f32le", "framecrc"):
        a, b = (render(exe, source, fmt) for exe in (stock, selected))
        for result in (a, b):
            if result.returncode:
                raise RuntimeError(f"{source}: exit {result.returncode}, {result.stderr.decode()}")
        if a.stdout != b.stdout:
            offset = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                          min(len(a.stdout), len(b.stdout)))
            raise ValueError(f"{source}, {fmt}: mismatch at {offset}, "
                             f"{a.stdout[offset:offset+8].hex()} vs {b.stdout[offset:offset+8].hex()}")
        if fmt == "f32le":
            pcm = a.stdout
        elif sum(line.startswith(b"0,") for line in a.stdout.splitlines()) != frames:
            raise ValueError(f"{source}: expected {frames} frame records")
    return pcm


def check(stock, selected):
    cases = (("0", 0, "stereo", 2, 1024), ("0.125", 0, "mono", 1, 1),
             ("2.75", 0, "stereo", 2, 3), ("2", 13, "5.1", 6, 4),
             ("0.333333333333", 36, "mono", 1, 7), ("32767", 33, "7.1.2", 10, 16),
             ("1.e-41", 19, "stereo", 2, 5))
    records = 0
    for delay, taps, layout, channels, size in cases:
        source = f"afdelaysrc=d={delay}:t={taps}:n={size}:c={layout}:r=11025"
        count = taps or int(float(delay) * 8 + 1)
        nframes = (count + size - 1) // size
        pcm = compare(stock, selected, source, nframes)
        if len(pcm) != count * channels * 4:
            raise ValueError(f"{source}: unexpected impulse size")
        if float(delay) == 0 and pcm != struct.pack("<f", 1.0) * channels:
            raise ValueError("zero-delay impulse must have unity gain")
        records += nframes
    for source, convert in (("afdelaysrc=d=-1", True), ("afdelaysrc=t=32769", True),
                            ("afdelaysrc=c=mono", False)):
        a, b = (render(exe, source, autoconvert=convert) for exe in (stock, selected))
        if not a.returncode or a.returncode != b.returncode or a.stdout != b.stdout:
            raise ValueError(f"{source}: refusal differs")
    print(f"{len(cases) * 2} equal PCM/FRAMECRC outputs, {records} matching frames, 3 refusals")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("stock", type=Path)
    args.add_argument("selected", type=Path)
    options = args.parse_args()
    check(options.stock, options.selected)
