"""Compare all afireqsrc presets, interpolation/phase modes, and public refusals."""
import argparse
from pathlib import Path

from avfilter.fir_design_source.check import equal_output
from avfilter.signal_sources.check import render

PRESETS = ("flat", "acoustic", "bass", "beats", "classic", "clear", "deep bass", "dubstep",
           "electronic", "hardstyle", "hip-hop", "jazz", "metal", "movie", "pop", "r&b",
           "rock", "vocal booster")


def cases():
    yield "afireqsrc", 4096, 1024
    for preset in PRESETS:
        for interp in ("linear", "cubic"):
            for phase in ("min", "linear"):
                yield f"afireqsrc=p={preset}:i={interp}:h={phase}:t=64:n=13:r=44100", 64, 13
    for interp in ("linear", "cubic"):
        for phase in ("min", "linear"):
            yield (f"afireqsrc=preset=custom:bands=25|1000|2000|24000:gains=-4|-6.75|3|1.03:"
                   f"interp={interp}:phase={phase}:taps=37:nb_samples=7:sample_rate=8000"), 37, 7
            yield (f"afireqsrc=p=custom:b=0|400|400|800|1600|3200|24000:g=0|0|7|-9|-5|4|0:"
                   f"i={interp}:h={phase}:t=128:n=128:r=3200"), 128, 128
    yield "afireqsrc=p=custom:b=0|1:g=-170|-200:t=16:n=1:r=1", 16, 1
    yield "afireqsrc=p=custom:b=1k|2k|44k:g=3dB|-4|7:t=33:n=36:r=2147483647", 33, 36
    yield "afireqsrc=p=custom:b=2400|500|12000:g=1|3|-6:h=linear:i=cubic:t=23:n=4", 23, 4
    yield "afireqsrc=p=5:b=9:g=-700:h=min:t=55:n=15", 55, 15
    yield "afireqsrc=p=custom:b=0 1:g=nan 4:i=cubic:h=min:t=37:n=11", 37, 11
    yield "afireqsrc=p=custom:b=-400 400 -1:g=2 5 3:i=linear:h=linear:t=37:n=11", 37, 11
    yield "afireqsrc=p=rock:i=cubic:h=linear:t=32768:n=7777", 32768, 7777


def check(stock, candidate):
    frames = samples = outputs = 0
    for graph, taps, frame_size in cases():
        frames += equal_output(stock, candidate, graph, "f32le", taps, frame_size)
        samples += taps
        outputs += 1
    invalid = (
        ("afireqsrc=p=custom:b=0 1:g=2", b"Number of bands and gains"),
        ("afireqsrc=p=custom:b=0:g=2", b"Number of bands and gains"),
        ("afireqsrc=p=custom:b=1:g=1 2:t=65535", b"Number of bands and gains"),
        ("afireqsrc=t=15", b"out of range"),
        ("afireqsrc=t=65536", b"out of range"),
        ("afireqsrc=r=0", b"out of range"),
        ("afireqsrc=n=0", b"out of range"),
        ("afireqsrc=p=18", b"out of range"),
        ("afireqsrc=i=unknown", b'Unable to parse "i" option value'),
        ("afireqsrc=h=2", b"out of range"),
    )
    for graph, error in invalid:
        a, b = (render(exe, graph, "f32le", None) for exe in (stock, candidate))
        if (not a.returncode or b.returncode != a.returncode or a.stdout != b.stdout
                or any(error not in run.stderr for run in (a, b))):
            raise ValueError(f"{graph}: {a.stderr!r} / {b.stderr!r}")
    a, b = (render(exe, "afireqsrc=t=16", "s16le", None, autoconvert=False)
            for exe in (stock, candidate))
    if not a.returncode or b.returncode != a.returncode or a.stdout != b.stdout:
        raise ValueError("unexpected result for an incompatible negotiated format")
    print(f"{outputs} matching f32 PCM outputs ({samples} samples), "
          f"{outputs} FRAMECRC outputs ({frames} frames), and {len(invalid) + 1} refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
