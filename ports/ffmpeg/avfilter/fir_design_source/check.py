"""Compare public afirsrc PCM, frame boundaries, clock and refusal diagnostics."""
import argparse
from pathlib import Path

from avfilter.signal_sources.check import render

WINDOWS = ("rect", "hann", "hamming", "blackman", "bartlett", "welch", "flattop",
           "bharris", "bnuttall", "sine", "nuttall", "bhann", "lanczos", "gauss",
           "tukey", "dolph", "cauchy", "parzen", "poisson", "bohman", "kaiser", "hanning")


def cases():
    yield "afirsrc", 1025, 1024
    yield "afirsrc=t=9:n=1:w=rect:r=1", 9, 1
    yield "afirsrc=t=65535:n=10007:r=2147483647:w=rect", 65535, 10007
    yield ("afirsrc=taps=256:frequency=0|0.09375|0.4375|0.4375|1:"
           "magnitude=2|0.001|-1.25|3|0:phase=0|-3|1.25|-0.005|42:"
           "sample_rate=8000:nb_samples=37:win_func=blackman"), 257, 37
    for window in WINDOWS:
        graph = (f"afirsrc=t=32:w={window}:f=0 0.21 0.64 1:m=-0.71 0.019 2.8 -1.3:"
                 "p=1.75 -0.1 0.83 -2.32:r=11025:n=7")
        yield graph, 33, 7
    yield "afirsrc=t=11:f=x 1:m=0.5 1 17:p=-3 0:n=12:w=rect", 11, 12
    yield "afirsrc=t=13:f=-0 1:m=1.5 -3dB:p=0.3 1.7 18:n=13:w=hann", 13, 13
    yield "afirsrc=t=15:f=0 0 1:m=1 0.5 0:p=0 0.5 1:w=hann", 15, 1024
    yield "afirsrc=t=19:f=0 nan 0.5 1:m=1 0 0 1:p=0 2 -0.2 1:w=rect", 19, 1024
    yield "afirsrc=t=127:f=0e0|32m|250m|0.8|1:m=0.5|-3dB|1.7|1.9|0:p=0|1|2|3|4:n=23", 127, 23


def equal_output(stock, candidate, graph, fmt, expected_samples, frame_size):
    count = (expected_samples + frame_size - 1) // frame_size
    for checksums in (False, True):
        a, b = (render(exe, graph, fmt, None, checksums) for exe in (stock, candidate))
        for run in (a, b):
            if run.returncode:
                raise ValueError(f"{graph}: {run.returncode}, {run.stderr.decode()}")
        if a.stdout != b.stdout:
            offset = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                          min(len(a.stdout), len(b.stdout)))
            raise ValueError(f"{graph} FRAMECRC={checksums} byte {offset}: "
                             f"{a.stdout[offset:offset+12].hex()} != {b.stdout[offset:offset+12].hex()}")
        warning = b"must be odd length"
        if a.stderr.count(warning) != b.stderr.count(warning):
            raise ValueError(f"{graph}: odd-tap warning differs")
        if checksums:
            rows = [line.split(b",") for line in b.stdout.splitlines() if line.startswith(b"0,")]
            if (len(rows) != count or [int(row[2]) for row in rows] != list(range(0, expected_samples, frame_size))
                    or sum(int(row[3]) for row in rows) != expected_samples):
                raise ValueError(f"{graph}: invalid frame sizes or PTS")
        elif len(b.stdout) != expected_samples * 4:
            raise ValueError(f"{graph}: wrong PCM length {len(b.stdout)}")
    return count


def check(stock, candidate):
    total = samples = frames = 0
    for graph, taps, frame_size in cases():
        frames += equal_output(stock, candidate, graph, "f32le", taps, frame_size)
        samples += taps
        total += 1
    invalid = (
        ("afirsrc=f=0 0.5 1:m=1:p=0", b"Number of frequencies"),
        ("afirsrc=f=0.1 1", b"First frequency must be 0"),
        ("afirsrc=f=0 0.9", b"Last frequency must be 1"),
        ("afirsrc=f=0", b"Last frequency must be 1"),
        ("afirsrc=f=0 0.6 0.5 1:m=1 2 3 4:p=0 0 0 0", b"Frequencies must be in increasing order"),
        ("afirsrc=t=8", b"out of range"),
        ("afirsrc=t=65536", b"out of range"),
        ("afirsrc=r=0", b"out of range"),
        ("afirsrc=n=0", b"out of range"),
        ("afirsrc=w=no_window", b'Unable to parse "w" option value'),
    )
    for graph, error in invalid:
        a, b = (render(exe, graph, "f32le", None) for exe in (stock, candidate))
        if (not a.returncode or b.returncode != a.returncode or a.stdout != b.stdout
                or any(error not in run.stderr for run in (a, b))):
            raise ValueError(f"{graph}: refusal differs: {a.stderr!r} / {b.stderr!r}")
    a, b = (render(exe, "afirsrc=t=9", "s16le", None, autoconvert=False)
            for exe in (stock, candidate))
    if not a.returncode or b.returncode != a.returncode or a.stdout != b.stdout:
        raise ValueError("unexpected result for an incompatible negotiated format")
    print(f"{total} PCM outputs ({samples} f32 samples), {total} FRAMECRC outputs ({frames} frames), "
          f"and {len(invalid) + 1} option/format refusals matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
