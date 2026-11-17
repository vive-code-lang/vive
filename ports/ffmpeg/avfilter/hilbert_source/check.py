"""Compare every registered Hilbert window against FFmpeg 8.1.1."""
import argparse
from pathlib import Path
from avfilter.fir_sources.check import compare, render

WINDOWS = ("rect", "bartlett", "hann", "hanning", "hamming", "blackman", "welch", "flattop",
           "bharris", "bnuttall", "bhann", "sine", "nuttall", "lanczos", "gauss", "tukey",
           "dolph", "cauchy", "parzen", "poisson", "bohman", "kaiser")


def check(stock, selected):
    records = pairs = 0
    cases = [(f"hilbert=t=31:w={name}:n=7:r=11025", 31, 7) for name in WINDOWS]
    cases += [("hilbert", 22051, 1024), ("hilbert=t=11:w=14:n=1", 11, 1),
              ("hilbert=t=13:w=parzen:n=4", 13, 4), ("hilbert=t=257:w=15:n=32", 257, 32),
              ("hilbert=t=8193:w=6:n=700", 8193, 700)]
    for source, taps, size in cases:
        frames = (taps + size - 1) // size
        pcm = compare(stock, selected, source, frames)
        if len(pcm) != taps * 4 or pcm[(taps // 2) * 4:(taps // 2 + 1) * 4] != bytes(4):
            raise ValueError(f"{source}: unexpected impulse extent or center")
        records += frames
        pairs += 2
    for source, convert in (("hilbert=t=12", True), ("hilbert=t=31:w=21", True),
                            ("hilbert=t=31,aformat=sample_fmts=s16", False)):
        a, b = (render(exe, source, autoconvert=convert) for exe in (stock, selected))
        if not a.returncode or b.returncode != a.returncode or b.stdout != a.stdout:
            raise ValueError(f"{source}: refusal differs")
    print(f"{pairs} equal PCM/FRAMECRC outputs, {records} matching frames, 3 refusals")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("stock", type=Path)
    args.add_argument("selected", type=Path)
    options = args.parse_args()
    check(options.stock, options.selected)
