"""Compare private engine trajectories in two registered FFmpeg builds."""
import argparse
import itertools
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def executable(build, link, cc, exe):
    flags = []
    for line in (build / "ffbuild/config.mak").read_text().splitlines():
        if line.startswith(("EXTRALIBS-swresample=", "EXTRALIBS-avutil=")):
            flags.extend(shlex.split(line.partition("=")[2]))
    port_flags = ["-DCHECK_UNUSED_OUTPUT", "-L" + str(link)] if link else []
    subprocess.run([cc, "-std=c11", "-O2", *port_flags, "-I", build, "-I", build / "src",
                    HERE / "check.c", build / "libswresample/libswresample.a",
                    build / "libavutil/libavutil.a", *flags, "-o", exe], check=True)
    return exe


def compare(build, cc, held_out=False):
    with tempfile.TemporaryDirectory() as temp:
        stock = executable(build / "stock", None, cc, Path(temp) / "stock")
        surface = executable(build / "vive", build / "link-vive", cc, Path(temp) / "surface")
        taps = (1, 2, 4, 6, 8, 10, 15, 18, 22, 30, 38, 48)
        cases = itertools.product(taps, (4, 8), (0, 1), range(4)) if held_out else [()]
        total = histories = 0
        for case in cases:
            args = list(map(str, case))
            expected = subprocess.check_output([stock, *args])
            actual = subprocess.check_output([surface, *args])
            if actual != expected:
                mismatch = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                                min(len(expected), len(actual)))
                raise ValueError(f"engine differs at byte {mismatch} of {len(expected)}, "
                                 f"(taps, width, linear, rounding)={case or 'standard'}")
            total += len(actual)
            histories += 1 if case else 12
    return {"three_channel_trajectories": histories, "matching_bytes": total}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--held-out", action="store_true",
                        help="compare floating FIR lengths, interpolation and all four rounding modes")
    args = parser.parse_args()
    print(compare(args.build.resolve(), args.cc, args.held_out))
