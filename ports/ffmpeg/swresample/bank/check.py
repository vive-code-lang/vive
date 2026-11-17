"""Compare registered resampler banks and cached clocks from two FFmpeg builds."""
import argparse
import itertools
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def executable(build, source, port, work, cc, providers=()):
    exe = work / ("surface" if port else "stock")
    flags = ["-O2", "-I", build, "-I", source]
    libraries = [build / "libswresample/libswresample.a", build / "libavutil/libavutil.a"]
    if port:
        libraries.extend([port, *providers])
    if sys.platform == "darwin":
        libraries.extend(["-framework", "CoreFoundation", "-framework", "CoreVideo",
                          "-framework", "CoreMedia", "-framework", "VideoToolbox",
                          "-framework", "Security"])
    subprocess.run([cc, *flags, HERE / "check.c", *libraries, "-lm", "-lpthread", "-o", exe], check=True)
    return exe


def compare(stock, surface):
    # Includes single-tap/phase, odd exact and mirrored even banks, padding,
    # compensation expansion, non-unit cutoff, and a phase-limited exact rate.
    shapes = [
        (48000, 48000, 0, 0, 1, 1.0, 9, 0),
        (32000, 48000, 12, 5, 1, 0.0, 13, 1),
        (48000, 48000, 6, 3, 0, 1.0, 9, 0),
        (44100, 48000, 33, 6, 1, 0.0, 2, 1),
        (48000, 44100, 37, 8, 1, 0.89, 16, 1),
        (96000, 32000, 16, 4, 0, 0.8, 6.5, 1),
        (48000, 192000, 15, 6, 0, 0.97, 10, 0),
    ]
    cases = []
    for mode in range(4):
        for shape, fmt, window in itertools.product(shapes, (6, 7, 8, 9), range(3)):
            src, dst, taps, shift, exact, cutoff, beta, comp = shape
            cases.append(" ".join(map(str, (mode, src, dst, taps, shift, exact, fmt, window, cutoff, beta, comp))))
        # Pass the exact binary64 cutoff used by a compiled 0.97 literal, even
        # when strtod runs under directed rounding.
        cases.append(f"{mode} 48000 44100 18 3 0 9 0 {float.hex(0.97)} 9 0")
        cases.append(f"{mode} refusals")
    script = ("\n".join(cases) + "\n").encode()
    with tempfile.TemporaryFile() as control, tempfile.TemporaryFile() as candidate:
        ends = []
        for exe, data in ((stock, control), (surface, candidate)):
            result = subprocess.run([exe, "batch"], input=script, stdout=data, stderr=subprocess.PIPE)
            markers = [int(line[4:]) for line in result.stderr.splitlines() if line.startswith(b"end ")]
            if result.returncode or len(markers) != len(cases):
                raise RuntimeError(f"{exe} exited {result.returncode} after {len(markers)} cases: "
                                   f"{result.stderr[-300:].decode(errors='replace')}")
            data.seek(0)
            ends.append(markers)
        previous = [0, 0]
        total = refusals = 0
        for args, pair in zip(cases, zip(*ends)):
            before, after = (f.read(end - start) for f, end, start in zip((control, candidate), pair, previous))
            previous = pair
            if before != after:
                offset = next((i for i, (a, b) in enumerate(zip(before, after)) if a != b), min(len(before), len(after)))
                raise ValueError(f"bank differs at byte {offset} for {args}: "
                                 f"stock {before[offset:offset+8].hex()}, Surface {after[offset:offset+8].hex()}")
            if "refusals" in args:
                refusals += len(before)
            else:
                total += len(before)
    print(f"{len(cases)-4} resampler configurations across four rounding modes, "
          f"{total} matched coefficient, clock and FP-environment bytes, "
          f"{refusals} matched bytes across allocation refusal, retry and clock overflow")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--surface", type=Path, required=True)
    p.add_argument("--archive", type=Path, required=True, help="Surface libvive_swr.a")
    p.add_argument("--provider", type=Path, action="append", default=[],
                   help="additional checked static archive selected by libavutil or libswresample")
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        stock = executable(args.stock, args.source, None, work, args.cc)
        surface = executable(args.surface, args.source, args.archive, work, args.cc, args.provider)
        compare(stock, surface)
