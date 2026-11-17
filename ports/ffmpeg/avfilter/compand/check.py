"""Compare registered single-band companding, delayed frames and public option failures."""
from pathlib import Path
import argparse
import math
import struct
import subprocess

from avfilter.linked_tests import compare_linked_output


def signal(channels, length):
    data = bytearray()
    for i in range(length):
        for ch in range(channels):
            gain = (0, .0002, .031, .42, 1.7)[(i // 17 + ch) % 5]
            sample = gain * (math.sin(i * .077 + ch) + .3 * math.cos(i * .217 + 2 * ch))
            data += struct.pack("<d", sample)
    return bytes(data)


def render(exe, data, rate, channels, graph, target):
    return subprocess.run([exe, "-nostdin", "-v", "error", "-copyts", "-filter_threads", "1",
                           "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-enc_time_base", "filter", "-f", target, "pipe:1"],
                          input=data, capture_output=True)


def equal(stock, candidate, data, rate, channels, graph, fmt):
    results = [render(exe, data, rate, channels, graph, fmt) for exe in (stock, candidate)]
    for run in results:
        if run.returncode:
            raise RuntimeError(f"{graph}: {run.stderr.decode()}")
    wanted, got = (run.stdout for run in results)
    if wanted != got:
        bad = next((i for i, (a, b) in enumerate(zip(wanted, got)) if a != b), min(len(wanted), len(got)))
        n = bad & ~7
        raise ValueError(f"{graph}, {rate} Hz, {channels} ch, {fmt}, byte {bad}: "
                         f"{wanted[n:n+8].hex()} vs {got[n:n+8].hex()}")
    return got


def check(stock, candidate):
    comparisons = frames = 0
    for rate, channels, length, frame, options in (
        (44100, 2, 1157, 47, ""),
        (8000, 1, 851, 19, "attacks=0:decays=0:points=-60/-100|-45/-65|-30/-30|-15/-15|0/0:soft-knee=6"),
        (32000, 3, 763, 73, "attacks=.035|.001:decays=.015|.08:gain=3:volume=-35"),
        (48000, 6, 2809, 71, "delay=.021:soft-knee=3:gain=-4:volume=-48"),
        (8000, 2, 33, 5, "delay=.125:attacks=.001:decays=.025"),
        (48000, 1, 11671, 1031, "delay=.07:gain=6:points=-80/-80|-50/-40|-30/-30|-10/-20|0/-12"),
        (96000, 2, 779, 29, "attacks=.05|.1|.2:decays=.1|.2|.3:points=-55/-60|-25/-30|0/-3"),
        (44100, 3, 633, 29, "attacks=.025junk|.01:decays=.1|.2:points=-40/-32junk|0/-1"),
        (32000, 2, 501, 101, "attacks=bad:decays=bad"),
    ):
        data = signal(channels, length)
        graph = f"asetnsamples=n={frame}:p=0,asetpts=PTS+83,compand" + ("=" + options if options else "")
        for target in ("f64le", "framecrc"):
            out = equal(stock, candidate, data, rate, channels, graph, target)
            if target == "f64le" and len(out) != len(data):
                raise ValueError(f"wrong total sample count for {graph}")
            if target == "framecrc":
                frames += sum(row.startswith(b"0,") for row in out.splitlines())
            comparisons += 1
    data = signal(2, 1373)
    for delay in ("0", ".0025"):
        flat = "attacks=0:decays=0:points=-100/-100|-50/-50|0/0:soft-knee=.01:delay=" + delay
        graph = "asetnsamples=n=37:p=0,asettb=1/90000,asetpts=PTS+107,compand=" + flat
        out = equal(stock, candidate, data, 48000, 2, graph, "f64le")
        if out != data:
            raise ValueError("a unit-gain transfer must reproduce the samples exactly")
        frames += sum(row.startswith(b"0,") for row in equal(stock, candidate, data, 48000, 2, graph, "framecrc").splitlines())
        comparisons += 2
    mixed = bytearray(data)
    for i, bits in enumerate((0x7ff0000000000021, 0xfff8000000000038,
                              0x7ff0000000000000, 0xfff0000000000000)):
        struct.pack_into("<Q", mixed, (31 + i * 53) * 8, bits)
    for delay in ("0", ".003"):
        graph = "asetnsamples=n=41:p=0,compand=attacks=.002:decays=.013:soft-knee=2.17:delay=" + delay
        equal(stock, candidate, mixed, 44100, 2, graph, "f64le")
        comparisons += 1
    errors = (
        ("points=-20/-7|abc", "Invalid and/or missing"),
        ("points=0/0|-20/-7", "must be increasing"),
        ("points=-20/-8||0/0", "Invalid and/or missing"),
        ("attacks=.01|.02:decays=.3", "differs from number of decays"),
        ("attacks=-.1:decays=.4", "Invalid argument"),
        ("gain=-901", "range"),
    )
    for setting, diagnostic in errors:
        a, b = (render(exe, data, 48000, 2, "compand=" + setting, "f64le") for exe in (stock, candidate))
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout or any(
                diagnostic.encode() not in result.stderr for result in (a,b)):
            raise ValueError(f"refusal differs for {setting}: {a.stderr.decode()} / {b.stderr.decode()}")
    compare_linked_output(stock, candidate, Path(__file__).with_name("single_rounding.c"), 4 * 521 * 8)
    print(f"compand: {comparisons} equal PCM/framecrc outputs, {frames} timing records, "
          f"{len(errors)} matching refusals and four held-frame rounding modes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
