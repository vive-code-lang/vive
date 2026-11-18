"""Compare FFmpeg's registered Bauer filter to original libbs2b 3.1.0."""
import argparse
from pathlib import Path
from random import Random
from struct import pack, unpack
import subprocess


FORMATS = {"u8": ("u8", "B"), "s16": ("s16le", "h"), "s32": ("s32le", "i"),
           "f32": ("f32le", "f"), "f64": ("f64le", "d")}


def pcm(fmt, count=179, *, exceptional=False):
    rng = Random(735)
    _, scalar = FORMATS[fmt]
    out = bytearray()
    for n in range(count):
        for c in range(2):
            if scalar in "fd":
                values = (0., -0., .125, -.75, 1., -1., 2.75, -3.5)
                value = values[(n + c) % len(values)] if n < 19 else rng.random() * 4 - 2
            else:
                lo, hi = {"B": (0,255), "h": (-32768,32767), "i": (-2147483648,2147483647)}[scalar]
                edges = (lo, hi, 0, max(0, lo + 1), hi - 1)
                value = edges[(n + c) % len(edges)] if n < 14 else rng.randint(lo,hi)
            out.extend(pack("<" + scalar, value))
    if exceptional:
        bits = ((1, 0x80000000, 0x7f800000, 0xff800000, 0x7fc00017, 0x7f800017) if scalar == "f"
                else (1, 1<<63, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000017, 0x7ff0000000000017))
        payload = pack("<6" + ("I" if scalar == "f" else "Q"), *bits)
        out[-len(payload):] = payload
    return bytes(out)


def render(exe, fmt, data, profile, rate, frame, dest, shared, channels=2):
    raw, _ = FORMATS[fmt]
    stem = f"asetnsamples=n={frame}:p=0"
    effect = "bs2b=" + profile
    graph = (["-filter_complex", f"[0:a]{stem},asplit[main][keep];[main]{effect}[out];[keep]anullsink", "-map", "[out]"]
             if shared else ["-af", f"{stem},{effect}"])
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_threads", "1",
                           "-filter_complex_threads", "1", "-noauto_conversion_filters",
                           "-f", raw, "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           *graph, "-c:a", "pcm_" + raw, "-f", dest, "pipe:1"],
                          input=data, capture_output=True)


def check_nan_payloads(stock, selected):
    # The original C can forward either operand when a sum has two NaNs.
    # Clang changes its choice with vectorization, inlining and target.
    for fmt, code, inf, quiet in (
        ("f32", "I", 0x7f800000, 1 << 22),
        ("f64", "Q", 0x7ff0000000000000, 1 << 51),
    ):
        raw = FORMATS[fmt][0]
        for left, right in ((inf | quiet | 23, inf | 3), (inf | 7, inf | quiet | 13)):
            tail = pack("<2" + code, left, right)
            data = pcm(fmt, 61) + tail
            results = [render(exe, fmt, data, "profile=jmeier", 96000, 17, raw, False)
                       for exe in (stock, selected)]
            if any(r.returncode or len(r.stdout) != len(data) for r in results):
                raise ValueError(f"{fmt}: truncated output for two NaN inputs")
            a, b = (r.stdout for r in results)
            if a[:-len(tail)] != b[:-len(tail)]:
                raise ValueError(f"{fmt}: finite prefix differs before two NaN inputs")
            choices = {left | quiet, right | quiet}
            for output in (a, b):
                if any(x not in choices for x in unpack("<2" + code, output[-len(tail):])):
                    raise ValueError(f"{fmt}: output did not retain and quiet an input NaN")


def check(stock, selected):
    comparisons = frames = refused = 0
    for fmt, (raw, _) in FORMATS.items():
        for profile, rate, size, shared in (
            ("profile=default", 44100, 1, False),
            ("profile=cmoy", 48000, 17, True),
            ("profile=jmeier", 96000, 32, False),
            ("profile=cmoy:fcut=300:feed=10", 2000, 65, True),
            ("profile=jmeier:fcut=2000:feed=150", 384000, 23, False),
            ("profile=cmoy:fcut=100:feed=25", 11025, 7, False),
            ("profile=0:fcut=719:feed=3", 8000, 31, True),
        ):
            data = pcm(fmt, exceptional=fmt.startswith("f") and profile == "profile=jmeier")
            for dest in (raw, "framecrc"):
                a, b = (render(exe, fmt, data, profile, rate, size, dest, shared)
                        for exe in (stock, selected))
                for r in (a, b):
                    if r.returncode:
                        raise ValueError(f"{fmt} {profile} {rate}: {r.stderr.decode()}")
                if a.stdout != b.stdout:
                    offset = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                                  min(len(a.stdout), len(b.stdout)))
                    raise ValueError(f"{fmt} {profile} {rate} {dest}: byte {offset}")
                if dest == "framecrc":
                    n = sum(line.startswith(b"0,") for line in b.stdout.splitlines())
                    if n != (179 + size - 1) // size:
                        raise ValueError(f"{profile}: frame count {n}")
                    frames += n
                elif len(b.stdout) != len(data) or b.stdout == data:
                    raise ValueError(f"{profile}: unfiltered or incomplete stream")
                comparisons += 1
    for rate, profile, channels in ((1999, "profile=default", 2), (384001, "profile=default", 2),
                                     (44100, "fcut=2001", 2), (48000, "profile=cmoy", 1)):
        a, b = (render(exe, "s16", pcm("s16"), profile, rate, 17, "s16le", False, channels)
                for exe in (stock, selected))
        if a.returncode == 0 or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"unexpected refusal for {rate} Hz, {profile}, {channels} channels")
        refused += 1
    check_nan_payloads(stock, selected)
    print(f"{comparisons} identical PCM/FRAMECRC outputs, {frames} frame records, "
          f"{refused} refusals, 4 dual-NaN inputs checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    check(args.stock, args.selected)
