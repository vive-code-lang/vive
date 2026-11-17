"""Compare registered de-essing at different rates, output modes and frame boundaries."""
from pathlib import Path
import argparse
import math
import random
import struct
import subprocess
from avfilter.linked_tests import compare_linked_output


def signal(channels, size, unusual=False):
    data = bytearray()
    for i in range(size):
        for ch in range(channels):
            if unusual and i >= size - 7:
                bits = (0, 1 << 63, 1, 0x7ff0000000000000, 0xfff0000000000000,
                        0x7ff8000000000017, 0xfff0000000000019)[(i + ch) % 7]
                data += struct.pack("<Q", bits)
            else:
                x = .83 * math.sin(i * .792 + ch) + .3 * math.sin(i * .032) + .7 * (-1 if (i + ch) & 1 else 1)
                data += struct.pack("<d", x)
    return bytes(data)


def render(exe, data, rate, channels, chunk, options, sink):
    graph = f"aformat=sample_fmts=dblp,asetnsamples=n={chunk}:p=0,deesser={options}"
    return subprocess.run([exe, "-nostdin", "-v", "error", "-filter_threads", "1",
                           "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-f", sink, "pipe:1"],
                          input=data, capture_output=True)


def observe(stock, candidate, data, rate, channels, chunk, options, dest):
    a, b = (render(exe, data, rate, channels, chunk, options, dest) for exe in (stock, candidate))
    for test in (a, b):
        if test.returncode:
            raise ValueError(test.stderr.decode())
    if a.stdout != b.stdout:
        off = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y), None)
        raise ValueError(f"{rate}/{channels}/{chunk}, {options}, {dest}: first differing byte {off}")
    return b.stdout


def check(stock, candidate):
    samples = 259
    outputs = frames = 0
    for rate, channels, chunk, settings in (
        (8000, 1, 1, "i=0.73:m=0.23:f=0.47"),
        (44100, 2, 16, "i=0.73:m=0.23:f=0.47"),
        (96000, 10, 31, "i=1:m=0:f=1"),
        (48000, 2, 43, "i=0:m=1:f=0"),
    ):
        data = signal(channels, samples, unusual=True)
        for mode in ("i", "o", "e"):
            options = f"{settings}:s={mode}"
            wire = observe(stock, candidate, data, rate, channels, chunk, options, "f64le")
            if len(wire) != len(data) or (mode == "i" and wire != data):
                raise ValueError(f"{options}: bad output shape/input passthrough")
            crc = observe(stock, candidate, data, rate, channels, chunk, options, "framecrc")
            rows = [r for r in crc.splitlines() if r.startswith(b"0,")]
            if len(rows) != (samples + chunk - 1) // chunk:
                raise ValueError(f"{options}: wrong frame count")
            outputs += 2
            frames += len(rows)
    # Bypass preserves filter history and resumes the continuously filtered
    # result. ESS emits the removed signal, including zero on a bypassed frame.
    data = signal(2, samples)
    args = (stock, candidate, data, 48000, 2, 17)
    options = "i=0.8:m=0.21:f=0.6"
    normal = observe(*args, options + ":s=o", "f64le")
    mask = ":enable='not(between(n,2,5))'"
    passthrough = observe(*args, options + ":s=o" + mask, "f64le")
    ess = observe(*args, options + ":s=e" + mask, "f64le")
    lo, hi = 2 * 17 * 16, 6 * 17 * 16
    if passthrough != normal[:lo] + data[lo:hi] + normal[hi:]:
        raise ValueError("disabled frames lost filter history")
    original = struct.unpack("<" + str(samples * 2) + "d", data)
    filtered = struct.unpack("<" + str(samples * 2) + "d", passthrough)
    if ess != b"".join(struct.pack("<d", a - b) for a, b in zip(original, filtered)):
        raise ValueError("ESS mode did not emit the removed component")
    # A nonfinite input can meet an older NaN in either retained IIR bank.
    # Its sign and payload are observable in float PCM.
    rng = random.Random(5813)
    mixed = bytearray()
    for n in range(193):
        for ch in range(3):
            kind = rng.randrange(47)
            if 1 <= kind <= 4:
                bits = 0x7ff0000000000000 | ((n + ch) & 1) << 63
                if kind <= 3:
                    bits |= rng.getrandbits(13)
                if kind == 1:
                    bits |= 1 << 51
                mixed += struct.pack("<Q", bits)
            else:
                mixed += struct.pack("<d", math.ldexp(rng.random() - .5, rng.randint(-100, 7)))
    for mode in ("o", "e"):
        observe(stock, candidate, mixed, 32000, 3, 19, f"i=.2:m=.9:f=.75:s={mode}", "f64le")
    for opt in ("i=-1", "m=2", "f=2", "s=3"):
        a, b = (render(e, data, 48000, 2, 17, opt, "f64le") for e in (stock, candidate))
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{opt}: expected matching refusal")
    compare_linked_output(stock, candidate, Path(__file__).with_name("rounding.c"), 4 * 3 * 521 * 8)
    print(f"deesser: {outputs + 5} equal PCM/FRAMECRC outputs, {frames} frame records, "
          "12 rounding-mode planes and four matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
