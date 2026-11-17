"""Compare the registered tremolo and vibrato filters with stock FFmpeg."""
import argparse
from pathlib import Path
import random
import struct
import subprocess


def render(exe, rate, channels, graph, data, dest="f64le", split=False):
    args = [str(exe), "-hide_banner", "-v", "error", "-nostdin", "-filter_threads", "1",
            "-filter_complex_threads", "1", "-ar", str(rate), "-ac", str(channels),
            "-f", "f64le", "-i", "pipe:0"]
    if split:
        args += ["-filter_complex", f"[0:a]asplit[a][b];[a]{graph}[out];[b]anullsink", "-map", "[out]"]
    else:
        args += ["-af", graph]
    return subprocess.run([*args, "-c:a", "pcm_f64le", "-f", dest, "pipe:1"], input=data,
                          capture_output=True)


def checked(run):
    if run.returncode:
        raise RuntimeError(f"{run.args[0]} exited {run.returncode}: {run.stderr.decode()}")
    return run.stdout


def compare(stock, selected):
    pairs = records = startup_differences = refusals = 0
    for rate, channels, block, freq, depth, split, toggle in (
        (8000, 1, 1, 997, 0, False, False),
        (8000, 2, 29, 4000, .875, True, True),
        (11025, 10, 53, 137, .25, False, False),
        (44100, 2, 131, 5, 1, True, False),
    ):
        rng = random.Random(rate)
        ring = round(rate * .005 + .5)
        length = 3 * ring + 2 * block + 17
        data = b"".join(struct.pack("<d", rng.uniform(-2, 2)) for _ in range(length * channels))
        for name in ("tremolo", "vibrato"):
            enable = ":enable='not(between(n,3,4))'" if toggle else ""
            graph = f"asetnsamples=n={block}:p=0,{name}=f={freq}:d={depth}{enable}"
            # The original vibrato ring is uninitialized. After one full
            # ring of active input both binaries have identical delay history.
            primed = (ring + (2 * block if toggle else 0)) if name == "vibrato" else 0
            for dest in ("f64le", "framecrc"):
                a, b = (checked(render(exe, rate, channels, graph, data, dest, split))
                        for exe in (stock, selected))
                if dest == "f64le":
                    offset = 8 * channels * primed
                    if len(a) != len(data) or len(b) != len(data):
                        raise ValueError(f"{name}, {rate}: output sample count changed")
                    if a[offset:] != b[offset:]:
                        diff = next(i for i in range(offset, len(a)) if a[i] != b[i])
                        raise ValueError(f"{graph}, {channels}ch: sample {diff // (8*channels)} differs")
                    startup_differences += int(a[:offset] != b[:offset])
                    if name == "vibrato" and not depth:
                        expected = bytes(ring * channels * 8) + data[:-ring * channels * 8]
                        if b != expected:
                            raise ValueError("zero-depth vibrato did not start with a silent delay line")
                else:
                    aa = [line.split(b",") for line in a.splitlines() if line.startswith(b"0,")]
                    bb = [line.split(b",") for line in b.splitlines() if line.startswith(b"0,")]
                    if not aa or len(aa) != len(bb):
                        raise ValueError(f"{name}: frame count changed")
                    for left, right in zip(aa, bb):
                        if left[:-1] != right[:-1] or int(left[2]) >= primed and left[-1] != right[-1]:
                            raise ValueError(f"{graph}: frame metadata or primed checksum differs")
                    records += len(aa)
                pairs += 1
    for name in ("tremolo", "vibrato"):
        for option in ("f=0.01", "d=1.1"):
            results = [render(exe, 8000, 1, f"{name}={option}", bytes(64)) for exe in (stock, selected)]
            if not results[0].returncode or results[0].returncode != results[1].returncode:
                raise ValueError(f"{name}: different refusal for {option}")
            refusals += 1
    # Warm the ring, then exercise raw IEEE payloads without a numeric
    # Python conversion. FFmpeg's packed/planar conversions transport the bits.
    special = (0, 1 << 63, 1, (1 << 63) | 1, 0x7ff0000000000000,
               0xfff0000000000000, 0x7ff8000000000011, 0x7ff0000000000042)
    data = bytes(96 * 16) + b"".join(struct.pack("<Q", bits) for bits in special * 96)
    for name in ("tremolo", "vibrato"):
        graph = f"asetnsamples=n=17:p=0,{name}=f=997:d=1"
        a, b = (checked(render(exe, 8000, 2, graph, data)) for exe in (stock, selected))
        if a[96 * 16:] != b[96 * 16:] or len(b) != len(data):
            raise ValueError(f"{name}: nonfinite or signed-zero sample differs")
        pairs += 1
    # These stock filters share FFmpeg's general sine/triangle table with vibrato.
    rng = random.Random(241)
    data = b"".join(struct.pack("<d", rng.uniform(-.8, .8)) for _ in range(2 * 3181))
    for graph in ("aphaser=type=triangular", "flanger=shape=triangular",
                  "chorus=0.5:0.9:40:0.4:0.25:2"):
        for dest in ("f64le", "framecrc"):
            a, b = (checked(render(exe, 8000, 2, graph, data, dest)) for exe in (stock, selected))
            if not a or a != b:
                raise ValueError(f"{graph}: shared wavetable output differs for {dest}")
            if dest == "framecrc":
                records += sum(line.startswith(b"0,") for line in a.splitlines())
            pairs += 1
    print(f"{pairs} payload/frame comparisons, {records} frame records, {refusals} matching refusals")
    print(f"{startup_differences} inputs exposed uninitialized stock vibrato startup")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    compare(args.stock, args.selected)
