"""Compare registered VirtualBass PCM, layout, frame boundaries and option changes."""
import argparse
from math import sin
from pathlib import Path
import random
import struct
import subprocess


def samples(edges=False):
    rng = random.Random(7278)
    data = bytearray()
    special = (0, 0x8000000000000000, 1, 0x8000000000000001,
               0x7fefffffffffffff, 0xffefffffffffffff, 0x7ff0000000000000,
               0xfff0000000000000, 0x7ff8000000000017, 0xfff0000000000023)
    for n in range(379):
        if edges and 352 <= n < 352 + len(special):
            i = n - 352
            data += struct.pack("<QQ", special[i], special[(i + 3) % len(special)])
        else:
            data += struct.pack("<dd", 0.35 * sin(n * .087) + rng.uniform(-.04, .04),
                                0.56 * sin(n * .11) + rng.uniform(-.03, .09))
    return bytes(data)


def render(exe, source, rate, graph, dest, *, autoconvert=True):
    args = [exe, "-v", "error", "-nostdin", "-filter_threads", "1"]
    if not autoconvert:
        args += ["-noauto_conversion_filters"]
    args += ["-f", "f64le", "-ar", str(rate), "-channel_layout", "stereo", "-i", "pipe:0",
             "-af", graph, "-c:a", "pcm_f64le", "-f", dest, "pipe:1"]
    return subprocess.run(args, input=source, capture_output=True)


def success(exe, data, rate, graph, dest):
    result = render(exe, data, rate, graph, dest)
    if result.returncode:
        raise ValueError(f"{graph} ({rate} Hz): {result.stderr.decode()}")
    return result.stdout


def check(stock, vive):
    outputs = records = 0
    for rate, block, effect in (
        (44100, 13, "virtualbass"),
        (48000, 31, "virtualbass=cutoff=100:strength=0.5"),
        (32000, 1, "virtualbass=cutoff=500:strength=3"),
        (997, 17, "virtualbass=cutoff=490.125:strength=1.25"),
        (1000, 53, "virtualbass=cutoff=500"),
        (44100, 7, "virtualbass=enable='between(n,5,12)'"),
        (48000, 19, "asendcmd=c='0.003 virtualbass strength 1.25',virtualbass"),
    ):
        graph = f"asetnsamples=n={block}:p=0,{effect}"
        for edges in (False, True):
            data = samples(edges)
            for dest in ("f64le", "framecrc"):
                expected, actual = (success(exe, data, rate, graph, dest) for exe in (stock, vive))
                if actual != expected:
                    offset = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                                  min(len(actual), len(expected)))
                    raise ValueError(f"{graph}, rate={rate}, edges={edges}, {dest}: first difference at byte {offset}")
                if dest == "f64le":
                    if len(actual) != len(data) * 3 // 2:
                        raise ValueError("expected three output channels for two input channels")
                    if b"".join(actual[i:i + 16] for i in range(0, len(actual), 24)) != data:
                        raise ValueError("front channel samples changed")
                    if not edges:
                        if not any(actual[i + 16:i + 24] != bytes(8) for i in range(0, len(actual), 24)):
                            raise ValueError("synthesized channel is silent")
                        if "asendcmd" in graph or "enable=" in graph:
                            default = success(stock, data, rate, f"asetnsamples=n={block}:p=0,virtualbass", dest)
                            if (actual == default) != ("enable=" in graph):
                                raise ValueError("unexpected runtime command or timeline behavior")
                else:
                    count = sum(line.startswith(b"0,") for line in actual.splitlines())
                    if count != (len(data) // 16 + block - 1) // block or b"2.1" not in actual:
                        raise ValueError("unexpected frame boundaries or output speaker layout")
                    records += count
                outputs += 1
    invalid = [("virtualbass=cutoff=99", True), ("virtualbass=strength=3.01", True),
               ("aresample=osf=dblp:ochl=mono,virtualbass,aresample=osf=dbl", False)]
    for graph, convert in invalid:
        a, b = (render(exe, samples(), 44100, graph, "f64le", autoconvert=convert)
                for exe in (stock, vive))
        if a.returncode == 0 or b.returncode != a.returncode or a.stdout or b.stdout:
            raise ValueError(f"{graph}: expected matching refusal")
    print(f"{outputs} matching outputs, {records} frame records, {len(invalid)} matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    check(args.stock, args.vive)
