"""Compare registered FFmpeg 8.1.1 derivative and integral filters on raw PCM."""
import argparse
from pathlib import Path
import random
import subprocess


FORMATS = {
    "s16": (2, "s16p"), "s32": (4, "s32p"),
    "f32": (4, "fltp"), "f64": (8, "dblp"),
}


def samples(fmt, channels, length):
    width, _ = FORMATS[fmt]
    sign = 1 << (8 * width - 1)
    mask = 2 * sign - 1
    rng = random.Random(1382)
    if fmt.startswith("s"):
        edges = [sign - 1, sign, mask, 0, 1]
    else:
        fraction = 23 if width == 4 else 52
        infinity = sign - (1 << fraction)
        quiet = 1 << (fraction - 1)
        edges = [0, sign, 1, sign + 1, infinity - 1, infinity,
                 infinity | sign, infinity | quiet | 17, infinity | 42]
    data = bytearray()
    for sample in range(length):
        for channel in range(channels):
            edge = sample - length + len(edges)
            bits = edges[(edge + channel) % len(edges)] if edge >= 0 else rng.getrandbits(width * 8)
            data.extend(bits.to_bytes(width, "little"))
    return bytes(data)


def render(exe, fmt, channels, graph, dest, data, *, autoconvert=True):
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_threads", "1",
                           *([] if autoconvert else ["-noauto_conversion_filters"]),
                           "-f", fmt + "le", "-ar", "48000", "-ac", str(channels),
                           "-i", "pipe:0", "-af", graph, "-c:a", "pcm_" + fmt + "le",
                           "-f", dest, "pipe:1"], input=data, capture_output=True)


def check(stock, selected):
    pairs = records = refused = 0
    for fmt, (width, planar) in FORMATS.items():
        for name in (("aderivative", "aintegral") if fmt.startswith("f") else ("aderivative",)):
            for channels, size, enable in ((1, 1, ""), (2, 7, "=enable='not(between(n,2,4))'"),
                                            (10, 16, "=enable='gte(n,1)'")):
                data = samples(fmt, channels, 83)
                graph = f"aformat=sample_fmts={planar},asetnsamples=n={size}:p=0,{name}{enable}"
                for dest in (fmt + "le", "framecrc"):
                    expected, actual = (render(exe, fmt, channels, graph, dest, data)
                                        for exe in (stock, selected))
                    for run in (expected, actual):
                        if run.returncode:
                            raise RuntimeError(f"{fmt}, {graph}: {run.stderr.decode()}")
                    if expected.stdout != actual.stdout:
                        offset = next(i for i, (a, b) in enumerate(zip(expected.stdout, actual.stdout)) if a != b)
                        raise ValueError(f"{fmt}, {channels} channels, {graph}, {dest}: mismatch at byte {offset}")
                    if dest == "framecrc":
                        rows = [line for line in actual.stdout.splitlines() if line.startswith(b"0,")]
                        if len(rows) != (83 + size - 1) // size:
                            raise ValueError(f"{graph}: unexpected frame boundaries ({len(rows)} records)")
                        records += len(rows)
                    elif len(actual.stdout) != len(data) or actual.stdout == data:
                        raise ValueError(f"{graph}: expected {len(data) // width} transformed samples")
                    pairs += 1
        if fmt.startswith("s"):
            graph = f"aresample=osf={planar},aintegral,aresample=osf={fmt}"
            results = [render(exe, fmt, 2, graph, fmt + "le", samples(fmt, 2, 83), autoconvert=False)
                       for exe in (stock, selected)]
            for result in results:
                if result.returncode == 0 or result.stdout or b"formats" not in result.stderr:
                    raise ValueError(f"{graph}: expected integer integral format negotiation to fail")
            if results[0].returncode != results[1].returncode:
                raise ValueError(f"{graph}: different refusal status")
            refused += 1
    print(f"{pairs} identical PCM/FRAMECRC outputs, {records} matching frame records, {refused} format refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    check(args.stock, args.selected)
