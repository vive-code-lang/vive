"""Compare registered axcorrelate samples, window decisions and graph scheduling."""
import argparse
import math
from pathlib import Path
import random
import struct
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from avfilter.audio_mix.qualify import build_driver, run_driver
from avfilter.pcm_graph import render_pcm_graph


ALGORITHMS = ("slow", "fast", "best")


def samples(width, count, channels, signal, stream, algo, size):
    form = "<f" if width == 4 else "<d"
    rng = random.Random(831 + (stream if signal == "noise" else 0))
    sign = 1 << (width * 8 - 1)
    fraction = 23 if width == 4 else 52
    infinity = sign - (1 << fraction)
    epsilon = 1e-6 if width == 4 else 1e-9
    amplitude = math.sqrt(epsilon / (size if algo == "best" else 1))
    data = bytearray()
    for sample in range(count):
        for ch in range(channels):
            x = rng.uniform(-1, 1)
            if signal == "silence":
                x = 0
            elif signal == "constant":
                x = -0.25 if stream else 0.5
            elif signal == "opposed" and stream:
                x = -x
            elif signal == "threshold":
                # The fast and slow denominators use mean square. The best
                # denominator uses the sum of centered squares.
                x = amplitude * (1 + (1 if sample // 16 % 2 else -1) * 2**-15)
                if (sample + ch) % 2:
                    x = -x
            elif signal == "nonfinite":
                # Separate lanes let the NaNs reach unpoisoned accumulators.
                if sample == 5 and ch == 0:
                    data += (infinity | (sign if stream else 0)).to_bytes(width, "little")
                    continue
                if sample == 19 and ch == 1:
                    data += (infinity | (1 << (fraction - 1)) | (19 if stream else 37)).to_bytes(width, "little")
                    continue
                if sample == 33:
                    data += ((sign | 1) if stream else 1).to_bytes(width, "little")
                    continue
                if 42 <= sample < 63:
                    # Both operands and the running sum can carry different NaNs.
                    # Each compiler's production callback supplies the expected payload.
                    bits = infinity | (1 << (fraction - 1)) | (sample * 4 + ch + 2 * stream)
                    data += (bits | (sign if (sample + stream) & 1 else 0)).to_bytes(width, "little")
                    continue
            data += struct.pack(form, x)
    return data


def graph(fmt, options):
    return (f"[0:a]aformat=sample_fmts={fmt}[x];[1:a]aformat=sample_fmts={fmt}[y];"
            f"[x][y]axcorrelate={options},asetnsamples=n=13:p=0[out]")


def paired(stock, vive, pcm, paths, channels, filters, mux, *, auto=True):
    return [render_pcm_graph(exe, pcm, paths, channels, filters, mux, 1, auto=auto)
            for exe in (stock, vive)]


def pcm_difference(left, right, width):
    offset = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b), min(len(left), len(right)))
    if offset == min(len(left), len(right)):
        return f"length {len(left)}/{len(right)}"
    at = offset // width * width
    bits = [int.from_bytes(data[at:at + width], "little") for data in (left, right)]
    return f"sample {at // width}, stock {bits[0]:#x}, Vive {bits[1]:#x}"


def check_signal(data, width, algo, signal):
    form = "<f" if width == 4 else "<d"
    values = [sample for (sample,) in struct.iter_unpack(form, data)]
    if signal == "silence" and any(values):
        raise ValueError("silence yielded a nonzero correlation")
    if signal == "constant":
        ref = -1.0 if algo == "fast" else 0.0
        if values[0] != ref:
            raise ValueError(f"{algo}: constant window yielded {values[0]}, expected {ref}")
    if signal in ("identical", "opposed"):
        sign = 1 if signal == "identical" else -1
        if min(sign * x for x in values[:12]) < 0.999:
            raise ValueError(f"{algo}: unexpected {signal} correlation")
    if signal == "threshold" and (values[0] != 0 or values[20] < 0.999):
        raise ValueError(f"{algo}: window threshold did not distinguish the low and high signals")


def cli(stock, vive, work):
    paths = (work / "left.pcm", work / "right.pcm")
    pairs = records = refused = 0
    for width, fmt in ((4, "fltp"), (8, "dblp")):
        pcm = f"f{width * 8}le"
        for algo in ALGORITHMS:
            for signal, channels, size, count in (
                ("noise", 10, 11, 79), ("silence", 1, 7, 29), ("constant", 2, 3, 33),
                ("identical", 1, 9, 53), ("opposed", 1, 9, 53), ("threshold", 1, 2, 61),
                ("nonfinite", 2, 13, 71),
            ):
                for i, path in enumerate(paths):
                    path.write_bytes(samples(width, count, channels, signal, i, algo, size))
                filters = graph(fmt, f"algo={algo}:size={size}")
                for mux in (pcm, "framecrc"):
                    original, observed = paired(stock, vive, pcm, paths, channels, filters, mux)
                    for r in (original, observed):
                        if r.returncode:
                            raise ValueError(f"{algo}/{fmt}/{signal}: {r.stderr.decode()}")
                    if original.stdout != observed.stdout:
                        detail = pcm_difference(original.stdout, observed.stdout, width) if mux == pcm else "FRAMECRC"
                        raise ValueError(f"{algo}/{fmt}/{signal}: {detail} differs")
                    if mux == pcm:
                        if len(observed.stdout) != count * channels * width:
                            raise ValueError(f"{algo}/{signal}: wrong number of output samples")
                        check_signal(observed.stdout, width, algo, signal)
                    else:
                        frames = sum(line.startswith(b"0,") for line in observed.stdout.splitlines())
                        if frames != (count + 12) // 13:
                            raise ValueError(f"{algo}/{signal}: unexpected FRAMECRC count {frames}")
                        records += frames
                    pairs += 1
        for filters, auto, reason in (
            ("[0:a][1:a]axcorrelate[out]", False, b"formats"),
            (graph(fmt, "size=1"), True, b"range"),
            (graph(fmt, "size=131073"), True, b"range"),
            (graph(fmt, "algo=missing"), True, b"missing"),
        ):
            original, observed = paired(stock, vive, pcm, paths, 2, filters, pcm, auto=auto)
            if original.returncode != observed.returncode or any(
                r.returncode <= 0 or r.stdout or reason not in r.stderr for r in (original, observed)
            ):
                raise ValueError(f"{fmt}/{filters}: invalid option or format not refused as expected")
            refused += 1
    print(f"{pairs} matching PCM/FRAMECRC outputs, {records} frame records, {refused} refusals")


def cases():
    for fmt in ("fltp", "dblp"):
        for cpu in ("native", "scalar"):
            for algo in ALGORITHMS:
                for channels, size, feed in (
                    (2, 2, ("61:5", "37:8")), (10, 11, ("23:7", "79:13")),
                    (2, None, ("311:41", "279:37")), (1, 1024, ("7:3", "12:2")),
                    (1, 3, ("0:5", "17:3")), (1, 3, ("19:3", "0:5")),
                ):
                    opts = f"algo={algo}" + (f":size={size}" if size else "")
                    yield ("axcorrelate", fmt, channels, opts, 0, cpu, "stream", *feed)
                for mode in ("nearest", "up", "down", "zero"):
                    yield ("axcorrelate", fmt, 2, f"algo={algo}:size=7", 0, cpu, mode, "37:7", "53:5")


def scheduling(stock, vive, work):
    scenarios = list(cases())
    results = [run_driver(build_driver(build, work / tag), scenarios)
               for build, tag in ((stock, "stock-api"), (vive, "vive-api"))]
    frames = 0
    for case, left, right in zip(scenarios, *results):
        if left != right:
            a, b = left.splitlines(), right.splitlines()
            offset = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            if offset < min(len(a), len(b)):
                x, y = a[offset].split(), b[offset].split()
                if x[:-1] == y[:-1] and x[0] == b"frame":
                    detail = pcm_difference(bytes.fromhex(x[-1].decode()), bytes.fromhex(y[-1].decode()),
                                            4 if case[1] == "fltp" else 8)
                    raise ValueError(f"{case}: frame {offset}, {detail}")
            raise ValueError(f"{case}: first differing public API frame {offset}")
        rows = left.splitlines()
        if not rows or not rows[-1].startswith(b"eof "):
            raise ValueError(f"{case}: missing EOF")
        empty = any(source.startswith("0:") for source in case[-2:])
        if (len(rows) == 1) != empty:
            raise ValueError(f"{case}: unexpected empty graph")
        frames += len(rows) - 1
    print(f"{len(scenarios)} matching public API graphs, {frames} frames and all EOF turns")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        cli(args.stock.resolve(), args.vive.resolve(), work)
        scheduling(args.stock.resolve().parent, args.vive.resolve().parent, work)
