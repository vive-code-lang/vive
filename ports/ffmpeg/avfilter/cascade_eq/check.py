"""Compare the registered tilt and Butterworth filters through FFmpeg and libavfilter."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile

CASES = (
    (1, 48000, 1, "asubcut=order=3:cutoff=2:level=.49", False),
    (2, 96000, 7, "asubcut=order=20:cutoff=133:enable='not(between(n,3,6))'", False),
    (10, 48000, 15, "asupercut=order=17:cutoff=20279:level=.830001", True),
    (2, 32000, 13, "asupercut", False),
    (2, 320000, 8, "asendcmd=c='0.0002 asupercut@v cutoff 192000;0.0004 asupercut@v cutoff 31000',"
                    "asupercut@v=order=4:cutoff=23531", False),
    (2, 44100, 9, "asuperpass=order=7:centerf=3123:qfactor=.44:level=1.23", False),
    (3, 48000, 19, "asuperpass=order=20:centerf=117:qfactor=93", True),
    (1, 48000, 6, "asendcmd=c='0.001 asuperstop@v order 10;0.002 asuperstop@v qfactor 3.5',"
                  "asuperstop@v=order=4:centerf=213:qfactor=.54", False),
    (2, 192000, 23, "asuperstop=order=18:centerf=9842:qfactor=7.2", False),
    (2, 44100, 13, "atilt=order=2:freq=354:slope=-.71:width=456:level=2.3", False),
    (10, 96000, 11, "atilt=order=30:freq=23957:slope=.84:width=3993:enable='not(between(n,1,3))'", True),
    (2, 48000, 12, "asendcmd=c='0.001 atilt@v order 13;0.002 atilt@v slope 0.39',"
                   "atilt@v=order=7:freq=1311:slope=-.2:width=100", False),
)


def audio(fmt, channels, count, special):
    width = 4 if fmt == "f32le" else 8
    pack = "<f" if width == 4 else "<d"
    bits = ((0x7fc00025, 0xff800011, 0x7f800000, 0xff800000) if width == 4 else
            (0x7ff8000000000025, 0xfff0000000000011, 0x7ff0000000000000, 0xfff0000000000000))
    out = bytearray()
    for n in range(count):
        for c in range(channels):
            if n in (0, 1, 17, 18):
                out += (((n % 2) << (8*width - 1)) | int(n > 2)).to_bytes(width, "little")
            elif special and n == 43 + c:
                out += bits[c % 4].to_bytes(width, "little")
            else:
                out += struct.pack(pack, math.sin((n + c) * .41) + math.cos((n - c) * .08))
    return out


def render(exe, fmt, data, rate, channels, graph, mux, auto=True):
    args = [exe, "-nostdin", "-v", "error", "-filter_threads", "4"]
    if not auto:
        args += ["-noauto_conversion_filters"]
    return subprocess.run([*args, "-f", fmt, "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_" + fmt, "-f", mux, "pipe:1"], input=data, capture_output=True)


def check(stock, candidate, only=None):
    count = 179
    comparisons = samples = frames = refusals = 0
    for fmt, layout in (("f32le", "fltp"), ("f64le", "dblp")):
        for channels, rate, size, filters, special in CASES:
            if only and only not in filters:
                continue
            data = audio(fmt, channels, count, special)
            chain = f"aformat=sample_fmts={layout},asetnsamples=n={size}:p=0,{filters}"
            for mux in (fmt, "framecrc"):
                results = [render(exe, fmt, data, rate, channels, chain, mux) for exe in (stock, candidate)]
                for r in results:
                    if r.returncode:
                        raise RuntimeError(f"{chain}: {r.stderr.decode()}")
                a, b = (r.stdout for r in results)
                if a != b:
                    at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                    raise ValueError(f"{layout}, {chain}, {mux}: differ at byte {at}: {a[at:at+8].hex()}/{b[at:at+8].hex()}")
                if mux == "framecrc":
                    records = sum(line.startswith(b"0,") for line in a.splitlines())
                    if records != (count + size - 1) // size:
                        raise ValueError(f"{chain}: unexpected frame boundaries")
                    frames += records
                else:
                    if len(a) != len(data) or (filters == "asupercut" and a != data):
                        raise ValueError(f"{chain}: unexpected PCM length or bypass data")
                    samples += count * channels
                comparisons += 1
    for graph, auto in (("asubcut=order=2", True), ("asuperpass=qfactor=0", True), ("atilt=width=1", True),
                        ("asupercut", False), ("atilt", False)):
        results = [render(exe, "f64le", audio("f64le", 2, 7, False), 48000, 2, graph, "f64le", auto)
                   for exe in (stock, candidate)]
        if not results[0].returncode or results[0].returncode != results[1].returncode or any(r.stdout for r in results):
            raise ValueError(f"{graph}: expected matching refusal")
        refusals += 1
    print(f"cascade equalizers: {comparisons} exact PCM/framecrc outputs, {samples} samples, {frames} frames, {refusals} refusals")


def check_live(stock, candidate):
    from upstream.api_client import build_test_client
    with tempfile.TemporaryDirectory() as tmp:
        blobs = []
        for i, exe in enumerate((stock, candidate)):
            client = build_test_client(exe.resolve().parent, Path(__file__).resolve().with_name("live.c"), Path(tmp) / str(i))
            blobs.append(subprocess.check_output([client]))
    if len(blobs[0]) != 4 * 5 * (4 + 8) * 127 or blobs[0] != blobs[1]:
        at = next((i for i, (x, y) in enumerate(zip(*blobs)) if x != y), None)
        raise ValueError(f"native tests differ at byte {at}, sizes {[len(x) for x in blobs]}")
    print("cascade equalizers: 40 rounding/filter/format graphs, retained frames, runtime crossover and rejected command matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--filter")
    p.add_argument("--native", action="store_true")
    a = p.parse_args()
    check(a.stock, a.selected, a.filter)
    if a.native:
        check_live(a.stock, a.selected)
