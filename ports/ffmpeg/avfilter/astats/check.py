"""Compare every astats metadata value, final report and forwarded sample with registered FFmpeg."""
import argparse
from dataclasses import dataclass
from itertools import zip_longest
from pathlib import Path
import re
import struct
import subprocess
import tempfile

FORMATS = {"s16": ("h", "s16"), "s32": ("i", "s32"), "s64": ("q", "s64"),
           "f32": ("f", "flt"), "f64": ("d", "dbl")}
METADATA = re.compile(rb'\[(?:Parsed_)?ametadata[^\]]*\]\s*(frame:.*|lavfi\.astats\..*)')
REPORT = re.compile(rb'\[(?:Parsed_)?astats[^\]]*\]\s*(.*)')


@dataclass(frozen=True)
class Case:
    name: str
    kind: str
    planar: bool
    options: str = "length=0.005:metadata=1"
    length: int = 39
    size: int = 7
    channels: int = 2
    specials: bool = False
    threads: int = 1


def cases():
    yield from (Case(kind + ("p" if planar else ""), kind, planar)
                for kind in FORMATS for planar in (False, True))
    yield Case("channel-extrema-reset", "s32", True,
               "length=0.003:reset=2:metadata=1:measure_perchannel=Min_level+Max_level+Peak_level:measure_overall=none")
    yield Case("overall-mask", "f64", False,
               "length=0.02:metadata=1:measure_perchannel=none:measure_overall=DC_offset+RMS_level+Entropy+Bit_depth+Number_of_samples", threads=2)
    yield Case("unit-window-reset", "s16", False, "length=0:reset=1:metadata=1")
    yield Case("unfilled-window", "f32", True, "length=1:metadata=0", length=3, size=1)
    yield Case("single-wide", "s64", False, length=1, size=1)
    yield Case("empty", "s16", False, length=0)
    yield Case("zero-measures", "s16", True, "length=0.01:metadata=1:measure_perchannel=none:measure_overall=none")
    yield Case("sixteen-channels", "s32", True,
               "length=0.002:metadata=1:measure_perchannel=Bit_depth+Noise_floor:measure_overall=Number_of_samples",
               length=19, size=6, channels=16, threads=4)
    yield Case("f32-nonfinite", "f32", True, length=35, size=5, specials=True)
    yield Case("f64-nonfinite", "f64", False, length=35, size=5, specials=True)


def input_pcm(case):
    code = FORMATS[case.kind][0]
    width = struct.calcsize(code)
    if case.specials:
        fraction = 23 if width == 4 else 52
        sign = 1 << (8 * width - 1)
        inf = sign - (1 << fraction)
        quiet = 1 << (fraction - 1)
        words = (0, sign, 1, sign | 1, 2, 1 << fraction, inf, inf | sign,
                 inf | quiet | 9, inf | 5, (inf >> 1) & ~255)
        return b"".join(words[(n + 3 * c) % len(words)].to_bytes(width, "little")
                        for n in range(case.length) for c in range(case.channels))
    if code in "fd":
        values = (0., -0., 1., -1., -1., .125, -.375, .5, 0., 0., .125, -.25, 2., -2., .5, .5, .5)
    else:
        hi = (1 << (width * 8 - 1)) - 1
        values = (0, -hi, hi, -hi - 1, -hi - 1, 3, -5, 1, 0, 0, hi // 2,
                  -hi // 4, 0x101, -0x321, 7, 7, 7)
    return b"".join(struct.pack("<" + code, values[(n + 3 * c) % len(values)])
                    for n in range(case.length) for c in range(case.channels))


def wave64(pcm, channels):
    rate = 1000
    fmt = struct.pack("<HHIIHH", 1, channels, rate, rate * channels * 8, channels * 8, 64)
    contents = b"WAVEfmt " + struct.pack("<I", len(fmt)) + fmt + b"data" + struct.pack("<I", len(pcm)) + pcm
    return b"RIFF" + struct.pack("<I", len(contents)) + contents


def wave_data(data):
    if data[:4] not in (b"RF64", b"RIFF") or data[8:12] != b"WAVE":
        raise ValueError("expected WAVE output")
    at = 12
    while at + 8 <= len(data):
        kind, size = struct.unpack_from("<4sI", data, at)
        if kind == b"data":
            return data[at + 8:at + 8 + size]
        at += 8 + size + (size & 1)
    raise ValueError("WAVE output has no data chunk")


def render(exe, case):
    pcm = input_pcm(case)
    layout = "stereo" if case.channels == 2 else "hexadecagonal"
    raw = case.kind + "le"
    if case.kind == "s64":
        # FFmpeg carries signed 64-bit PCM in WAVE. The container preserves
        # the low 32 sample bits, which feed astats' bit-depth measurement.
        source, container, data = ["-f", "wav"], "wav", wave64(pcm, case.channels)
    else:
        source, container, data = ["-f", raw, "-ar", "1000", "-ch_layout", layout], raw, pcm
    fmt = FORMATS[case.kind][1] + ("p" if case.planar else "")
    graph = (f"aresample=osf={fmt},asetnsamples=n={case.size}:p=0,"
             f"astats={case.options},ametadata=mode=print")
    run = subprocess.run([exe, "-hide_banner", "-nostats", "-nostdin", "-v", "info", "-filter_threads", str(case.threads),
                          *source, "-i", "pipe:0", "-af", graph, "-c:a", "pcm_" + raw, "-f", container, "pipe:1"],
                         input=data, capture_output=True)
    if run.returncode:
        raise RuntimeError(f"{case.name}: {exe}: {run.stderr.decode()}")
    forwarded = wave_data(run.stdout) if container == "wav" else run.stdout
    if forwarded != pcm:
        raise ValueError(f"{case.name}: {exe} changed the PCM bytes")
    # The 8.1.1 ametadata file printer passes vsnprintf's untruncated length
    # to avio_write. Inspect its public log path for long DBL_MAX values.
    metadata = [m.group(1) for line in run.stderr.splitlines() if (m := METADATA.search(line))]
    report = [m.group(1) for line in run.stderr.splitlines() if (m := REPORT.search(line))]
    if case.length and "metadata=1" in case.options and case.name != "zero-measures":
        if not any(line.startswith(b"lavfi.astats.") for line in metadata):
            raise ValueError(f"{case.name}: the metadata-producing graph produced no astats fields")
    if case.length and case.name != "zero-measures" and not report:
        raise ValueError(f"{case.name}: the graph produced no final report")
    return metadata, report


def check(stock, selected, wanted=None):
    checked = frames = fields = lines = 0
    for case in cases():
        if wanted and wanted != case.name:
            continue
        results = [render(exe, case) for exe in (stock, selected)]
        for part, label in enumerate(("metadata", "report")):
            for index, (a, b) in enumerate(zip_longest(results[0][part], results[1][part]), 1):
                if a != b:
                    raise ValueError(f"{case.name} {label} line {index}: stock {a!r}, selected {b!r}")
        metadata, report = results[1]
        frames += sum(x.startswith(b"frame:") for x in metadata)
        fields += sum(x.startswith(b"lavfi.astats.") for x in metadata)
        lines += len(report)
        checked += 1
    if not checked:
        raise ValueError(f"unknown case {wanted!r}")
    print(f"astats: {checked} matching PCM outputs, {fields} fields across {frames} metadata frames, {lines} report lines")


def check_live(stock, selected):
    from upstream.api_client import build_test_client

    source = Path(__file__).resolve().with_name("live.c")
    with tempfile.TemporaryDirectory() as tmp:
        results = []
        for i, exe in enumerate((stock, selected)):
            client = build_test_client(exe.resolve().parent, source, Path(tmp) / f"live-{i}")
            results.append(subprocess.check_output([client]).splitlines())
    for i, (left, right) in enumerate(zip_longest(*results), 1):
        if left != right:
            raise ValueError(f"native rounding graph line {i}: {left!r} differs from {right!r}")
    if not results[0]:
        raise ValueError("native rounding graphs produced no statistics")
    print(f"astats: {len(results[0])} matching observations across eight zero-copy rounding graphs and a limited-allocation configuration")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--case", choices=[c.name for c in cases()])
    parser.add_argument("--native", action="store_true", help="also compare live frame ownership and rounding modes")
    args = parser.parse_args()
    check(args.stock, args.selected, args.case)
    if args.native:
        check_live(args.stock, args.selected)
