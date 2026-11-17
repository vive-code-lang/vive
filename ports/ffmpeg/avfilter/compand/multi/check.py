"""Compare registered multiband gain, crossover history and multichannel lookahead."""
import argparse
from pathlib import Path
import math
import re
import struct
import subprocess
import tempfile

from upstream.api_client import build_test_client


HERE = Path(__file__).resolve().parent
SHAPE = "-72/-58,-42/-36,-16/-23,0/-4"


def pcm(channels, samples):
    def wave(i, ch):
        if (i + ch) % 41 == 0:
            return (-1.0 if ch & 1 else 1.0) * 1.3
        if (i // 29) % 6 == 1:
            return 0.0
        return (math.sin(i * (ch + 1) * .071) * .46
                + math.cos((i + 3) * (ch + 2) * .13) * .21)
    return b"".join(struct.pack("<d", wave(i, ch)) for i in range(samples) for ch in range(channels))


def band(freq, *, rates="0.0005,0.014", knee=4, curve=SHAPE, tail=""):
    return f"{rates} {knee} {curve} {freq}{tail}"


def render(exe, args, data, fmt, channels, rate, step):
    graph = "mcompand" if args is None else f"mcompand=args='{args}'"
    graph = f"asetnsamples=n={step}:p=0,asetpts=PTS+73,{graph}"
    return subprocess.run([exe, "-nostdin", "-hide_banner", "-nostats", "-v", "debug", "-filter_threads", "1",
                           "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0", "-af", graph,
                           "-c:a", "pcm_f64le", "-f", fmt, "pipe:1"], input=data, capture_output=True)


def trace(run):
    return [m.group(1) for line in run.stderr.splitlines()
            if (m := re.search(rb"\[Parsed_mcompand_\d+ @ [^\]]+\] (\d+: x=.*|[^:]*mandatory|"
                               rb"number of attacks.*|transfer .*|Transfer function.*|Invalid and/or.*|"
                               rb"crossover_frequency.*)", line))]


def check(stock, checked):
    cases = [
        ("default", None, 2, 48000, 37, 425),
        ("uncrossed", band(0), 1, 8000, 13, 181),
        ("low only", band(211), 2, 8000, 11, 163),
        ("nyquist edge", band(3999.99), 1, 8000, 7, 127),
        ("nonmonotone bands", "|".join(map(band, (1777, 991, 0))), 2, 8000, 17, 223),
        ("per-channel rates", band(0, rates="0,0.02,.1,.004"), 3, 32000, 23, 247),
        ("unused rate pairs", band(0, rates=".01,.2,.08,.02,0,.6"), 1, 8000, 19, 167),
        ("multiple bands", "|".join(map(band, (120, 900, 2800, 0))), 5, 8000, 13, 233),
        ("extended planes", "|".join(map(band, (270, 0))), 16, 48000, 27, 163),
        ("lookahead", band(0, tail=" 0.0025 -12.5"), 2, 8000, 13, 241),
        ("unequal delays", band(330, tail=" .003 -3 -4")+"|"+band(0, tail=" .000125 -9.4 +17"), 2, 8000, 11, 227),
        ("warm envelope", band(0, tail=" 0 2.5 -8"), 1, 8000, 1, 39),
        ("non-numeric cutoff", band("none"), 1, 8000, 17, 71),
        ("numeric prefixes", band("125Hz", rates=".01s,.002s")+"|"+band(0), 2, 8000, 31, 173),
        ("wide gap", band(200, tail=" .025") + "   |  " + band(0), 2, 8000, 7, 83),
    ]
    streams = frames = samples = point_logs = 0
    inputs = [(name, args, channels, rate, step, pcm(channels, count))
              for name, args, channels, rate, step, count in cases]
    specials = (0x3ff0000000000000, 0x7ff0000000000134, 0xbfae000000000000,
                0xfff8000000000025, 0x7ff80000000000da, 0xfff0000000000171,
                1, 0xfff0000000000000, 0x8000000000000000)
    mixed = b"".join(struct.pack("<Q", specials[(i * 5 + ch * 3) % len(specials)])
                      for i in range(113) for ch in range(2))
    for name, settings in (("mixed payloads", band(0)), ("delayed payloads", band(0, tail=" .001 -2")),
                           ("split payloads", band(270)+"|"+band(0))):
        inputs.append((name, settings, 2, 8000, 13, mixed))
    for name, args, channels, rate, step, data in inputs:
        size = len(data) // (channels * 8)
        for fmt in ("f64le", "framecrc"):
            first, second = (render(exe, args, data, fmt, channels, rate, step) for exe in (stock, checked))
            for run in (first, second):
                if run.returncode:
                    raise ValueError(f"{name}: {run.returncode}: {run.stderr[-1300:]!r}")
            if first.stdout != second.stdout:
                at = next((i for i,(a,b) in enumerate(zip(first.stdout, second.stdout)) if a != b),
                          min(len(first.stdout),len(second.stdout)))
                raise ValueError(f"{name}/{fmt}: first difference at byte {at}, "
                                 f"lengths {len(first.stdout)}/{len(second.stdout)}")
            if trace(first) != trace(second):
                raise ValueError(f"{name}: curve or diagnostic log changed")
            if fmt == "f64le":
                if len(second.stdout) != len(data):
                    raise ValueError(f"{name}: expected {size} output samples per channel")
                samples += size * channels
                point_logs += len(trace(first))
            else:
                records = [line for line in second.stdout.splitlines() if line.startswith(b"0,")]
                if not records:
                    raise ValueError(f"{name}: no frame records")
                frames += len(records)
            streams += 1
    failures = (("0,0 2", b"transfer points missing"), ("0", b"number of attacks"),
                ("0,0", b"transfer function curve"), (f"0,0 1 {SHAPE}", b"crossover_frequency is missing"),
                (band(4010), b"lower than half"), (band(-1), b"lower than half"),
                (band(0, curve="-1/0,-22/-2"), b"must be increasing"),
                (band(0, curve="-3/0,fault"), b"Invalid and/or missing"))
    for args, message in failures:
        runs = [render(exe, args, pcm(1,6), "f64le", 1, 8000, 4) for exe in (stock, checked)]
        if (not runs[0].returncode or runs[0].returncode != runs[1].returncode or
                any(run.stdout or message not in run.stderr for run in runs) or trace(runs[0]) != trace(runs[1])):
            raise ValueError(f"expected matching refusal for {args!r}: {[r.returncode for r in runs]}")
    print(f"mcompand: {streams} matching PCM/FRAMECRC outputs, {samples} samples, {frames} frames, "
          f"{point_logs} curve observations and {len(failures)} refused settings")


def native(stock, checked):
    with tempfile.TemporaryDirectory() as tmp:
        outputs = []
        for exe in (stock, checked):
            client = build_test_client(exe.resolve().parent, HERE / "live.c", Path(tmp) / "mcompand-graph")
            outputs.append(subprocess.check_output([client]))
        if not outputs[0] or outputs[0] != outputs[1]:
            a, b = (v.splitlines() for v in outputs)
            pos = next((i for i, row in enumerate(zip(a,b)) if row[0] != row[1]), min(len(a),len(b)))
            raise ValueError(f"mcompand public graphs disagree at record {pos}: {a[pos:pos+1]} {b[pos:pos+1]}")
        print(f"mcompand: {len(outputs[0].splitlines())} matching public graph records in four rounding modes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    check(args.stock, args.checked)
    if args.native:
        native(args.stock, args.checked)
