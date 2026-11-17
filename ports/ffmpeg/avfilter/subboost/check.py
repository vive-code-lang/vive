"""Compare registered subwoofer filtering, delay history and channel selection."""
import argparse
import math
from pathlib import Path
import struct
import subprocess


def signal(samples, channels):
    data = bytearray()
    for i in range(samples):
        for c in range(channels):
            x = .79 * math.sin(i * .043 + c) + .62 * math.cos((c + 1) * i * .117)
            if i % 37 == 0:
                x = (0., -0., 1., -1., 1e-309, -1e-309)[(i + c) % 6]
            data.extend(struct.pack("<d", x))
    return data


def render(exe, data, rate, channels, graph, mux, *, auto=True):
    args = [exe, "-nostdin", "-v", "error", "-filter_threads", "4"]
    if not auto:
        args.append("-noauto_conversion_filters")
    return subprocess.run([*args, "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-f", mux, "pipe:1"], input=data, capture_output=True)


def check(stock, selected):
    outputs = frames = refusals = 0
    cases = [
        (8000, 1, 1, 43, "asubboost"),
        (8000, 1, 17, 901, "asubboost=delay=100:decay=.82:feedback=.51"),
        (44100, 2, 43, 5001, "asubboost=delay=1.031:slope=.0001:cutoff=900:boost=12"),
        (32000, 6, 149, 4101, "asubboost=channels=FL+LFE:dry=.37:wet=.72"),
        (11025, 2, 37, 5003, "asubboost=cutoff=50:channels=FR:slope=1:enable='not(between(n,3,13))'"),
        (8000, 2, 23, 1101, "asendcmd=c='0.047 asubboost@b delay 1;0.072 asubboost@b channels FL;"
                             "0.079 asubboost@b slope .07;0.10 asubboost@b channels all',"
                             "asubboost@b=delay=75:decay=.8:feedback=.45"),
        (100, 1, 11, 109, "asubboost=delay=1.125:cutoff=200"),
        (48000, 2, 127, 2429, "asubboost=channels=bogus"),
        (48000, 2, 109, 1357, "asubboost=dry=0:feedback=0:wet=0"),
    ]
    for rate, channels, packet, samples, filters in cases:
        data = signal(samples, channels)
        graph = f"aformat=sample_fmts=dblp,asetnsamples=n={packet}:p=0,{filters}"
        for mux in ("f64le", "framecrc"):
            runs = [render(exe, data, rate, channels, graph, mux) for exe in (stock, selected)]
            if any(r.returncode for r in runs):
                raise ValueError(f"{graph}: {[r.stderr.decode() for r in runs]}")
            expected, actual = [r.stdout for r in runs]
            if expected != actual:
                offset = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                              min(len(expected), len(actual)))
                raise ValueError(f"{filters} {rate}Hz/{channels}ch/{mux}: first mismatch at {offset}")
            if mux == "f64le":
                if len(actual) != len(data):
                    raise ValueError(f"{graph}: lost samples")
            else:
                count = sum(row.startswith(b"0,") for row in actual.splitlines())
                if count != (samples + packet - 1) // packet:
                    raise ValueError(f"{graph}: lost frames")
                frames += count
            outputs += 1
    for option, auto in (("asubboost=boost=0", True), ("asubboost=delay=101", True),
                         ("asubboost=slope=0", True), ("aformat=sample_fmts=dbl,asubboost", False)):
        a, b = [render(exe, signal(17, 1), 8000, 1, option, "f64le", auto=auto) for exe in (stock, selected)]
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{option}: expected matching refusal")
        refusals += 1
    print(f"{outputs} exact PCM/FRAMECRC outputs, {frames} frame records and {refusals} refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--api", action="store_true", help="compare retained input in all four rounding modes")
    args = parser.parse_args()
    check(args.stock, args.selected)
    if args.api:
        from avfilter.linked_tests import compare_linked_output
        compare_linked_output(args.stock, args.selected, Path(__file__).with_name("check_frame.c"), 4 * 8 * 257)
        print("4 shared-buffer AVFilter graphs matched across all rounding modes")
