"""Compare registered afftdn PCM, timing, runtime commands and frame ownership."""
import argparse
import math
import struct
import subprocess
import tempfile
from pathlib import Path

from avfilter.pcm_graph import render_pcm
from upstream.api_client import build_test_client


def pcm(width, channels, samples):
    fmt = "<f" if width == 4 else "<d"
    data = bytearray()
    state = 0x514E
    for i in range(samples):
        for ch in range(channels):
            state = (1664525 * state + 1013904223) & 0xFFFFFFFF
            noise = ((state >> 9) - (1 << 22)) * 2 ** (-27 - ch)
            tone = math.sin(i * (ch + 1) * 0.071) * (0.13 if i % 701 < 357 else 0)
            data.extend(struct.pack(fmt, noise + tone))
    return bytes(data)


def compare(label, want, got):
    if want != got:
        i = next((i for i, (a, b) in enumerate(zip(want, got)) if a != b), min(len(want), len(got)))
        raise ValueError(f"{label} first differs at byte {i} (sizes {len(want)}, {len(got)})")


def live(stock, candidate):
    rows = profiles = 0
    source = Path(__file__).with_name("live.c")
    with tempfile.TemporaryDirectory() as scratch:
        clients = [build_test_client(exe.resolve().parent, source, Path(scratch) / name)
                   for name, exe in (("stock", stock), ("checked", candidate))]
        for limit in (4096, 8192, 16384):
            runs = [subprocess.run([client, "8", "0", str(limit)], capture_output=True, check=True)
                    for client in clients]
            compare(f"allocation failure at {limit} bytes", runs[0].stderr, runs[1].stderr)
        for width in (4, 8):
            for mode in range(4):
                label = f"linked {width * 8}-bit, rounding {mode}"
                runs = [subprocess.run([client, str(width), str(mode)], capture_output=True) for client in clients]
                for run in runs:
                    if run.returncode:
                        raise ValueError(f"{label}: {run.stderr.decode()}")
                want, got = runs
                compare(label + " samples", want.stdout, got.stdout)
                compare(label + " events", want.stderr, got.stderr)
                if len(got.stdout) != 2 * width * 1807:
                    raise ValueError(f"{label}: short channel output")
                events = got.stderr.decode().splitlines()
                bands = [line[3:].split() for line in events if line.startswith("bn=")]
                if len(bands) != 4 or any(len(b) != 15 for b in bands):
                    raise ValueError(f"{label}: expected two stereo profile captures")
                if events.count("Custom band noise must be float.") != 2:
                    raise ValueError(f"{label}: custom noise parser did not report both malformed lists")
                profiles += len(bands)
                rows += sum(line.startswith("frame ") for line in events)
    return rows, profiles


def check(stock, candidate, native=False):
    # Input mode is a two-hop delay. Track all four floor links on signals
    # with unequal channel power. Exercise a collapsed high band at 8 kHz and
    # polynomial extrapolation above the last band at 96 kHz.
    cases = (
        (8000, 1, "nt=w:om=i"),
        (44100, 2, "nt=v:om=o:gs=4:tn=1:nl=min"),
        (48000, 3, "nt=s:om=n:gs=3:tn=1:nl=max:tr=1"),
        (96000, 2, "nt=c:bn=-40|7.25|9.125|36|0|6:tn=1:nl=average:fo=-0.5"),
        (16000, 2, "nt=c:bn=2|5|bad|8:tn=1:nl=none:ad=0:bm=0.7"),
        (48000, 1, "nt=s:om=o:bm=3.4:ad=1:enable='not(between(n,2,4))'"),
    )
    pcm_pairs = timing = 0
    for width, fmt, planar in ((4, "f32le", "fltp"), (8, "f64le", "dblp")):
        for rate, channels, options in cases:
            hop = rate // 80
            samples = 12 * hop + 7
            data = pcm(width, channels, samples)
            graph = f"aformat=sample_fmts={planar},afftdn={options}"
            for mux in (fmt, "framecrc"):
                # The linked client tests caller-selected rounding on a single
                # graph thread. These renders also exercise channel slicing.
                threads = channels
                runs = [render_pcm(exe, data, fmt, rate, channels, graph, mux, threads=threads)
                        for exe in (stock, candidate)]
                for run in runs:
                    if run.returncode:
                        raise ValueError(f"{graph}: {run.stderr.decode()}")
                want, got = runs
                label = f"{fmt}/{rate}/{channels}/{options}/{mux}"
                compare(label, want.stdout, got.stdout)
                if mux == fmt:
                    if len(got.stdout) != len(data):
                        raise ValueError(f"{label}: incomplete audio")
                    if "om=i" in options:
                        delay = 2 * hop * channels * width
                        compare(label + " delayed input", bytes(delay) + data[:-delay], got.stdout)
                    pcm_pairs += 1
                else:
                    frames = [line.split(b",") for line in got.stdout.splitlines() if line.startswith(b"0,")]
                    if [int(f[3]) for f in frames] != [hop] * 12 + [7]:
                        raise ValueError(f"{label}: incorrect output sample boundaries")
                    timing += len(frames)
    for options in ("nr=98", "nt=invalid"):
        results = [render_pcm(exe, bytes(64), "f32le", 8000, 1, "afftdn=" + options, "f32le")
                   for exe in (stock, candidate)]
        if any(p.stdout for p in results) or not results[0].returncode or results[0].returncode != results[1].returncode:
            raise ValueError(f"{options}: option rejection differs")
    print(f"afftdn: {pcm_pairs} byte-identical PCM pairs, {timing} frame timing/CRC records, two option refusals")
    if native:
        rows, profiles = live(stock, candidate)
        print(f"afftdn: {rows} native frames and {profiles} logged 15-band profiles match in four rounding modes; "
              "three allocation failures match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--native", action="store_true", help="link the public libavfilter observation client")
    args = parser.parse_args()
    check(args.stock, args.candidate, args.native)
