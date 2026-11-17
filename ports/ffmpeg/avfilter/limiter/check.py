"""Compare the registered lookahead limiter's audio, frame times, latency and live options."""
from pathlib import Path
import argparse
import math
import struct
import subprocess
from avfilter.linked_tests import compare_linked_output


def signal(channels, length, *, quiet=False, unusual=False):
    out = bytearray()
    for n in range(length):
        for ch in range(channels):
            if unusual and (n % 163) in (64, 65, 66):
                bits = (0x7ff0000000000000, 0xfff8000000000013, 0x7ff0000000000007)[(ch + n) % 3]
                out += struct.pack("<Q", bits)
            else:
                x = ((n % 13) - 6 + ch) / 256 if quiet else (
                    math.sin(n * .331 + ch) * (2.7 if n % 47 < 21 else .13) +
                    .6 * math.sin(n * .021 * (ch + 1)))
                out += struct.pack("<d", x)
    return bytes(out)


def render(exe, data, rate, channels, graph, dest="f64le", *, convert=True):
    return subprocess.run([exe, "-nostdin", "-v", "error", "-copyts", "-filter_threads", "1",
                           *([] if convert else ["-noauto_conversion_filters"]),
                           "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-enc_time_base", "filter",
                           "-f", dest, "pipe:1"], input=data, capture_output=True)


def compare(stock, candidate, data, rate, channels, graph, dest):
    results = [render(exe, data, rate, channels, graph, dest) for exe in (stock, candidate)]
    for result in results:
        if result.returncode:
            raise ValueError(f"{graph}: {result.stderr.decode()}")
    expected, actual = (result.stdout for result in results)
    if expected != actual:
        first = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b), min(len(expected), len(actual)))
        at = first - first % 8
        raise ValueError(f"{rate}/{channels} {graph}, {dest}, byte {first}: "
                         f"stock {expected[at:at+8].hex()}, checked {actual[at:at+8].hex()}")
    return actual


def check(stock, candidate):
    observations = records = 0
    for rate, ch, count, size, args in (
        (8000, 1, 305, 1, "limit=0.4:attack=0.125:release=1"),
        (8000, 2, 859, 37, "limit=0.12:attack=6:release=30:asc=1"),
        (44100, 2, 1477, 113, "limit=0.5:level_in=1.5:level_out=0.7:attack=4.7"),
        (48000, 6, 398, 51, "limit=0.75:attack=80:asc=1:asc_level=0.8"),
        (96000, 10, 1703, 127, "limit=0.2:attack=0.3:release=300:level=0"),
    ):
        data = signal(ch, count, unusual=True)
        for latency in (0, 1):
            graph = f"asetnsamples=n={size}:p=0,asetpts=PTS+77,alimiter={args}:latency={latency}"
            raw = compare(stock, candidate, data, rate, ch, graph, "f64le")
            if len(raw) != len(data):
                raise ValueError(f"{graph}: incorrect output length")
            crc = compare(stock, candidate, data, rate, ch, graph, "framecrc")
            records += len([line for line in crc.splitlines() if line.startswith(b"0,")])
            observations += 2
    # Quiet samples never change the attenuation. The lookahead discards the
    # last seven samples in ordinary mode and drains them with latency enabled.
    rate, ch, count, delay = 8000, 2, 41, 7
    data = signal(ch, count, quiet=True)
    for latency in (0, 1):
        graph = f"asetnsamples=n=3:p=0,alimiter=attack=1:level=0:latency={latency}"
        want = data if latency else bytes(delay * ch * 8) + data[:-delay * ch * 8]
        if compare(stock, candidate, data, rate, ch, graph, "f64le") != want:
            raise ValueError("incorrect lookahead or EOF drain")
        observations += 1
    data = signal(2, 1219)
    graph = ("asetnsamples=n=43:p=0,asendcmd=c='0.004 alimiter@live asc 1;"
             "0.007 alimiter@live asc_level 0.75;0.009 alimiter@live limit 0.2;"
             "0.011 alimiter@live release 12',alimiter@live=attack=2:latency=1")
    for dest in ("f64le", "framecrc"):
        trace = compare(stock, candidate, data, 48000, 2, graph, dest)
        if dest == "framecrc":
            records += len([line for line in trace.splitlines() if line.startswith(b"0,")])
        observations += 1
    # A timestamp discontinuity with a 90 kHz clock exercises delayed PTS
    # recovery across small and large frames, including a partial EOF frame.
    graph = ("asetnsamples=n=53:p=0,asettb=1/90000,"
             "asetpts=PTS+if(gte(N\\,511)\\,219\\,0),alimiter=attack=3.375:latency=1")
    for dest in ("f64le", "framecrc"):
        trace = compare(stock, candidate, data, 48000, 2, graph, dest)
        if dest == "framecrc":
            records += sum(line.startswith(b"0,") for line in trace.splitlines())
        observations += 1
    failures = ((1000, "alimiter=attack=0.1", True, "Attack is too small"),
                (8000, "alimiter=limit=0", True, "range"),
                (8000, "aresample=osf=dblp,alimiter,aresample=osf=dbl", False, "formats"))
    for rate, graph, convert, diagnostic in failures:
        a, b = (render(exe, data, rate, 2, graph, convert=convert) for exe in (stock, candidate))
        if (not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout or
                any(diagnostic.encode() not in run.stderr for run in (a, b))):
            raise ValueError("expected matching refusal for " + graph)
    compare_linked_output(stock, candidate, Path(__file__).with_name("rounding.c"), 4 * 521 * 8)
    print(f"alimiter: {observations} equal PCM/FRAMECRC outputs, {records} frame records, four host rounding modes, three refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
