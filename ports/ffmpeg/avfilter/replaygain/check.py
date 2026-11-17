"""Compare the registered ReplayGain scanner's reports and transparent stereo output."""
from pathlib import Path
import argparse
import math
import re
import struct
import subprocess
import tempfile

from avfilter.linked_tests import linked_tests

RATES = (192000, 176400, 144000, 128000, 112000, 96000, 88200, 64000, 56000, 48000,
         44100, 37800, 32000, 24000, 22050, 18900, 16000, 12000, 11025, 8000)
REPORT = re.compile(rb'track_(gain|peak) = ([^\r\n]+)')


def noise(rate, frames, scale=1.):
    data = bytearray(8 * frames)
    for i in range(frames):
        t = i / rate
        left = (.02 + .1 * (i * 17 // rate % 5)) * math.sin(t * 1305) + .12 * math.cos(t * 21093)
        right = .31 * math.sin(t * 541 + .2) + .08 * math.sin(t * 27465)
        struct.pack_into("<ff", data, i*8, scale*left, scale*right)
    return bytes(data)


def render(exe, data, rate, channels=2, fmt="f32le", conversion=True):
    return subprocess.run([exe, "-v", "info", "-nostdin", "-filter_threads", "1",
        *([] if conversion else ["-noauto_conversion_filters"]),
        "-f", "f32le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
        "-af", "asetnsamples=n=317:p=0,asetpts=PTS+83,replaygain", "-c:a", "pcm_f32le",
        "-enc_time_base", "filter", "-f", fmt, "pipe:1"], input=data, capture_output=True)


def compare(stock, candidate, data, rate, fmt):
    pair = [render(exe, data, rate, fmt=fmt) for exe in (stock, candidate)]
    for run in pair:
        if run.returncode:
            raise ValueError(run.stderr.decode()[-900:])
    logs = [REPORT.findall(run.stderr) for run in pair]
    if len(logs[0]) < 2 or logs[0] != logs[1]:
        raise ValueError(f"{rate}/{fmt}: {logs}")
    if pair[0].stdout != pair[1].stdout:
        raise ValueError(f"{rate}/{fmt}: audio or frame clocks differ")
    return pair[0].stdout, dict(logs[0])


def check(stock, candidate):
    comparisons = records = 0
    for rate in RATES:
        data = noise(rate, (rate // 20) * 7 + 17)
        for fmt in ("f32le", "framecrc"):
            out, _ = compare(stock, candidate, data, rate, fmt)
            if fmt == "f32le" and out != data:
                raise ValueError(f"{rate} Hz scanner altered its input")
            if fmt == "framecrc":
                records += sum(row.startswith(b"0,") for row in out.splitlines())
            comparisons += 1
    for data, expected in ((bytes(800*8), (b"+64.00 dB", b"0.000000")),
                           (noise(8000, 1200, 1600), (b"-24.00 dB", None))):
        out, result = compare(stock, candidate, data, 8000, "f32le")
        if out != data or result[b"gain"] != expected[0] or (expected[1] and result[b"peak"] != expected[1]):
            raise ValueError(f"incorrect clipped gain or peak: {result}")
        comparisons += 1
    finite = noise(8000,400)
    for bits in (0x7f800000, 0xff800000, 0x7f800015, 0xffc00019, 0x7f7fffff):
        data = bytearray(finite)
        struct.pack_into("<I", data, len(data)-4, bits)
        out, _ = compare(stock, candidate, data, 8000, "f32le")
        if out != data:
            raise ValueError("nonfinite or full-range sample bits changed in transit")
        comparisons += 1
    _, _ = compare(stock, candidate, noise(12345,2303), 12345, "framecrc")
    comparisons += 1
    for rate, channels in ((12345, 2), (44100, 1)):
        pair = [render(exe, finite, rate, channels, conversion=False) for exe in (stock, candidate)]
        if not pair[0].returncode or pair[0].returncode != pair[1].returncode or any(
                r.stdout or b"automatic conversion is disabled" not in r.stderr for r in pair):
            raise ValueError(f"rate/layout admission mismatch: {rate}/{channels}")
    outputs = []
    with tempfile.TemporaryDirectory() as tmp:
        for exe in (stock, candidate):
            binary, = linked_tests(exe.resolve().parent, Path(tmp), [Path(__file__).with_name("windows.c").resolve()])
            outputs.append(subprocess.check_output([binary]))
    if not outputs[0] or outputs[0] != outputs[1]:
        expected, actual = (x.splitlines() for x in outputs)
        i = next((i for i, v in enumerate(zip(expected, actual)) if v[0] != v[1]), min(len(expected), len(actual)))
        raise ValueError(f"registered histogram/AVOptions differ at observation {i}: {expected[i:i+1]} vs {actual[i:i+1]}")
    print(f"replaygain: {comparisons} matching outputs and EOF reports across 20 profiles, "
          f"{records} frame timestamps, 2 refusals and {len(outputs[0].splitlines())} held-frame/AVOption observations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
