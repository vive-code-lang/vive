"""Compare the registered FFmpeg spectral surround filter across its supported layouts."""
import argparse
import functools
import math
from pathlib import Path
import random
import struct
import subprocess
import wave

STEREO, TWO_ONE, THREE, FIVE_SIDE, FIVE_ONE_SIDE, FIVE_ONE = 3, 11, 7, 0x607, 0x60f, 0x3f
SEVEN_ONE = 0x63f
OUTPUTS = (4, STEREO, TWO_ONE, 0x103, 0x603, THREE, 0xf, 0x33, 0x107,
           0x10f, FIVE_SIDE, FIVE_ONE_SIDE, 0x37, FIVE_ONE, 0x707, 0x70f, 0x637, SEVEN_ONE, 0x737)


@functools.cache
def samples(channels, length, rate):
    rng = random.Random(7193)
    data = bytearray()
    for i in range(length):
        for ch in range(channels):
            tone = math.sin(i * 2 * math.pi * (37 + ch * 119) / rate)
            impulse = 0.9 if (i + ch * 71) % 353 == 0 else 0.
            data.extend(struct.pack("<f", 0.32 * tone + impulse + 0.004 * rng.uniform(-1, 1)))
    return data


def run(exe, in_layout, graph, length, rate, dest, threads, source=None):
    return subprocess.run([exe, "-nostdin", "-v", "error", "-filter_threads", str(threads),
                           "-f", "f32le", "-ar", str(rate), "-ch_layout", hex(in_layout), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f32le", "-f", dest, "pipe:1"],
                          input=samples(in_layout.bit_count(), length, rate) if source is None else source,
                          capture_output=True)


def compare(stock, selected, in_layout, out_layout, options, *, prefix="", length=1539, rate=12000,
            threads=2, source=None):
    graph = f"{prefix}surround=chl_in={hex(in_layout)}:chl_out={hex(out_layout)}:{options}"
    records = 0
    for dest in ("f32le", "framecrc"):
        expected, actual = (run(exe, in_layout, graph, length, rate, dest, threads, source)
                            for exe in (stock, selected))
        for result in (expected, actual):
            if result.returncode:
                raise ValueError(f"{graph}: {result.stderr.decode()}")
        if expected.stdout != actual.stdout:
            pos = next((i for i, (a, b) in enumerate(zip(expected.stdout, actual.stdout)) if a != b),
                       min(len(expected.stdout), len(actual.stdout)))
            raise ValueError(f"{graph}, {dest}: mismatch at byte {pos}")
        if dest == "f32le":
            if len(actual.stdout) != 4 * length * out_layout.bit_count():
                raise ValueError(f"{graph}: wrong sample count")
            if "asendcmd=" in prefix:
                framing = prefix.split("asendcmd=", 1)[0]
                baseline = run(stock, in_layout, framing + graph[len(prefix):], length, rate, dest, threads, source)
                if baseline.returncode or baseline.stdout == actual.stdout:
                    raise ValueError(f"{graph}: runtime option command had no effect on output")
        else:
            rows = [line for line in actual.stdout.splitlines() if line.startswith(b"0,")]
            if not rows:
                raise ValueError(f"{graph}: empty frame records")
            records = len(rows)
    return records


def check(stock, selected, recording=None):
    cases = records = 0
    for layout in (STEREO, TWO_ONE, THREE, FIVE_SIDE, FIVE_ONE_SIDE, FIVE_ONE):
        for out in (OUTPUTS if layout in (STEREO, TWO_ONE, THREE) else (SEVEN_ONE,)):
            records += compare(stock, selected, layout, out, "win_size=1024")
            cases += 1
    variants = (
        (STEREO, 0x737, "win_size=2048:win_func=blackman:overlap=1:angle=140:focus=0.42:smooth=0.375:lfe_mode=sub", ""),
        (THREE, SEVEN_ONE, "win_size=1024:win_func=hamming:overlap=0:angle=45:focus=-0.38:allx=0.25:ally=1.2", ""),
        (TWO_ONE, 0x737, "win_size=1024:lfe=false:fl_in=0.3:fr_out=0.625:fcx=1.2", ""),
        (FIVE_SIDE, SEVEN_ONE, "win_size=1024:lfe=false:lfe_low=0:lfe_high=200:flx=1.25:sry=0.75", ""),
        (STEREO, 0x3f, "win_size=1024:smooth=0.5",
         "asetnsamples=n=64:p=0,asendcmd=c='0.055 surround angle 35;0.09 surround fl_out 0.25',"),
    )
    for layout, out, options, prefix in variants:
        records += compare(stock, selected, layout, out, options, prefix=prefix, rate=16000, length=4307, threads=3)
        cases += 1
    if recording:
        with wave.open(str(recording), "rb") as wav:
            if wav.getsampwidth() != 2 or wav.getnchannels() != 2:
                raise ValueError("expected a stereo 16-bit PCM recording")
            rate = wav.getframerate()
            pcm = wav.readframes(rate)
        floats = bytearray()
        for (v,) in struct.iter_unpack("<h", pcm):
            floats.extend(struct.pack("<f", v / 32768.))
        records += compare(stock, selected, STEREO, SEVEN_ONE, "win_size=2048:angle=120:focus=0.3",
                           length=len(pcm) // 4, rate=rate, source=floats)
        cases += 1
    exceptional = 0
    for layout in (STEREO, TWO_ONE, THREE, FIVE_SIDE, FIVE_ONE_SIDE, FIVE_ONE):
        channels = layout.bit_count()
        data = bytearray(samples(channels, 1539, 12000))
        for ch in range(channels):
            raw = (0xff800000 if ch & 1 else 0x7fc00000) | (ch + 1) * 73
            for n in range(541 + ch, 953, 53 + ch):
                struct.pack_into("<I", data, (n * channels + ch) * 4, raw)
        graph = f"surround=chl_in={hex(layout)}:chl_out=7.1:win_size=1024:angle=115:focus=.125:smooth=.375"
        runs = [run(exe, layout, graph, 1539, 12000, "f32le", 2, data) for exe in (stock, selected)]
        if any(r.returncode for r in runs) or runs[0].stdout != runs[1].stdout:
            raise ValueError(f"{graph}: different PCM with channel-specific NaN payloads")
        exceptional += 1
    for layout, bad in ((STEREO, "chl_out=0x7ff"), (FIVE_SIDE, "chl_out=stereo"),
                        (4, "chl_out=7.1"), (STEREO, "lfe_low=250:lfe_high=200")):
        graph = f"surround=chl_in={hex(layout)}:{bad}"
        control, candidate = (run(exe, layout, graph, 9, 12000, "f32le", 1) for exe in (stock, selected))
        if not control.returncode or candidate.returncode != control.returncode or control.stdout or candidate.stdout:
            raise ValueError(f"{graph}: unequal rejection")
    print(f"{cases} configurations, {cases * 2} identical PCM/FRAMECRC outputs, {records} frame records, "
          f"{exceptional} exceptional PCM outputs, 4 refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--recording", type=Path, help="also compare one second of stereo 16-bit PCM WAV")
    args = parser.parse_args()
    check(args.stock, args.selected, args.recording)
