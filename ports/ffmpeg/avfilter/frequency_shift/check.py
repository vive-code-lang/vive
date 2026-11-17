"""Compare the two registered shifters' PCM, frame boundaries and option updates with stock FFmpeg."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import wave


def samples(kind, channels, n):
    random_bits = random.Random(931 + channels)
    data = bytearray()
    width = 4 if kind == "f" else 8
    signed = 1 << (8 * width - 1)
    inf = 0x7f800000 if width == 4 else 0x7ff0000000000000
    for i in range(n):
        for ch in range(channels):
            if n - 15 <= i < n - 6:
                words = (0, signed, 1, signed + 1, inf - 1, signed | (inf - 1),
                         inf, signed | inf, inf | (1 << (22 if width == 4 else 51)) | 29)
                data += words[(i + ch) % len(words)].to_bytes(width, "little")
            else:
                data += struct.pack("<" + kind, random_bits.uniform(-1.5, 1.5))
    return bytes(data)


def recording(path, kind):
    with wave.open(str(path)) as wav:
        if (wav.getsampwidth(), wav.getnchannels()) != (2, 2):
            raise ValueError("the recording must be stereo s16 PCM")
        wav.setpos(wav.getnframes() // 3)
        data = wav.readframes(1537)
        pcm = b"".join(struct.pack("<" + kind, value / 32768) for value, in struct.iter_unpack("<h", data))
        return pcm, wav.getframerate()


def run(exe, fmt, rate, channels, pcm, graph, dest, shared, scalar, convert=True):
    layout = {1: "mono", 2: "stereo", 10: "5.1.4"}[channels]
    args = [exe, "-nostdin", "-v", "error", "-filter_threads", "3", "-filter_complex_threads", "3"]
    if scalar:
        args += ["-cpuflags", "0"]
    if not convert:
        args += ["-noauto_conversion_filters"]
    args += ["-f", fmt, "-ar", str(rate), "-ch_layout", layout, "-i", "pipe:0"]
    if shared:
        framing, effect = graph.split("|")
        args += ["-filter_complex", framing + ",asplit[a][b];[b]anullsink;[a]" + effect + "[out]", "-map", "[out]"]
    else:
        args += ["-af", graph.replace("|", ",")]
    return subprocess.run([*args, "-c:a", "pcm_" + fmt, "-f", dest, "pipe:1"], input=pcm, capture_output=True)


def check(stock, selected, wav, scalar):
    outputs = records = commands = refusals = 0
    for name, shift in (("afreqshift", "-3753.125"), ("aphaseshift", "-0.7123")):
        for fmt, planar, kind in (("f32le", "fltp", "f"), ("f64le", "dblp", "d")):
            change = (f"asendcmd=c='0.003 {name} order 1;0.009 {name} shift {shift};"
                      f"0.014 {name} order 16;0.020 {name} level 0.25'")
            cases = [(name, 1, 48000, 29), (f"{name}=order=16:shift={shift}:level=.725", 10, 192000, 127),
                     (f"{name}=order=1:shift=1:enable='not(between(n,3,11))'", 2, 8000, 17),
                     (change + "," + name, 2, 44100, 23)]
            if wav:
                cases.append((f"{name}=order=11:shift={shift}", 2, None, 61))
            for effect, channels, rate, block in cases:
                data, rate = recording(wav, kind) if rate is None else (samples(kind, channels, 1537), rate)
                frames = len(data) // (struct.calcsize(kind) * channels)
                framing = f"aformat=sample_fmts={planar},asetnsamples=n={block}:p=0"
                graph = framing + "|" + effect
                for shared in (0, 1):
                    for dest in (fmt, "framecrc"):
                        both = [run(exe, fmt, rate, channels, data, graph, dest, shared, scalar) for exe in (stock, selected)]
                        a, b = both
                        for exe, value in zip((stock, selected), both):
                            if value.returncode:
                                raise ValueError(f"{exe} {effect}: {value.stderr.decode()}")
                        if a.stdout != b.stdout:
                            offset = next((i for i, pair in enumerate(zip(a.stdout, b.stdout)) if pair[0] != pair[1]),
                                          min(len(a.stdout), len(b.stdout)))
                            raise ValueError(f"{effect} {fmt} {dest} {shared=} byte {offset}: "
                                             f"{a.stdout[offset:offset+8].hex()} vs {b.stdout[offset:offset+8].hex()}")
                        if dest == fmt:
                            if len(b.stdout) != len(data) or b.stdout == data:
                                raise ValueError(f"unexpected PCM from {effect}")
                            if effect.startswith("asendcmd=") and not shared:
                                plain = run(stock, fmt, rate, channels, data, framing + "|" + name, fmt, 0, scalar)
                                if plain.returncode or plain.stdout == a.stdout:
                                    raise ValueError(f"runtime AVOptions did not affect {name}")
                                commands += 1
                        else:
                            count = sum(line.startswith(b"0,") for line in b.stdout.splitlines())
                            if count != (frames + block - 1) // block:
                                raise ValueError(f"unexpected frame boundaries for {effect}: {count}")
                            records += count
                        outputs += 1
            for bad, convert in ((f"{name}=order=0", True), (f"{name}=level=2", True), (name, False)):
                results = [run(exe, fmt, 48000, 2, samples(kind, 2, 37), bad, fmt, 0, scalar, convert)
                           for exe in (stock, selected)]
                if results[0].returncode == 0 or results[0].returncode != results[1].returncode or any(r.stdout for r in results):
                    raise ValueError(f"unexpected {bad} refusal")
                refusals += 1
    print(f"{outputs} identical public outputs, {records} matching frame records, "
          f"{commands} observable command sequences, {refusals} matching refusals")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--wav", type=Path)
    p.add_argument("--scalar", action="store_true")
    a = p.parse_args()
    check(a.stock, a.selected, a.wav, a.scalar)
