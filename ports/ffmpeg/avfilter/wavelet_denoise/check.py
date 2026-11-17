"""Compare registered wavelet denoising, timestamps, control changes and drain against FFmpeg."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile
from avfilter.pcm_graph import render_pcm
from upstream.api_client import build_test_client


def signal(channels, count):
    data = bytearray()
    state = 0xe4b15
    for i in range(count):
        for ch in range(channels):
            state = (state * 1664525 + 1013904223) & 0xffffffff
            noise = ((state >> 8) - 0x800000) * 2 ** (-28 + (i // 357 + ch) % 3)
            pulse = .91 if (i + ch * 13) % 541 == 0 else 0
            tone = .54 * math.sin(.0717 * i * (ch + 1)) if i % 831 < 411 else 0
            data += struct.pack("<d", noise + pulse + tone)
    return bytes(data)


def check(stock, candidate):
    waves = ("sym2", "sym4", "rbior68", "deb10", "sym10", "coif5", "bl3")
    cases = [(wave, 1 + i % 3, (512, 1001, 1024, 983, 2048, 701, 513)[i],
              (1, 2, 4, 10, 12, 6, 12)[i], 0, 0) for i, wave in enumerate(waves)]
    cases += [("bl3", 3, 512, 1, 1, 0), ("sym10", 3, 1025, 10, 1, 1),
              ("deb10", 2, 703, 4, 0, 1), ("rbior68", 2, 512, 5, 0, 0)]
    pairs = records = 0
    for i, (wave, ch, block, levels, capture, adaptive) in enumerate(cases):
        count = block * (3 + (i % 2)) + (19 + i if i != 5 else 0)
        rate = (8000, 22050, 44100, 48000)[i % 4]
        src = signal(ch, count)
        options = f"wavet={wave}:samples={block}:levels={levels}:sigma=.043:softness=2.7:percent=91:profile={capture}:adaptive={adaptive}"
        graph = f"asetnsamples=n={73+17*i}:p=0,asettb=1/90000,asetpts=PTS+137,"
        if i == 9:
            graph += "asendcmd=c='0.03 afwtdn profile 1;0.065 afwtdn softness .4;0.095 afwtdn percent 23',"
        if i == 10:
            options += ":enable='not(between(n,1,3))'"
        graph += "afwtdn=" + options
        for fmt in ("f64le", "framecrc"):
            a, b = [render_pcm(exe, src, "f64le", rate, ch, graph, fmt, threads=ch) for exe in (stock, candidate)]
            if a.returncode or b.returncode:
                raise ValueError(f"{wave} {a.returncode}/{b.returncode}: {a.stderr!r} {b.stderr!r}")
            if a.stdout != b.stdout:
                pos = next((j for j, (x, y) in enumerate(zip(a.stdout,b.stdout)) if x != y),
                           min(len(a.stdout), len(b.stdout)))
                raise ValueError(f"{wave} levels={levels} block={block} {fmt} byte {pos}, lengths {len(a.stdout)}/{len(b.stdout)}")
            if fmt == "framecrc":
                records += sum(row.startswith(b"0,") for row in a.stdout.splitlines())
            pairs += 1
    for setting in ["samples=511", "levels=13", "wavet=unknown"]:
        runs = [render_pcm(exe, bytes(128), "f64le", 16000, 1, "afwtdn=" + setting, "f64le")
                for exe in (stock, candidate)]
        if not runs[0].returncode or runs[0].returncode != runs[1].returncode or any(r.stdout for r in runs):
            raise ValueError(f"invalid option {setting}: {[r.returncode for r in runs]}")
    source = Path(__file__).with_name("live.c")
    with tempfile.TemporaryDirectory() as tmp:
        programs = [build_test_client(exe.resolve().parent, source, Path(tmp) / name)
                    for exe, name in ((stock, "stock"), (candidate, "checked"))]
        for mode in range(4):
            a, b = [subprocess.run([exe, str(mode)], capture_output=True, check=True) for exe in programs]
            if a.stdout != b.stdout or a.stderr != b.stderr:
                at = next((i for i,(x,y) in enumerate(zip(a.stdout,b.stdout)) if x != y), None)
                raise ValueError(f"held graph mode {mode}, PCM mismatch at byte {at}, metadata equal={a.stderr == b.stderr}")
        print("afwtdn: four identical held-frame graphs with profile commands, metadata and EOF")
    print(f"afwtdn: {pairs} exact PCM/framecrc comparisons, {records} frame timing records, 3 option refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
