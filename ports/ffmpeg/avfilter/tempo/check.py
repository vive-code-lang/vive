"""Compare the registered WSOLA filter's PCM, timestamps, commands and drain."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile

from upstream.api_client import build_test_client

HERE = Path(__file__).resolve().parent
SAMPLES = {"u8": ("B", 8), "s16le": ("h", 16), "s32le": ("i", 32),
           "f32le": ("f", 32), "f64le": ("d", 64)}


def signal(fmt, channels, count):
    code, bits = SAMPLES[fmt]
    values = []
    for i in range(count):
        for ch in range(channels):
            level = .89 if (i // 47) % channels == ch else .24
            wave = level * (.6 * math.sin(i * (ch + 1) * .047) + .24 * math.cos(i * .001 * (i % 41))
                            + ((i * 97 + ch * 71) % 73 - 36) / 250)
            if i % 237 == 13:
                wave = -1 if ch % 2 else 1
            if code in "fd":
                values.append(wave)
            elif code == "B":
                values.append(round(127.5 + 127.5 * wave))
            else:
                values.append(round(((1 << (bits - 1)) - 1) * wave))
    return struct.pack(f"<{len(values)}{code}", *values)


def render(exe, data, fmt, channels, rate, step, options, sink):
    graph = f"asetnsamples=n={step}:p=0,asetpts=PTS+73,{options}"
    return subprocess.run([exe, "-hide_banner", "-nostdin", "-nostats", "-v", "error", "-copyts",
                           "-filter_threads", "1", "-f", fmt, "-ar", str(rate), "-ac", str(channels),
                           "-i", "pipe:0", "-af", graph, "-enc_time_base:a", "filter",
                           "-c:a", "pcm_"+fmt, "-f", sink, "pipe:1"], input=data, capture_output=True)


def compare(stock, candidate):
    streams = frames = samples = 0
    cases = [(fmt, 2, 8000, step, 5173, f"atempo={tempo}") for fmt in SAMPLES
             for tempo,step in ((.5, 211), (1.731, 137))]
    cases += [("f32le", 2, 48, 13, 193, "atempo=1.369"),
              ("f64le", 2, 96, 17, 247, "atempo=.747"),
              ("s16le", 1, 8000, 127, 41, "atempo=1"),
              ("s32le", 3, 11025, 379, 5009, "atempo=1"),
              ("f32le", 5, 48000, 801, 9369, "atempo=2.5"),
              ("u8", 8, 8000, 91, 3499, "atempo=.897"),
              ("f64le", 2, 8000, 723, 133121, "atempo=100"),
              ("s16le", 2, 44100, 997, 11359, "atempo=2,atempo=.75"),
              ("f64le", 2, 8000, 79, 4763,
               "asendcmd=c='0.15 atempo@A tempo 0.75;0.39 atempo@A tempo 1.8',atempo@A=1.2")]
    for fmt, channels, rate, step, count, graph in cases:
        data = signal(fmt, channels, count)
        for sink in (fmt, "framecrc"):
            a,b = (render(exe,data,fmt,channels,rate,step,graph,sink) for exe in (stock,candidate))
            for result in (a,b):
                if result.returncode:
                    raise ValueError(f"{fmt} {graph}: {result.returncode} {result.stderr[-600:]!r}")
            if a.stdout != b.stdout:
                i = next((j for j,(x,y) in enumerate(zip(a.stdout,b.stdout)) if x != y),
                         min(len(a.stdout),len(b.stdout)))
                raise ValueError(f"{fmt}/{sink} {graph} at {rate}Hz/{channels}ch/step {step}: "
                                 f"first mismatch at byte {i}, lengths {len(a.stdout)}/{len(b.stdout)}")
            if sink == fmt:
                if not b.stdout and count > 1000:
                    raise ValueError(f"{fmt} {graph}: missing output")
                samples += len(b.stdout) // (SAMPLES[fmt][1]//8)
            else:
                frames += sum(line.startswith(b"0,") for line in b.stdout.splitlines())
            streams += 1
    for arg in (".49", "100.01", "unknown"):
        pair = [render(exe,signal("s16le",1,91),"s16le",1,8000,91,"atempo="+arg,"s16le")
                for exe in (stock,candidate)]
        if not pair[0].returncode or pair[0].returncode != pair[1].returncode or any(r.stdout for r in pair):
            raise ValueError(f"atempo={arg} refusal changed")
    print(f"atempo: {streams} matching PCM/FRAMECRC outputs, {samples} samples, {frames} frames, three refused tempos")


def native(stock, candidate):
    outputs = []
    with tempfile.TemporaryDirectory() as scratch:
        for exe in (stock,candidate):
            binary = build_test_client(exe.resolve().parent, HERE/"live.c", Path(scratch)/"tempo-graph")
            outputs.append(subprocess.check_output([binary]))
    if not outputs[0] or outputs[0] != outputs[1]:
        a,b = (data.splitlines() for data in outputs)
        i = next((j for j,(x,y) in enumerate(zip(a,b)) if x != y), min(len(a),len(b)))
        raise ValueError(f"atempo graph record {i}: {a[i:i+1]} / {b[i:i+1]}")
    print(f"atempo: {len(outputs[0].splitlines())} matching public graph records for packed formats, "
          "changing frame sizes and tempos, PTS, metadata, input release and EOF")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--native", action="store_true")
    args = p.parse_args()
    compare(args.stock,args.candidate)
    if args.native:
        native(args.stock,args.candidate)
