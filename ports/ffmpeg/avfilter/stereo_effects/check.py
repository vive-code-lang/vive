"""Compare FFmpeg's registered stereo processors against the stock PCM and frame records."""
import argparse
import random
import struct
import subprocess
from pathlib import Path


def samples(wide=False):
    random_bits = random.Random(1181)
    sign, fraction = (1 << 63, 52) if wide else (1 << 31, 23)
    inf = sign - (1 << fraction)
    edges = [0, sign, 1, sign + 1, inf - 1, (sign | inf) - 1,
             inf, sign | inf, inf | (1 << (fraction - 1)) | 17, inf | 33]
    data = bytearray()
    for n in range(1027):
        if 934 <= n < 944:
            i = n - 934
            data.extend(struct.pack("<QQ" if wide else "<II", edges[i], edges[(i + 3) % len(edges)]))
        else:
            data.extend(struct.pack("<dd" if wide else "<ff", random_bits.uniform(-2, 2), random_bits.uniform(-3, 3)))
    return data


def run(exe, source, rate, graph, dest, shared=False, channels=2, fmt="f32le"):
    args = [exe, "-nostdin", "-v", "error", "-filter_threads", "1", "-filter_complex_threads", "1",
            "-f", fmt, "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0"]
    if shared:
        framing, effect = graph.split(",", 1)
        args += ["-filter_complex", framing + ",asplit[main][other];[main]" + effect + "[out];[other]anullsink",
                 "-map", "[out]"]
    else:
        args += ["-af", graph]
    return subprocess.run([*args, "-c:a", "pcm_" + fmt, "-f", dest, "pipe:1"],
                          input=source, capture_output=True)


def check(stock, selected):
    effects = [
        ("extrastereo", 44100, 23),
        ("extrastereo=m=-2.75:c=false:enable='not(between(n,3,7))'", 48000, 37),
        ("asendcmd=c='0.003 extrastereo m 0.375',extrastereo=c=0", 48000, 19),
        ("stereowiden", 44100, 257),
        ("stereowiden=delay=1.5:feedback=0.625:crossfeed=0.4375:drymix=1", 1000, 1),
        ("stereowiden=delay=1.75:enable='not(between(n,3,11))'", 11025, 7),
        ("asendcmd=c='0.003 stereowiden feedback 0.875',stereowiden=delay=1", 48000, 29),
        ("haas", 44100, 17),
        ("haas=middle_source=left:middle_phase=1:left_delay=0:right_delay=40", 11025, 73),
        ("haas=middle_source=right:left_balance=0.25:right_balance=-0.75:left_phase=1:right_phase=0", 8000, 19),
        ("haas=middle_source=side:level_in=1.125:level_out=2:side_gain=0.6:left_gain=0.45:right_gain=2.7", 8000, 128),
    ]
    outputs = records = 0
    for effect, rate, block in effects:
        wide = effect.startswith("haas")
        fmt = "f64le" if wide else "f32le"
        data = samples(wide)
        graph = f"asetnsamples=n={block}:p=0,{effect}"
        for shared in (False, True):
            for dest in (fmt, "framecrc"):
                control, candidate = (run(exe, data, rate, graph, dest, shared, fmt=fmt) for exe in (stock, selected))
                for result in (control, candidate):
                    if result.returncode:
                        raise ValueError(f"{graph}: {result.stderr.decode()}")
                if control.stdout != candidate.stdout:
                    offset = next((i for i, pair in enumerate(zip(control.stdout, candidate.stdout))
                                   if pair[0] != pair[1]), min(len(control.stdout), len(candidate.stdout)))
                    raise ValueError(f"{effect}, shared={shared}, {dest}: mismatch at byte {offset}")
                if dest == fmt:
                    if len(candidate.stdout) != len(data) or candidate.stdout == data:
                        raise ValueError(f"{graph}: missing transformed PCM")
                    if effect.startswith("asendcmd=") and not shared:
                        unchanged = graph.split(",", 1)[0] + "," + effect.split(",", 1)[1]
                        baseline = run(stock, data, rate, unchanged, dest, fmt=fmt)
                        if baseline.returncode or baseline.stdout == candidate.stdout:
                            raise ValueError(f"{graph}: runtime option update had no observable effect")
                else:
                    rows = [line for line in candidate.stdout.splitlines() if line.startswith(b"0,")]
                    if len(rows) != (1027 + block - 1) // block:
                        raise ValueError(f"{graph}: unexpected frame boundaries")
                    records += len(rows)
                outputs += 1
    for rate, graph in ((10, "stereowiden=delay=1"), (44100, "extrastereo=m=11"),
                        (44100, "stereowiden=crossfeed=1"), (44100, "haas=right_delay=41")):
        control, candidate = (run(exe, samples(), rate, graph, "f32le") for exe in (stock, selected))
        if control.returncode == 0 or control.returncode != candidate.returncode or control.stdout or candidate.stdout:
            raise ValueError(f"{graph} at {rate} Hz: unequal rejection")
    print(f"{outputs} identical outputs, {records} matching frame records, 4 matching refusals")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    args = p.parse_args()
    check(args.stock, args.selected)
