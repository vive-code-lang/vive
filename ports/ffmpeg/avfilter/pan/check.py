"""Compare FFmpeg's registered panning filter across channel maps and gain matrices."""
from pathlib import Path
import argparse
import re
import struct
import subprocess


def source(layout):
    count = {"mono": 1, "stereo": 2, "5.1": 6}[layout]
    return [[(((sample * 9 + ch * 13) % 123) - 61) * 256 for ch in range(count)] for sample in range(37)]


def pack(frames):
    return b"".join(struct.pack("<h", item) for frame in frames for item in frame)


def run(exe, opt, layout, fmt, mode, data):
    graph = f"aformat=sample_fmts={fmt},asetnsamples=n=8:p=0,pan"
    if opt:
        graph += "=" + opt
    return subprocess.run([exe, "-nostdin", "-v", "verbose", "-filter_threads", "1",
                           "-f", "s16le", "-ar", "48000", "-ch_layout", layout, "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_s16le", "-f", mode, "pipe:1"],
                          input=data, capture_output=True)


def summaries(stderr):
    return re.findall(rb"(?m)(?:o\d+ = .*|Pure channel mapping detected:.*|Degenerate coefficients.*)$", stderr)


def check(stock, candidate):
    samples = records = 0
    cases = [
        ("stereo", "stereo|c0=c1|c1=c0", (1, 0)),
        ("stereo", "stereo|FR=FL|FL=FR", (1, 0)),
        ("stereo", "stereo|FR=FL", (None, 0)),
        ("stereo", "||stereo||c1=c0|||c0=c1||", (1, 0)),
        ("stereo", "mono|FC<0.5*FL-0.25*FR", None),
        ("stereo", "stereo|FL=0x1p-1*FR+0.5*FL|FR<3 FR-2 FL", None),
        ("stereo", "stereo|FL<0.0000001*FL|FR=FR", None),
        ("5.1", "stereo|FL<FL+0.5*FC+0.25*BL|FR<FR+0.5*FC+0.25*BR", None),
        ("5.1", "stereo|FR=BR|FL=BL", (4, 5)),
        ("stereo", "stereo|c0<0*c1|c1=c0", (None, 0)),
        ("stereo", "64C|c63<c0+c1", None),
        ("stereo", "stereo|c0<nan*c0|c1=c1", None),
        ("stereo", "stereo|c0=inf*c1|c1=c0", None),
        ("stereo", "stereo|c0<1e308*c0+1e308*c1|c1=c0", None),
    ]
    all_formats = ("u8", "u8p", "s16", "s16p", "s32", "s32p", "s64", "s64p", "flt", "fltp", "dbl", "dblp")
    for layout, options, route in cases:
        frames = source(layout)
        formats = all_formats if options in ("stereo|c0=c1|c1=c0", "mono|FC<0.5*FL-0.25*FR") else ("s16p",)
        for fmt in formats:
            for sink in ("s16le", "framecrc"):
                base, real = (run(exe, options, layout, fmt, sink, pack(frames)) for exe in (stock, candidate))
                for result in (base, real):
                    if result.returncode:
                        raise ValueError(f"{fmt} {options}: {result.stderr.decode()}")
                if (base.stdout != real.stdout or not real.stdout or
                        summaries(base.stderr) != summaries(real.stderr)):
                    raise ValueError(f"{fmt} {options}: different {sink} output or configured matrix")
                if sink == "framecrc":
                    lines = [line for line in real.stdout.splitlines() if line.startswith(b"0,")]
                    if len(lines) != 5:
                        raise ValueError(f"{fmt} {options}: unexpected frame boundaries")
                    records += len(lines)
                elif route is not None:
                    expect = pack([[(row[ch] if ch is not None else 0) for ch in route] for row in frames])
                    if real.stdout != expect:
                        raise ValueError(f"{fmt} {options}: incorrect channel selection")
                samples += 1
    failures = {
        "": "needs a channel layout",
        "|||": "Channel layout not specified",
        "stereo|ZZ=FL": "Expected out channel",
        "stereo|FC=FL": "does not exist",
        "stereo|c2=FL": "Invalid out channel",
        "stereo|c0=c0|c0=c1": "reference out channel",
        "stereo|c0/c1": "Syntax error after channel name",
        "stereo|c0=2*bad": "Expected in channel name",
        "stereo|c0=FL+c1": "mix named and numbered",
        "stereo|c0=c0+c0": "reference in channel",
        "stereo|c0=c1/c0": "Syntax error near",
        "65C|c0=c0": "supports a maximum",
    }
    for options, message in failures.items():
        base, real = (run(exe, options, "stereo", "s16p", "s16le", pack(source("stereo")))
                      for exe in (stock, candidate))
        if (not base.returncode or base.returncode != real.returncode or base.stdout or real.stdout
                or any(message.encode() not in result.stderr for result in (base, real))):
            raise ValueError(f"{options}: different error status or missing diagnostic {message}")
    print(f"pan: {samples} equal PCM/FRAMECRC outputs, {records} timing records, {len(failures)} matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
