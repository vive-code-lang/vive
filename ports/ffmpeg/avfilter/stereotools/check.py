"""Compare the registered FFmpeg stereo matrix, delay and runtime options against stock."""
import argparse
import math
import struct
import subprocess
import tempfile

from pathlib import Path


def samples(count):
    return b"".join(struct.pack("<dd", math.sin(0.173 * n) * 1.3 + 0.125 * (n % 3),
                                math.cos(0.047 * n) - 0.078125 * (n % 5)) for n in range(count))


def run(exe, fmt, rate, channels, graph, destination, source, *, shared=False, strict=False):
    args = [exe, "-nostdin", "-v", "error", "-filter_threads", "1", "-filter_complex_threads", "1"]
    if strict:
        args += ["-noauto_conversion_filters"]
    args += ["-f", fmt, "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0"]
    if shared:
        framing, tail = graph.split(",", 1)
        args += ["-filter_complex", framing + ",asplit[main][copy];[main]" + tail + "[out];[copy]anullsink",
                 "-map", "[out]"]
    else:
        args += ["-af", graph]
    with tempfile.TemporaryFile() as data:
        data.write(source)
        data.seek(0)
        return subprocess.run([*args, "-c:a", "pcm_f64le", "-f", destination, "pipe:1"],
                              stdin=data, capture_output=True)


def check(stock, candidate):
    cases = []
    for mode in range(11):
        delay = (-1, 0, 1)[mode % 3] * 11.75
        options = (f"mode={mode}:slev=1.23:mlev=0.93:sbal=-0.32:mpan=0.24:base=-0.175:"
                   f"balance_in=0.41:balance_out=-0.58:bmode_in={mode % 3}:bmode_out={(mode + 1) % 3}:"
                   f"level_in=1.03:level_out=0.94:delay={delay}:phase=47.125:"
                   f"softclip={mode % 2}:sclevel=5.25:phasel={int(mode == 5)}:muter={int(mode == 7)}")
        cases.append((8000, 1151, 37, "stereotools=" + options, mode % 2 == 1))
    cases.extend([
        (44100, 4297, 193, "stereotools", False),
        (11025, 1919, 23, "stereotools=delay=-19.875:base=0.625:enable='not(between(n,5,13))'", True),
        (16000, 3199, 41, "asendcmd=c='0.028 stereotools mode 9;0.05 stereotools delay 15;"
         "0.09 stereotools phase 91',stereotools=mode=1:delay=-16:sclevel=2:softclip=1", True),
    ])
    outputs = frames = 0
    for rate, count, size, effect, shared in cases:
        graph = f"asetnsamples=n={size}:p=0,{effect}"
        source = samples(count)
        for destination in ("f64le", "framecrc"):
            oracle, tested = (run(exe, "f64le", rate, 2, graph, destination, source, shared=shared)
                              for exe in (stock, candidate))
            for result in (oracle, tested):
                if result.returncode:
                    raise ValueError(f"{effect} failed: {result.stderr.decode()}")
            if oracle.stdout != tested.stdout:
                i = next((i for i, pair in enumerate(zip(oracle.stdout, tested.stdout)) if pair[0] != pair[1]),
                         min(len(oracle.stdout), len(tested.stdout)))
                raise ValueError(f"{effect} {destination}: difference at byte {i}")
            if destination == "f64le":
                if effect.startswith("asendcmd"):
                    fixed = f"asetnsamples=n={size}:p=0," + effect[effect.index("',stereotools=") + 2:]
                    fixed_run = run(stock, "f64le", rate, 2, fixed, destination, source, shared=shared)
                    if fixed_run.returncode or fixed_run.stdout == oracle.stdout:
                        raise ValueError("runtime command did not change the stock signal")
                if len(tested.stdout) != len(source):
                    raise ValueError(f"{effect}: truncated PCM")
            else:
                observed = sum(s.startswith(b"0,") for s in tested.stdout.splitlines())
                if observed != (count + size - 1) // size:
                    raise ValueError(f"{effect}: unexpected frame count")
                frames += observed
            outputs += 1
    # Exercise signed zeros, subnormals, infinities and distinct signed quiet
    # and signaling NaNs in both speakers. A subtractive gain must preserve
    # which sample supplied the NaN payload when the host contracts a matrix.
    words = (0, 1, 0x8000000000000000, 0x8000000000000001,
             0x7fefffffffffffff, 0xffefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000,
             0x7ff800000000000a, 0xfff8000000000111, 0x7ff00000000000f1, 0x4000000000000000)
    signal = b"".join(struct.pack("<QQ", l, r) for l in words for r in words)
    for mode in range(11):
        for options in ("", ":phase=47.125:base=-0.175:sbal=-0.32:mpan=0.24:delay=-11.75"):
            graph = f"stereotools=mode={mode}{options}"
            oracle, tested = (run(exe, "f64le", 8000, 2, graph, "f64le", signal)
                              for exe in (stock, candidate))
            if oracle.returncode or tested.returncode or len(oracle.stdout) != len(signal) or oracle.stdout != tested.stdout:
                raise ValueError(f"{graph}: exceptional PCM bits differ")
            outputs += 1
    rejects = [("f32le", 2, "stereotools"), ("f64le", 1, "stereotools"),
               ("f64le", 2, "stereotools=mode=11"), ("f64le", 2, "stereotools=delay=-21")]
    for fmt, channels, graph in rejects:
        oracle, tested = (run(exe, fmt, 8000, channels, graph, "f64le", bytes(128), strict=True)
                          for exe in (stock, candidate))
        if not oracle.returncode or oracle.returncode != tested.returncode or oracle.stdout or tested.stdout:
            raise ValueError(f"{fmt} {channels} {graph}: mismatched refusal")
    print(f"{outputs} byte-identical outputs, {frames} frame records, {len(rejects)} matching refusals")


def fate(ffmpeg, source, reference):
    result = subprocess.run([ffmpeg, "-nostdin", "-v", "error", "-threads", "1", "-filter_threads", "1",
                             "-i", source, "-frames:a", "20", "-af", "aresample,stereotools=mlev=0.015625,aresample",
                             "-c:a", "pcm_s16le", "-bitexact", "-f", "framecrc", "pipe:1"],
                            capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.decode())
    if result.stdout != reference.read_bytes():
        raise ValueError(f"{ffmpeg}: upstream filter-stereotools FRAMECRC mismatch")
    print(f"{ffmpeg}: upstream FATE reference matched 20 frames")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--fate", nargs=2, type=Path, metavar=("LUCKYNIGHT_WAV", "REFERENCE"))
    args = p.parse_args()
    check(args.stock, args.candidate)
    if args.fate:
        for exe in (args.stock, args.candidate):
            fate(exe, *args.fate)
