"""Compare the exciter's nonlinear harmonic cascade, history and live controls."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile
from avfilter.pcm_graph import render_pcm


def audio(channels, count, special):
    data = bytearray()
    for n in range(count):
        for c in range(channels):
            value = .79 * math.sin(n * 1.17 + c) + .46 * math.cos((c + 1) * .381 * n)
            if n % 71 == 0:
                value = (0., -0., 1e-12, -1e-12, 1.5, -1.5)[c % 6]
            if special and n == 17:
                value = (float("nan"), float("inf"), float("-inf"))[c % 3]
            data.extend(struct.pack("<d", value))
    return data


def check(stock, selected):
    cases = [
        (48000, 1, 1, "aexciter", False),
        (44100, 2, 23, "aexciter=ceil=10000:listen=1:freq=5000:amount=3.5", False),
        (96000, 6, 71, "aexciter=drive=.1:blend=10:ceil=19500:amount=.53:level_in=2.62:level_out=.33", False),
        (48000, 3, 13, "aexciter=drive=10:blend=-10:ceil=20000:enable='not(between(n,7,17))'", False),
        (32000, 2, 27, "asendcmd=c='0.004 aexciter@e ceil 12000;0.009 aexciter@e blend -4.3;"
                       "0.012 aexciter@e listen 1;0.014 aexciter@e drive 3.71',aexciter@e=freq=3900", False),
        (48000, 6, 41, "aexciter=drive=4.37:blend=1.49:freq=7000:ceil=13500", True),
    ]
    outputs = frames = refusals = 0
    for rate, channels, packet, option, special in cases:
        data = audio(channels, 641, special)
        graph = f"asetnsamples=n={packet}:p=0,{option}"
        for mux in ("f64le", "framecrc"):
            a, b = [render_pcm(exe, data, "f64le", rate, channels, graph, mux) for exe in (stock, selected)]
            if a.returncode or b.returncode:
                raise ValueError(f"{graph}: {a.stderr.decode()} {b.stderr.decode()}")
            if a.stdout != b.stdout:
                at = next((i for i, pair in enumerate(zip(a.stdout, b.stdout)) if pair[0] != pair[1]),
                          min(len(a.stdout), len(b.stdout)))
                raise ValueError(f"{option}: {mux} mismatch at byte {at}")
            if mux == "framecrc":
                count = sum(line.startswith(b"0,") for line in a.stdout.splitlines())
                if count != (641 + packet - 1) // packet:
                    raise ValueError(f"{graph}: lost frames")
                frames += count
            elif len(a.stdout) != len(data):
                raise ValueError(f"{graph}: lost samples")
            outputs += 1
    for option, auto in (("aexciter=freq=100", True), ("aexciter=ceil=9998", True), ("aexciter=drive=11", True),
                         ("aformat=sample_fmts=dblp,aexciter", False)):
        a, b = [render_pcm(exe, audio(2, 7, False), "f64le", 48000, 2, option, "f64le", auto=auto)
                for exe in (stock, selected)]
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{option}: expected matching refusal")
        refusals += 1
    print(f"{outputs} exact PCM/FRAMECRC outputs, {frames} frame records and {refusals} refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--api", action="store_true", help="compare retained inputs under hardware rounding modes")
    args = parser.parse_args()
    check(args.stock, args.selected)
    if args.api:
        from avfilter.linked_tests import linked_tests
        source = Path(__file__).resolve().with_name("check_frame.c")
        with tempfile.TemporaryDirectory() as directory:
            binaries = []
            for name, exe in (("stock", args.stock), ("vive", args.selected)):
                binary, = linked_tests(exe.resolve().parent, Path(directory) / name, [source])
                binaries.append(binary)
            original, checked = (subprocess.check_output([binary]) for binary in binaries)
            if len(original) != 8 * 8 * 193 or original != checked:
                raise ValueError("different retained-frame output under hardware rounding")
            for binary in binaries:
                if subprocess.check_output([binary, "pending"]) != b"pending command FP exceptions: 0\n":
                    raise ValueError("a preconfiguration command ran the filter without a sample format")
            expected = subprocess.check_output([binaries[0], "explicit"])
            actual = subprocess.check_output([binaries[1], "deferred"])
            if len(expected) != 31 * 16 or actual != expected:
                raise ValueError("pending and initial options produced different stereo audio")
        print("8 retained-frame graphs in 4 rounding modes, pending command and deferred stereo setup matched")
