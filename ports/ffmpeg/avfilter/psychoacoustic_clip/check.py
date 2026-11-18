"""Compare registered psychoacoustic clipping across FFT sizes, peak levels and runtime options."""
import argparse
from pathlib import Path
import math
import struct
import subprocess
import tempfile
from avfilter.pcm_graph import render_pcm


def samples(channels, count):
    def sample(i, ch):
        return 2.8 * math.sin(i * .731 + ch) + 1.4 * math.cos(i * .043 + .31 * ch) if i % 41 else 3.2 - ch
    return b"".join(struct.pack("<f", sample(i, ch)) for i in range(count) for ch in range(channels))


def check(stock, selected):
    cases = [
        (48000, 1, 64, 768, "apsyclip"),
        (48000, 2, 17, 897, "apsyclip=clip=.67:iterations=1:level=1:level_in=.891:level_out=.72"),
        (64000, 6, 77, 1536, "apsyclip=clip=.43:adaptive=.91:iterations=9:diff=1"),
        (192000, 2, 199, 3072, "apsyclip=clip=.51:adaptive=0:iterations=20:level=1"),
        (32000, 2, 37, 831, "apsyclip=iterations=3:enable='not(between(n,3,6))'"),
        (8000, 2, 31, 677, "asendcmd=c='0.016 apsyclip@p iterations 1;0.032 apsyclip@p diff 1;"
                          "0.047 apsyclip@p clip .35',apsyclip@p=iterations=7"),
        (44100, 3, 9, 39, "apsyclip=level=1:diff=1"),
    ]
    outputs = frames = refused = 0
    for rate, channels, packet, count, options in cases:
        data = samples(channels, count)
        graph = f"asetnsamples=n={packet}:p=0,{options}"
        for mux in ("f32le", "framecrc"):
            a, b = [render_pcm(exe, data, "f32le", rate, channels, graph, mux, threads=4) for exe in (stock, selected)]
            if a.returncode or b.returncode:
                raise ValueError(f"{options}: {a.stderr.decode()} {b.stderr.decode()}")
            if a.stdout != b.stdout:
                at = next((i for i, pair in enumerate(zip(a.stdout, b.stdout)) if pair[0] != pair[1]),
                          min(len(a.stdout), len(b.stdout)))
                raise ValueError(f"{options} {rate}/{channels}ch: {mux} differs at byte {at}/{len(a.stdout)}")
            if mux == "f32le" and len(a.stdout) != len(data):
                raise ValueError(f"{options}: lost samples")
            if mux == "framecrc":
                frames += sum(row.startswith(b"0,") for row in a.stdout.splitlines())
            outputs += 1
    for options, auto in (("apsyclip=iterations=21", True), ("apsyclip=clip=0", True),
                          ("apsyclip=adaptive=-1", True), ("aformat=sample_fmts=flt,apsyclip", False)):
        a, b = [render_pcm(exe, samples(2, 34), "f32le", 48000, 2, options, "f32le", auto=auto)
                for exe in (stock, selected)]
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{options}: expected matching refusal")
        refused += 1
    print(f"{outputs} exact PCM/FRAMECRC outputs, {frames} frame records and {refused} refusals")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("--api", action="store_true", help="verify held inputs, live updates and short EOF against a padded reference")
    args=parser.parse_args()
    check(args.stock,args.selected)
    if args.api:
        from avfilter.linked_tests import linked_tests
        source = Path(__file__).resolve().with_name("check_frame.c")
        with tempfile.TemporaryDirectory() as scratch:
            binaries = []
            for name, exe in (("stock", args.stock), ("vive", args.selected)):
                binary, = linked_tests(exe.resolve().parent, Path(scratch) / name, [source])
                binaries.append(binary)
            stock, selected = binaries
            ordinary = subprocess.check_output([stock])
            if len(ordinary) != 4 * 192 * 4 or any(ordinary != subprocess.check_output(cmd)
                    for cmd in ([selected], [selected, "updated"])):
                raise ValueError("different retained output, rounding or runtime iteration count")
            padded = subprocess.check_output([stock, "padded"])
            if len(padded) != 4 * 139 * 4 or padded != subprocess.check_output([selected, "tail"]):
                raise ValueError("short final frame differs from the zero-padded stock clipper")
        print("12 retained frames verified across four rounding modes, live iteration updates and short EOF")
