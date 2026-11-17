"""Check the registered crystalizer's four layouts, history and live controls."""
import argparse
from pathlib import Path
import math
import struct
import subprocess
import tempfile


def audio(fmt, channels, special):
    wide = fmt == "f64"
    word = "d" if wide else "f"
    width = struct.calcsize(word)
    data = bytearray()
    for n in range(101):
        for ch in range(channels):
            x = (math.sin(.39 * n + ch) - math.cos(n * .133 + ch)) * 1.21
            bits = struct.pack("<" + word, x)
            if n in (4, 23, 71):
                bits = ((1 << (8 * width - 1)) | int(n != 4)).to_bytes(width, "little")
            if special and n == 48:
                raw = (0x7ff8000000000017 if wide else 0x7fc00017) | ch
                bits = raw.to_bytes(width, "little")
            data.extend(bits)
    return bytes(data)


def run(exe, fmt, channels, graph, data, mux, *, threads=1, auto=True):
    args = [exe, "-nostdin", "-v", "error", "-filter_threads", str(threads)]
    if not auto:
        args.append("-noauto_conversion_filters")
    args.extend(["-f", fmt + "le", "-ar", "48000", "-ac", str(channels), "-i", "pipe:0",
                 "-af", graph, "-c:a", "pcm_" + fmt + "le", "-f", mux, "pipe:1"])
    return subprocess.run(args, input=data, capture_output=True)


def check(stock, selected):
    comparisons = frame_records = refusals = 0
    for fmt, layouts in (("f32", ("flt", "fltp")), ("f64", ("dbl", "dblp"))):
        for layout in layouts:
            for channels, size, control, special in (
                (1, 1, "crystalizer=i=2:c=0", False),
                (2, 7, "crystalizer=i=-0.37:c=1", True),
                (10, 16, "crystalizer=i=7.25:c=1:enable='not(between(n,2,4))'", True),
                (2, 5, "asendcmd=c='0.0005 crystalizer@v i -2.75;0.001 crystalizer@v c 0',"
                       "crystalizer@v=i=1.25:c=1", False),
                (2, 9, "crystalizer=i=-2.625:c=0", False),
            ):
                data = audio(fmt, channels, special)
                graph = f"aformat=sample_fmts={layout},asetnsamples=n={size}:p=0,{control}"
                for mux in (fmt + "le", "framecrc"):
                    expected, got = (run(exe, fmt, channels, graph, data, mux, threads=4)
                                     for exe in (stock, selected))
                    for result in (expected, got):
                        if result.returncode:
                            raise ValueError(f"{graph}: {result.stderr.decode()}")
                    if got.stdout != expected.stdout:
                        first = next((i for i, (a, b) in enumerate(zip(got.stdout, expected.stdout)) if a != b),
                                     min(len(got.stdout), len(expected.stdout)))
                        raise ValueError(f"{layout}, {channels} channels, {graph}, {mux}: mismatch at byte {first}")
                    if mux == "framecrc":
                        lines = [line for line in got.stdout.splitlines() if line.startswith(b"0,")]
                        if len(lines) != (101 + size - 1) // size:
                            raise ValueError(f"{graph}: unexpected frame boundaries")
                        frame_records += len(lines)
                    elif len(got.stdout) != len(data) or got.stdout == data:
                        raise ValueError(f"{graph}: expected {len(data)} transformed bytes")
                    comparisons += 1
    for option, auto in (("crystalizer=i=20", True), ("crystalizer=c=4", True),
                         ("aresample=osf=s16p,crystalizer,aresample=osf=flt", False)):
        results = [run(exe, "f32", 2, option, audio("f32", 2, False), "f32le", auto=auto)
                   for exe in (stock, selected)]
        if not results[0].returncode or results[1].returncode != results[0].returncode or any(r.stdout for r in results):
            raise ValueError(f"{option}: expected matching refusal")
        refusals += 1
    print(f"{comparisons} byte-identical PCM/FRAMECRC outputs, {frame_records} frame records, {refusals} refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--api", action="store_true", help="link the public AVFilter frame-ownership fixture")
    args = parser.parse_args()
    check(args.stock, args.selected)
    if args.api:
        from avfilter.linked_tests import linked_tests
        source = Path(__file__).resolve().with_name("check_frame.c")
        with tempfile.TemporaryDirectory() as tmp:
            outputs = []
            for exe in (args.stock, args.selected):
                binary, = linked_tests(exe.resolve().parent, Path(tmp), [source])
                outputs.append(subprocess.check_output([binary], text=True))
            if outputs[0] != outputs[1]:
                raise ValueError("different AVFrame ownership or status")
            print(outputs[1], end="")
