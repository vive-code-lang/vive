"""Compare the registered spectral dynamic range controller and its frame clock."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile
from avfilter.pcm_graph import render_pcm


def samples(channels, count):
    return b"".join(struct.pack("<f", math.sin(.137 * (ch + 1) * n) * (.2 + .5 * (n % 71) / 71) +
                                .32 * math.cos(.018 * n + ch)) for n in range(count) for ch in range(channels))


def check(stock, selected):
    cases = [
        (48000, 1, 64, 512, "adrc"),
        (48000, 2, 19, 751, "adrc=transfer='p*0.83':attack=6.37:release=17.5"),
        (50001, 6, 77, 1523, "adrc=transfer='p+6*sin(f/sr)+ch/nb_channels':channels=FL+LFE"),
        (100001, 2, 229, 2563, "adrc=transfer='if(lt(f,19000),p-12,p+1)':attack=1:release=2000"),
        (32000, 2, 17, 1033, "adrc=transfer='p+10*cos(t+sn/sr)':enable='not(between(n,3,7))'"),
        (8000, 2, 31, 600, "asendcmd=c='0.018 adrc@d transfer p-10;0.041 adrc@d attack 9;"
                         "0.052 adrc@d channels FR',adrc@d=transfer=p+3"),
        (48000, 2, 3, 19, "adrc=attack=1:release=5"),
    ]
    outputs = records = refused = 0
    for rate, channels, packet, count, options in cases:
        data = samples(channels, count)
        graph = f"asetnsamples=n={packet}:p=0,{options}"
        for mux in ("f32le", "framecrc"):
            a, b = [render_pcm(exe, data, "f32le", rate, channels, graph, mux, threads=4) for exe in (stock, selected)]
            if a.returncode or b.returncode:
                raise ValueError(f"{options}: {a.stderr.decode()} {b.stderr.decode()}")
            if a.stdout != b.stdout:
                first = next((i for i, pair in enumerate(zip(a.stdout, b.stdout)) if pair[0] != pair[1]),
                             min(len(a.stdout), len(b.stdout)))
                raise ValueError(f"{options}, {mux}: different output at {first}/{len(a.stdout)}")
            if mux == "f32le" and len(a.stdout) != len(data):
                raise ValueError(f"{options}: missing final samples")
            if mux == "framecrc":
                records += sum(row.startswith(b"0,") for row in a.stdout.splitlines())
            outputs += 1
    for options, auto in (("adrc=transfer=bogus", True), ("adrc=release=.1", True), ("adrc=attack=1001", True),
                          ("aformat=sample_fmts=flt,adrc", False)):
        a, b = [render_pcm(exe, samples(2, 128), "f32le", 48000, 2, options, "f32le", auto=auto)
                for exe in (stock, selected)]
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{options}: expected matching refusal")
        refused += 1
    print(f"{outputs} matching PCM/FRAMECRC outputs, {records} frame records and {refused} refusals")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("stock", type=Path)
    args.add_argument("selected", type=Path)
    args.add_argument("--api", action="store_true", help="check held inputs, rounding, rejected commands and exact-size tails")
    parsed = args.parse_args()
    check(parsed.stock, parsed.selected)
    if parsed.api:
        from avfilter.linked_tests import linked_tests
        source = Path(__file__).resolve().with_name("check_frame.c")
        with tempfile.TemporaryDirectory() as scratch:
            binaries = []
            for name, exe in (("stock", parsed.stock), ("vive", parsed.selected)):
                binary, = linked_tests(exe.resolve().parent, Path(scratch) / name, [source])
                binaries.append(binary)
            stock, vive = binaries
            expected = subprocess.check_output([stock])
            for args in ([vive], [vive, "refused"]):
                if len(expected) != 4 * 192 * 4 or expected != subprocess.check_output(args):
                    raise ValueError("different retained output, or a refused transfer replaced the active expression")
            reference = subprocess.check_output([stock, "padded"])
            if len(reference) != 4 * 139 * 4 or reference != subprocess.check_output([vive, "tail"]):
                raise ValueError("exact-size terminal frame differs from zero-padded stock")
        print("12 retained input comparisons verified rounding, exact-size tails and refused transfer updates")
