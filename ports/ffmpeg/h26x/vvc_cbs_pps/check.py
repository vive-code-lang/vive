"""Compare VVC picture parameter sets, their derived partitions and edited pictures."""
import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.hevc_cbs.check import compile_options
from h26x.tests.vvc_conformance import decoded_references, rewrite, streams
from qoi_upstream_check import link_line


def program(build, out, tag, cc):
    obj, exe = out / (tag + ".o"), out / tag
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src", "-I", HERE,
                    "-I", HERE.parent / "cbs", *compile_options(build), "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def records(sources):
    tape, pps = [], 0
    for path in sources:
        tape.append(struct.pack(">BI", 255, 0))
        seen = set()
        for nal in re.split(rb"\x00\x00+\x01", path.read_bytes())[1:]:
            kind = nal[1] >> 3
            if kind not in (14, 15, 16):
                continue
            data = nal.rstrip(b"\x00").replace(b"\x00\x00\x03", b"\x00\x00")
            if data in seen:
                continue
            seen.add(data)
            tape.append(struct.pack(">BI", kind, len(data)) + data)
            pps += kind == 16
    return b"".join(tape), pps


def geometry_results(program):
    cases = {}
    for mode in ("wide", "rectangles"):
        output = subprocess.check_output([program, mode], text=True)
        for row in output.splitlines():
            name, separator, observed = row.partition(": ")
            if separator and name in ("window", "rows", "rectangles", "repeated", "zero-write"):
                cases[name] = observed
    return cases


def check(stock, checked, samples, cc, corrected_native=None):
    for build, enabled in ((stock, False), (checked, True)):
        symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h266.o"], text=True).split()
        if ("vive_vv_pps" in {x.lstrip("_") for x in symbols}) != enabled:
            raise ValueError(f"VVC PPS registration differs in {build}")
    paths = streams(samples)
    tape, count = records(paths)
    with tempfile.TemporaryDirectory() as temp:
        w = Path(temp)
        original = program(stock, w, "stock", cc)
        candidate = program(checked, w, "checked", cc)
        expected = {
            "window": "read=0 consumed=240/240 rows=0/1 window=-65000,-33001,-70000,-67003 write=0 identical=1",
            "rows": "read=0 consumed=376/376 rows=256/257 window=0,0,0,0 write=0 identical=1",
            "rectangles": "read=0 consumed=104/104 tile=0,1,2 slices=3 write=0 identical=1",
            "repeated": "read=-1094995529 consumed=74/104",
            "zero-write": "status=-1094995529 emitted=74",
        }
        observed = geometry_results(candidate)
        if observed != expected:
            raise ValueError(f"Surface PPS geometry or partial cursor differs: {observed}")
        original_cases = geometry_results(original)
        for name, value in original_cases.items():
            print(f"Original native {name}: {value}")
        if corrected_native:
            control = program(corrected_native, w, "native", cc)
            if geometry_results(control) != expected:
                raise ValueError("corrected native PPS differs from the checked parser and writer")
            print("Corrected native and Surface match on signed windows, 257 tile rows and rectangular slice geometry")
        a, b = [subprocess.check_output([exe], input=tape) for exe in (original, candidate)]
        if not count or not a or a != b:
            at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            raise ValueError(f"PPS cursor/fields differ at {at}: {a[max(0,at-70):at+70]!r} != {b[max(0,at-70):at+70]!r}")
        print(f"{count} real PPS configurations, {len(a)} partial-cursor, trace, writer and field-state bytes match")
        edited = w / "edited"
        rewrite(stock, checked, samples, edited)
        decoded_references(checked, edited, w)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--corrected-native", type=Path, help="native FFmpeg with the private PPS field widths corrected")
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc,
          a.corrected_native.resolve() if a.corrected_native else None)
