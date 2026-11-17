"""Compare VVC sequence parameter sets, inferred fields, cached video parameters and decoded output."""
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
    tape, sets = [], 0
    for path in sources:
        tape.append(struct.pack(">BI", 255, 0))
        seen = set()
        for nal in re.split(rb"\x00\x00+\x01", path.read_bytes())[1:]:
            kind = nal[1] >> 3
            if kind not in (14, 15):
                continue
            data = nal.rstrip(b"\x00").replace(b"\x00\x00\x03", b"\x00\x00")
            if data in seen:
                continue
            seen.add(data)
            tape.append(struct.pack(">BI", kind, len(data)) + data)
            sets += kind == 15
    return b"".join(tape), sets


def geometry_results(program):
    cases = {}
    for mode in ("wide", "rectangles"):
        output = subprocess.check_output([program, mode], text=True)
        for row in output.splitlines():
            name, separator, observed = row.partition(": ")
            if separator and name in ("window", "rows", "rectangles", "repeated", "zero-write"):
                cases[name] = observed
    return cases


def check(stock, checked, samples, cc, work):
    tape, count = records(streams(samples))
    for build, active in ((stock, False), (checked, True)):
        names = {x.lstrip("_") for x in subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h266.o"],
                                                                 text=True).split()}
        if ("vive_vv_sps" in names) != active:
            raise ValueError(f"unexpected SPS registration in {build}")
    blobs = []
    for build, label in ((stock, "stock"), (checked, "checked")):
        exe = program(build, work, label, cc)
        blobs.append(subprocess.check_output([exe], input=tape))
    a, b = blobs
    if not count or not a or a != b:
        at = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
        raise ValueError(f"SPS differs at {at}: stock {a[max(0,at-120):at+100]!r}, Surface {b[max(0,at-120):at+100]!r}")
    print(f"{count} real SPS configurations, {len(a):,} trace, partial-field, cursor and writer observation bytes match")
    edited = work / "edited"
    rewrite(stock, checked, samples, edited)
    decoded_references(checked, edited, work)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples"):
        p.add_argument(arg, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc, Path(temp))
