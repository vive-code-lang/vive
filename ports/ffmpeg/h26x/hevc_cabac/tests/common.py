"""Compare CABAC results and state after every AVC/HEVC/VVC arithmetic operation."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
OPS = ("init", "decision", "bypass", "bypass_sign", "terminate", "skip", "vvc")
FIELDS = "run step operation result low range start cursor end state prob10 prob14 shift0 shift1".split()
ROW = struct.Struct("=" + "i" * len(FIELDS))


def compile_client(source, build, output, archive, *, unchecked=False):
    src = build / "src"
    cc = os.environ.get("CC", "cc")
    gc = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"
    cmd = [cc, "-std=c11", "-O2", "-ffunction-sections", "-fdata-sections", "-DHAVE_AV_CONFIG_H",
           "-I", build, "-I", src, "-I", src / "libavcodec", "-I", build.parent / "link"]
    if unchecked:
        cmd.append("-DUNCHECKED_BITSTREAM_READER=1")
    subprocess.run([*cmd, source, build / "libavcodec/cabac.o", *archive,
                    build / "libavutil/libavutil.a", "-lm", "-pthread", gc, "-o", output], check=True)


def compare_traces(stock, vive, work, unchecked):
    archive = vive.parent / "link/libvive_hevc_cabac.a"
    runs = []
    for build, libs, name in [(stock, [], "stock"), (vive, [archive], "vive")]:
        client = work / name
        compile_client(HERE / "common.c", build, client, libs, unchecked=unchecked)
        runs.append(subprocess.run([client], capture_output=True, check=True))
    expected, actual = runs
    if actual.stdout != expected.stdout:
        for a, b in zip(ROW.iter_unpack(expected.stdout), ROW.iter_unpack(actual.stdout), strict=True):
            if a != b:
                diff = {f: (x, y) for f, x, y in zip(FIELDS, a, b, strict=True) if x != y}
                raise AssertionError(("unchecked" if unchecked else "configured", OPS[a[2]], a[:2], diff))
    if actual.stderr != expected.stderr:
        raise AssertionError(("operation counts", expected.stderr, actual.stderr))
    counters = [tuple(map(int, line.split())) for line in expected.stderr.splitlines()]
    return dict(zip(OPS, ({"calls": n, "at_or_past_end": e} for n, e in counters), strict=True))


def check(stock, vive, work):
    original = work / "arithmetic"
    compile_client(HERE.parent / "check.c", stock, original, [vive.parent / "link/libvive_hevc_cabac.a"])
    arithmetic = subprocess.check_output([original], text=True).strip()
    return {"arithmetic": arithmetic,
            "configured": compare_traces(stock, vive, work, unchecked=False),
            "unchecked": compare_traces(stock, vive, work, unchecked=True)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = check(args.stock.resolve(), args.vive.resolve(), Path(tmp))
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result["arithmetic"])
    for mode in ("configured", "unchecked"):
        totals = result[mode].values()
        print(f"{mode}: {sum(x['calls'] for x in totals)} operations, "
              f"{sum(x['at_or_past_end'] for x in totals)} at or past the nominal end")
