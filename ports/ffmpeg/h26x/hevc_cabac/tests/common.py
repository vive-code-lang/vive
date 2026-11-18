"""Compare CABAC results and state after every AVC/HEVC/VVC arithmetic operation."""
import argparse
import json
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
    gc = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"
    flags = ["-DUNCHECKED_BITSTREAM_READER=1"] if unchecked else []
    flags.extend("-I" + str(lib.parent) for lib in archive)
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "common.mk",
                    f"CHECK_SOURCE={source}", f"CHECK_BIN={output}", f"CHECK_GC={gc}",
                    f"CHECK_LIB={' '.join(map(str, archive))}", f"CHECK_CPPFLAGS={' '.join(flags)}", output],
                   cwd=build, check=True)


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


def transform_contexts(stock, vive, work):
    traces = []
    for name, build in (("stock", stock), ("surface", vive)):
        client = work / ("transform-" + name)
        compile_client(HERE / "transform_context.c", build, client,
                       [vive.parent / "link/libvive_hevc_cabac.a"])
        traces.append(subprocess.run([client], check=True, capture_output=True))
    expected, actual = traces
    rows = int(expected.stderr)
    if expected.stdout != actual.stdout or expected.stderr != actual.stderr:
        width = len(expected.stdout) // rows
        offset = next((i for i, (a, b) in enumerate(zip(expected.stdout, actual.stdout)) if a != b),
                      min(len(expected.stdout), len(actual.stdout)))
        raise AssertionError(("HEVC transform CABAC state", offset // width, offset % width))
    return rows


def check(stock, vive, work):
    original = work / "arithmetic"
    compile_client(HERE.parent / "check.c", stock, original, [vive.parent / "link/libvive_hevc_cabac.a"])
    arithmetic = subprocess.check_output([original], text=True).strip()
    return {"arithmetic": arithmetic, "transform_contexts": transform_contexts(stock, vive, work),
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
    print(result["transform_contexts"], "HEVC transform-context states matched")
    for mode in ("configured", "unchecked"):
        totals = result[mode].values()
        print(f"{mode}: {sum(x['calls'] for x in totals)} operations, "
              f"{sum(x['at_or_past_end'] for x in totals)} at or past the nominal end")
