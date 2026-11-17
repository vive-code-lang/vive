"""Compare the FLAC frame lifecycle with the pinned FFmpeg callback under injected failures."""
import argparse
import difflib
from pathlib import Path
import shlex
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"


def check(stock, native, cc, work):
    src = (stock / "src").resolve()
    unit = (src / "libavcodec/flacenc.c").read_text()
    first = unit.index("static int flac_encode_frame(")
    last = unit.index("\n}", first) + len("\n}")
    (work / "stock_frame.inc").write_text(unit[first:last] + "\n")
    module = HERE / "frame.vive"
    roots = ("flac_enc_packet", "flac_enc_digest")
    names = [item for root in roots for item in (root, "vive_" + root)]
    subprocess.run([native, "export-many", module, work, *names,
                    "--trust-foreign-module", module], check=True)
    make = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                if "=" in line)
    exe = work / "frame-oracle"
    subprocess.run([cc, "-O2", "-I", CORE / "runtime", "-I", stock, "-I", src,
                    "-I", HERE, "-I", work, "-include", HERE / "frame_bridge.h",
                    HERE / "frame_oracle.c", *(work / ("vive_" + root + ".c") for root in roots),
                    stock / "libavcodec/libavcodec.a",
                    stock / "libavutil/libavutil.a", *shlex.split(make["EXTRALIBS-avcodec"]),
                    *shlex.split(make["EXTRALIBS-avutil"]), "-o", exe], check=True)
    stock_trace = subprocess.check_output([exe, "stock"], text=True)
    surface_trace = subprocess.check_output([exe, "surface"], text=True)
    shared, extra = surface_trace.split("case 8.0", 1)
    if stock_trace != shared:
        raise AssertionError("".join(difflib.unified_diff(stock_trace.splitlines(True),
                                                          shared.splitlines(True),
                                                          fromfile="stock", tofile="Surface")))

    # The checked preparation and packet writer can refuse a buffer that the
    # stock private stages assume has been admitted. No packet is published.
    for case, (events, status) in zip(extra.split("case 9.0"), [(" prepare=600", -54),
                                      (" prepare=600 model=0 reserve=150 write", -53)], strict=True):
        trace, state = case.split(" -> ")
        assert trace == events and state.startswith(f"{status},0; frames=4294967295 samples=1099511627776 ")
    subprocess.run([exe, "digest"], check=True)
    print("10 stock-matched frame/flush transitions, 2 checked buffer refusals and 6 PCM digest layouts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="a configured, built stock FFmpeg directory")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.native.resolve(), args.cc, Path(tmp))
