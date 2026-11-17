"""Compare every signedness mask, neighboring width and byte order with the real PCM mapper."""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from upstream.packages.pcm_id import package
from upstream.registered_client import compile_recipe, link_client, overlay, registered_object


def check(stock, work, native):
    rel = Path(package.caller + ".c")
    source = overlay(stock, work, package)
    cc = compile_recipe(stock, rel)[0]
    link = work / "link"
    archive = package.library(link, native, cc, CORE / "runtime")
    obj = registered_object(stock, rel, source, work / "utils.o", "-DCONFIG_LIBVIVE_PCM_ID=1", "-I" + str(link))
    old = link_client(stock, HERE / "api.c", work / "stock")
    new = link_client(stock, HERE / "api.c", work / "surface", [obj], [archive])
    native_ids = subprocess.check_output([old])
    assert subprocess.check_output([new]) == native_ids and len(native_ids) == 75 * 4 * 4 * 260 * 4
    counts = Counter(x for x, in struct.iter_unpack("<I", native_ids))
    return dict(calls=len(native_ids) // 4, distinct_ids=len(counts), unsupported=counts[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="stock FFmpeg 8.1.1 build")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as t:
        result = check(args.stock.resolve(), Path(t), args.native.resolve())
        print(json.dumps(result))
        if args.report:
            args.report.write_text(json.dumps(result, indent=2) + "\n")
