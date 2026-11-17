"""Compare the x86 planar window after initializing its unwritten stack word."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from ports.ffmpeg.upstream.registered_client import link_client, registered_object


def padding_object(stock, work):
    rel = Path("libavcodec/x86/mpegaudiodsp.c")
    source = (stock / "src" / rel).read_text()
    original = "sumc[ 0] = 0;"
    assert source.count(original) == 1
    output = work / "mpa-sse-padding.c"
    output.write_text(source.replace(original, "sumc[ 0] = sumc[16] = 0;"))
    return registered_object(stock, rel, output, output.with_suffix(".o"))


def compare(stock, work):
    obj = padding_object(stock, work)
    exe = link_client(stock, HERE / "check.c", work / "mpa-sse-padding", [obj])
    path = work / "padding-zero.rows"
    with path.open("wb") as stream:
        subprocess.run([exe], stdout=stream, check=True)
    stock_rows = path.read_bytes().splitlines()
    checked_rows = (work / "checked.rows").read_bytes().splitlines()
    equal = stock_rows == checked_rows and bool(stock_rows)
    (work / "padding-control.json").write_text(json.dumps({
        "observation": "Stock SSE window with sumc[16] initialized to zero",
        "stock_rows": len(stock_rows), "checked_rows": len(checked_rows), "equal": equal,
    }, indent=2) + "\n")
    return equal


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True, help="directory written by check.py")
    args = parser.parse_args()
    sys.exit(not compare(args.stock.resolve(), args.work.resolve()))
