"""Exercise a zero FLAC prediction-order bound through stock and Surface FFmpeg."""
import argparse
from collections import Counter
from itertools import product
import math
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile


METHODS = ("estimation", "2level", "4level", "8level", "search", "log")


def call(program, arguments, data):
    return subprocess.run([program, "-v", "error", "-nostdin", *arguments],
                          input=data, capture_output=True)


def check_stock_lpc(build, cc):
    """Compile the original LPC implementation with its own stock dependencies."""
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from check_model import stock_compiler
    compiler, link = stock_compiler(build, cc)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "zero-order"
        subprocess.run([*compiler, "-O1", "-fsanitize=undefined", "-fno-sanitize-recover=undefined",
                        Path(__file__).with_name("zero_order_ubsan.c"), build / "src/libavcodec/lpc.c",
                        *link, "-o", exe], check=True)
        observed = subprocess.run([exe], capture_output=True, text=True)
    assert observed.returncode != 0 and "index -1 out of bounds" in observed.stderr, observed
    print(f"Stock UBSan exit {observed.returncode}\n{observed.stderr.strip()}")


def qualify(stock, checked):
    random_words = random.Random(917)
    signals = {
        "tone": [int(14000 * math.sin(i / 4.0)) for i in range(400)],
        "noise": [random_words.randrange(-32000, 32000) for _ in range(400)],
    }
    counts = Counter()
    for shape, values in signals.items():
        for predictor, method in product(("levinson", "cholesky"), METHODS):
            for low, high, frame, length in ((0, 8, 128, 400), (0, 0, 128, 400),
                                              (0, 2, 16, 35), (1, 8, 16, 19)):
                case = (shape, predictor, method, low, high, frame, length)
                pcm = struct.pack(f"<{length}h", *values[:length])
                encode = ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "pipe:0",
                          "-c:a", "flac", "-lpc_type", predictor, "-min_prediction_order", str(low),
                          "-max_prediction_order", str(high), "-prediction_order_method", method,
                          "-frame_size", str(frame), "-f", "flac", "pipe:1"]
                decode = ["-f", "flac", "-i", "pipe:0", "-f", "s16le", "pipe:1"]
                candidate = call(checked, encode, pcm)
                assert candidate.returncode == 0, (case, candidate.stderr)
                read = call(stock, decode, candidate.stdout)
                assert read.returncode == 0 and read.stdout == pcm, (case, read.stderr)
                upstream = call(stock, encode, pcm)
                if upstream.returncode != 0:
                    assert low == 0, (case, upstream.stderr)
                    counts["stock encoder failed"] += 1
                else:
                    read = call(stock, decode, upstream.stdout)
                    if read.returncode or read.stdout != pcm:
                        assert low == 0, (case, read.stderr)
                        counts["stock did not round-trip"] += 1
                    else:
                        assert upstream.stdout == candidate.stdout, (
                            case, "stock stream round-trips but bytes differ")
                        counts["identical lossless streams"] += 1
    return counts


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    cli.add_argument("--ubsan-stock", nargs="?", const="", metavar="CC",
                     help="reproduce the stock LPC array access with UBSan; defaults to the stock compiler")
    args = cli.parse_args()
    result = qualify(args.stock.resolve(), args.checked.resolve())
    print(f"{result.total()} candidate round-trips; {dict(result)}")
    if args.ubsan_stock is not None:
        check_stock_lpc(args.stock.resolve().parent, args.ubsan_stock)
