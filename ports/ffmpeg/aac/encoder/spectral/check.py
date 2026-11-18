"""Compare numerical and bitstream decisions from a registered AAC encoder client on two FFmpeg products."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from upstream.api_client import build_test_client


def trace(build, output, source):
    client = build_test_client(build, source, output.with_suffix(".bin"))
    with output.open("wb") as evidence:
        subprocess.run([client], stdout=evidence, check=True)


def compare(stock, candidate, source):
    with tempfile.TemporaryDirectory() as tmp:
        receipts = [Path(tmp) / "stock.trace", Path(tmp) / "vive.trace"]
        with ThreadPoolExecutor() as pool:
            results = [pool.submit(trace, product, log, source)
                       for product, log in zip((stock, candidate), receipts)]
            for result in results:
                result.result()
        with receipts[0].open("rb") as baseline, receipts[1].open("rb") as actual:
            count = 0
            for count, (a, b) in enumerate(zip_longest(baseline, actual), 1):
                if a != b:
                    name = (a or b).split()[0].decode()
                    raise ValueError(f"AAC {source.parent.name} case {name} differs (row {count})")
            if not count:
                raise ValueError("AAC trace is empty")
    print(f"{count} matching AAC {source.parent.name} cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--client", type=Path, default=Path(__file__).with_suffix(".c"))
    args = parser.parse_args()
    compare(args.stock.resolve(), args.vive.resolve(), args.client.resolve())
