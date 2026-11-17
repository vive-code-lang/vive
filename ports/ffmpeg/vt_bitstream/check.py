"""Compare complete VideoToolbox configuration records and NAL callback state with FFmpeg."""
import argparse
import filecmp
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def compare(stock, checked):
    with tempfile.TemporaryDirectory() as tmp:
        paths, reports = [], []
        for mode, build in (("stock", stock), ("checked", checked)):
            subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "record_check.mk",
                            "vt-record-check", f"VT_SOURCE={HERE / 'record_check.c'}"], cwd=build, check=True)
            path = Path(tmp) / mode
            with path.open("wb") as records:
                result = subprocess.run([build / "vt-record-check"], stdout=records, stderr=subprocess.PIPE, check=True)
            reports.append(result.stderr.decode().strip())
            paths.append(path)
        if reports[0] != reports[1] or not filecmp.cmp(*paths, shallow=False):
            with paths[0].open("rb") as a, paths[1].open("rb") as b:
                offset = 0
                while True:
                    x, y = a.read(65536), b.read(65536)
                    if x != y or not x:
                        offset += next((i for i, pair in enumerate(zip(x, y)) if pair[0] != pair[1]),
                                       min(len(x), len(y)))
                        break
                    offset += len(x)
            raise AssertionError((offset, reports))
        print(f"{reports[0]} matched across {paths[0].stat().st_size} observed bytes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    opts = cli.parse_args()
    compare(opts.stock.resolve(), opts.checked.resolve())
