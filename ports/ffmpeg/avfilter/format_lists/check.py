"""Compare FFmpeg format lists, reference lifetimes and negotiated graph output."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from avfilter.format_lists.build import ROOTS
from upstream.api_client import build_test_client


def observe(build, out):
    client = build_test_client(build, Path(__file__).with_name("check.c"), out)
    return subprocess.check_output([client]).splitlines()


def check(stock, selected, output):
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for label, build in (("stock", stock), ("selected", selected)):
        symbols = subprocess.check_output(["nm", "-u", build / "libavfilter/formats.o"], text=True)
        imports = {line.split()[-1].lstrip("_") for line in symbols.splitlines() if "vive_ffl_" in line}
        expected = {"vive_" + name for name in ROOTS} if label == "selected" else set()
        if imports != expected:
            raise ValueError(f"{label} format list imports differ: {imports ^ expected}")
        result = observe(build, output / label)
        (output / (label + ".txt")).write_bytes(b"\n".join(result) + b"\n")
        results.append(result)
    a, b = results
    if a != b:
        line = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
        raise ValueError(f"Observation {line}: {a[line:line+1]!r} versus {b[line:line+1]!r}")
    print(f"{len(a)} matching records, {sum(x.startswith(b'graph ') for x in a)} public graph configurations, "
          f"{len(ROOTS)} selected and zero stock format list imports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.selected.resolve(), args.out or Path(tmp))
