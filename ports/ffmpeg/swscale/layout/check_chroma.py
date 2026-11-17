"""Compare ordered chroma aliases and protected raw and refcounted slice boundaries."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from registered.check import probe


def check(stock, vive):
    aliases = checked = stock_faults = 0
    for cpu in ("0", "1"):
        expected, result = (subprocess.check_output([exe, cpu, "alias"]) for exe in (stock, vive))
        if result != expected:
            off = next(i for i, pair in enumerate(zip(result, expected)) if pair[0] != pair[1])
            raise ValueError(f"CPU {cpu}, alias image {off // 4096}, differing arena byte {off % 4096}")
        aliases += len(result) // 4096
        for edge, vu, sign, backed in itertools.product(("source", "target"), (0, 1), (-1, 1), (0, 1)):
            extras = (0, 11, 32) if edge == "source" else (0, 2, 4)
            for extra in extras if backed else (0,):
                args = list(map(str, (cpu, edge, vu, sign, backed, extra)))
                expected = subprocess.check_output([stock, *args, "0"])
                original = subprocess.run([stock, *args, "1"], capture_output=True)
                if original.returncode == 77:
                    stock_faults += 1
                elif original.returncode or original.stdout != expected:
                    raise ValueError((*args, "stock guard", original.returncode))
                result = subprocess.run([vive, *args, "1"], capture_output=True)
                if result.returncode or result.stdout != expected:
                    raise ValueError((*args, "Vive guard", result.returncode, expected.hex(), result.stdout.hex()))
                checked += 1
    return {"overlapping_images": aliases, "guarded_slices": checked, "original_guard_page_faults": stock_faults}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        stock, vive = (Path(directory) / name for name in ("stock", "vive"))
        for build, exe, link in ((args.stock, stock, None), (args.vive, vive, args.link)):
            probe(build.resolve(), exe, args.cc, link, HERE / "chroma_probe.c", cflags=("-D_GNU_SOURCE",))
        print(json.dumps(check(stock, vive)))
