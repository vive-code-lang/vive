"""Compare prepared libswscale color tables from two independently linked libraries."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from registered.check import probe


def compare(stock, vive):
    cases = {"selector": set(), "table": set(), "error": set()}
    compared = 0
    with subprocess.Popen([stock], stdout=subprocess.PIPE) as a, subprocess.Popen([vive, "registered"], stdout=subprocess.PIPE) as b:
        try:
            while True:
                first, second = a.stdout.readline(), b.stdout.readline()
                if first != second:
                    raise ValueError(f"record boundaries differ: {first!r}, {second!r}")
                if not first:
                    break
                scenario, field, length = first.decode().split()
                size = int(length)
                expected, actual = a.stdout.read(size), b.stdout.read(size)
                if len(expected) != size or len(actual) != size:
                    raise ValueError(f"short record: {scenario} {field}")
                if expected != actual:
                    offset = next(i for i, pair in enumerate(zip(expected, actual)) if pair[0] != pair[1])
                    raise ValueError(f"{scenario} {field} at {offset}: {expected[offset]} != {actual[offset]}")
                cases[scenario.split("/")[0]].add(scenario)
                compared += size
        finally:
            a.stdout.close()
            b.stdout.close()
        for process in (a, b):
            if process.wait() != 0:
                raise subprocess.CalledProcessError(process.returncode, process.args)
    return {**{key: len(seen) for key, seen in cases.items()}, "bytes_compared": compared}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        stock, vive = (Path(directory) / name for name in ("stock", "vive"))
        for build, exe, link in [(args.stock, stock, None), (args.vive, vive, args.link.resolve())]:
            probe(build.resolve(), exe, args.cc, link, HERE / "tables_probe.c")
        print(json.dumps(compare(stock, vive)))
