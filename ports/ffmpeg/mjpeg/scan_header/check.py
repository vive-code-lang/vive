"""Compare the actual scan-header entry, including its hardware callback interval."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def trace(product, executable):
    command = client_link(product)
    command[command.index("ffprobe_g")] = str(executable)
    command[1:1] = ["-std=gnu11", "-O2", "-DHAVE_AV_CONFIG_H", "-I.", "-Isrc", HERE / "header_check.c"]
    subprocess.run(command, cwd=product, check=True)
    return subprocess.run([executable], capture_output=True, check=True)


def check(stock, vive, work):
    work.mkdir(parents=True, exist_ok=True)
    native = trace(stock, work / "stock-sos")
    selected = trace(vive, work / "surface-sos")
    if native.stdout != selected.stdout:
        left, right = native.stdout.splitlines(), selected.stdout.splitlines()
        offset = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b), min(len(left), len(right)))
        raise AssertionError((offset, left[offset:offset + 2], right[offset:offset + 2]))
    assert native.stderr == selected.stderr
    print(selected.stderr.decode().strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.work.resolve())
