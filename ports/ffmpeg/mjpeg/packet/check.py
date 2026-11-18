"""Compare the registered packet entry, including partial consumption and field delivery."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def trace(product, output, files):
    command = client_link(product)
    command[command.index("ffprobe_g")] = str(output)
    command[1:1] = ["-std=gnu11", "-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec",
                    "-I.", "-Isrc", HERE / "check.c"]
    subprocess.run(command, cwd=product, check=True)
    return subprocess.run([output, *files], check=True, capture_output=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("files", type=Path, nargs="+")
    args = p.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    files = [f.resolve() for f in args.files]
    left = trace(args.stock.resolve(), work / "stock-packet", files)
    right = trace(args.vive.resolve(), work / "surface-packet", files)
    expected, actual = left.stdout.splitlines(), right.stdout.splitlines()
    if expected != actual:
        i = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                 min(len(expected), len(actual)))
        raise AssertionError((i, expected[i:i + 4], actual[i:i + 4]))
    assert left.stderr == right.stderr
    print(right.stderr.decode().strip())
    print(f"{len(actual)} matching diagnostic and state records")
