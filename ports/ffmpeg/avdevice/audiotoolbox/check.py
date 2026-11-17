"""Compare registered AudioToolbox playback with an in-memory output queue on macOS."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build, binary):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(binary)
    cmd[1:1] = [str(HERE / "queue_test.m"), "-I" + str(build), "-I" + str(build / "src")]
    subprocess.run(cmd, cwd=build, check=True)


def check(stock, vive):
    with tempfile.TemporaryDirectory() as td:
        bins = [Path(td) / name for name in ("stock", "vive")]
        for build, binary in zip((stock, vive), bins):
            client(build, binary)
        a, b = [subprocess.check_output([binary, "paired"], text=True) for binary in bins]
        assert a == b, (a, b)
        print(b, end="")
        subprocess.run([bins[1], "extended"], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve())
