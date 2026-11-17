"""Exercise V4L2 capture queue and packet ownership against a generated device."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build, output):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(output)
    cmd[1:1] = [str(HERE / "capture_test.c"), "-I" + str(build), "-I" + str(build / "src"),
                *("-Wl,--wrap=" + call for call in ("open", "open64", "ioctl", "mmap","mmap64","munmap", "close"))]
    subprocess.run(cmd, cwd=build, check=True)


def check(stock, vive):
    with tempfile.TemporaryDirectory() as temp:
        binaries = [Path(temp) / name for name in ("stock", "vive")]
        for build, binary in zip((stock, vive), binaries):
            client(build, binary)
        left, right = [subprocess.check_output([binary, "paired"], text=True) for binary in binaries]
        assert left == right, (left, right)
        print(right, end="")
        subprocess.run([binaries[1], "extended"], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve())
