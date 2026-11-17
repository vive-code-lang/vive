"""Run OSS registered callbacks on a synthetic file descriptor. Linux/GNU ld."""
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
    cmd[1:1] = [str(HERE / "loopback.c"), "-I" + str(build), "-I" + str(build / "src"),
                *("-Wl,--wrap=" + call for call in ("avpriv_open", "fcntl", "fcntl64", "ioctl", "read", "write", "close", "av_gettime"))]
    subprocess.run(cmd, cwd=build, check=True)


def check(stock, vive):
    with tempfile.TemporaryDirectory() as work:
        bins = [Path(work) / "stock", Path(work) / "vive"]
        for build, binary in zip((stock, vive), bins):
            client(build, binary)
        for scenario in ("normal", "eintr", "fatal"):
            left, right = [subprocess.check_output([b, scenario], stderr=subprocess.DEVNULL) for b in bins]
            assert left == right, (scenario, left, right)
            if scenario == "normal":
                assert b"nonblock 1 stereo 1" in right and b"bytes 4096 matched 1" in right, right
            print(right.decode(), end="")
        for scenario, expected in (("partial", "bytes 4096 matched 1"), ("zero", "ret -5"),
                                   ("legacy", "stream pcm_s16le 44100 2")):
            data = subprocess.check_output([bins[1], scenario], stderr=subprocess.DEVNULL, text=True)
            assert expected in data, (scenario, data)
            print(data, end="")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve())
