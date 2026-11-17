"""Compare registered framebuffer callbacks on generated pixel surfaces."""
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
    wrapped = ("avpriv_open", "close", "ioctl", "mmap", "mmap64", "munmap", "av_gettime",
               "av_gettime_relative", "nanosleep")
    cmd[1:1] = [str(HERE / "loopback.c"), "-I" + str(build), "-I" + str(build / "src"),
                *("-Wl,--wrap=" + name for name in wrapped)]
    subprocess.run(cmd, cwd=build, check=True)


def check(stock, candidate):
    with tempfile.TemporaryDirectory() as temp:
        binaries = [Path(temp) / name for name in ("stock", "vive")]
        for build, binary in zip((stock, candidate), binaries):
            client(build, binary)
        traces = [subprocess.check_output([binary, "paired"], text=True) for binary in binaries]
        assert traces[0] == traces[1], traces
        print(traces[1], end="")
        subprocess.run([binaries[1], "extended"], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve())
