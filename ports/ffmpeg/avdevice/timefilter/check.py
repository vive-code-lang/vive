"""Compare complete device-clock traces from the pinned C implementation and Surface."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def trace(build, temp, name, implementation=None, archive=None):
    binary = temp / name
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(binary)
    cmd[1:1] = [str(HERE / "clock_test.c"), "-I" + str(build / "src"), "-I" + str(build),
                "-I" + str(build / "src/libavdevice"), "-I" + str(HERE)]
    if implementation:
        cmd.insert(1, str(implementation))
    if archive:
        cmd[1:1] = ["-DCONFIG_LIBVIVE_DEVICE_TIMEFILTER=1"]
        cmd.append(str(archive))
    subprocess.run(cmd, cwd=build, check=True)
    return subprocess.check_output([binary])


def check(stock, candidate, archive):
    with tempfile.TemporaryDirectory() as td:
        temp = Path(td)
        source = stock / "src/libavdevice/timefilter.c"
        left = trace(stock, temp, "stock", source)
        if archive:
            module = temp / "libavdevice/timefilter.c"
            module.parent.mkdir()
            module.write_bytes(source.read_bytes())
            subprocess.run(["git", "apply", "--include=libavdevice/timefilter.c", str(HERE / "ffmpeg.patch")],
                           cwd=temp, check=True)
            right = trace(stock, temp, "checked", module, archive)
        else:
            right = trace(candidate, temp, "checked")
        if left != right:
            for i, (a, b) in enumerate(zip(struct.iter_unpack("=Q", left), struct.iter_unpack("=Q", right))):
                if a != b:
                    raise AssertionError(f"clock sample {i}: {a[0]:016x} != {b[0]:016x}")
            raise AssertionError(f"trace length {len(left)} != {len(right)}")
        print(f"{len(left)//8} identical binary64 clock updates and predictions across four clocks and resets")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--vive", type=Path)
    mode.add_argument("--archive", type=Path, help="compile the registered adapter on a host without ALSA/JACK/Pulse/V4L2")
    args = p.parse_args()
    check(args.stock.resolve(), args.vive.resolve() if args.vive else None, args.archive.resolve() if args.archive else None)
