"""Compare all MPEG-4 encoder codebook entries and produced header bits to FFmpeg 8.1.1."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def compare(build, out):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("stock", "vive"):
        target = build / name
        cmd = client_link(target)
        exe = out / (name + "-oracle")
        cmd[cmd.index("ffprobe_g")] = str(exe)
        cmd[1:1] = ["-DHAVE_AV_CONFIG_H", "-I", target, "-I", target / "src", "-I", build / "link",
                    HERE / "oracle.c"]
        subprocess.run(cmd, cwd=target, check=True)
        with (out / (name + ".bin")).open("wb") as stream, (out / (name + ".log")).open("wb") as log:
            subprocess.run([exe], stdout=stream, stderr=log, check=True)
    expected = (out / "stock.bin").read_bytes()
    got = (out / "vive.bin").read_bytes()
    if expected != got:
        offset = next((i for i, (a, b) in enumerate(zip(expected, got)) if a != b), min(len(expected), len(got)))
        raise ValueError(f"MPEG-4 encoder state differs at byte {offset}")
    return len(expected)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    print(compare(a.build.resolve(), a.out.resolve()), "identical encoder state and header bytes")
