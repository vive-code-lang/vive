"""Check public SMV packet scheduling, crop bounds, timestamps and buffer lifetime."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[1])]
from jpeg_fixtures import make
from progressive_fixtures import make_progressive
from upstream.avclient import client_link


def trace(build, exe, files):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(exe)
    cmd[1:1] = ["-std=gnu11", "-O2", "-I.", "-Isrc", HERE / "check.c"]
    subprocess.run(cmd, cwd=build, check=True)
    return subprocess.run([exe, *files], check=True, capture_output=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    files = []
    for name, writer, height in (("sequential", make, 63), ("progressive", make_progressive, 47)):
        path = work / (name + ".jpg")
        jpeg, _, _ = writer(23, height, [(1, 1)], restart=2)
        path.write_bytes(jpeg)
        files.append(path)
    a = trace(args.stock.resolve(), work / "stock-smv", files)
    b = trace(args.vive.resolve(), work / "surface-smv", files)
    assert (a.stdout, a.stderr) == (b.stdout, b.stderr)
    print(b.stderr.decode().strip())
