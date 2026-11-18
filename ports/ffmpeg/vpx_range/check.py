"""Compare the native VPx range registers and visible frames through stock and Surface."""
import argparse
import filecmp
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def compile_probe(build, output):
    cmd = client_link(build)
    cmd[cmd.index("-o") + 1] = output
    # The consumer includes the actual private inline reader from this configured build.
    cflags = next(line.partition("=")[2] for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if line.startswith("CFLAGS="))
    includes = [flag for flag in shlex.split(cflags) if flag.startswith("-I")]
    subprocess.run([cmd[0], "-I.", "-Isrc", *includes, HERE / "check.c", *cmd[1:]], cwd=build, check=True)


def same_output(commands, work, name):
    paths = [work / (name + arm) for arm in ("-stock", "-vive")]
    for cmd, path in zip(commands, paths):
        with path.open("wb") as out:
            subprocess.run(cmd, stdout=out, check=True)
    if not filecmp.cmp(*paths, shallow=False):
        raise ValueError(f"stock and Surface differ in {name}")
    return paths[0].stat().st_size


def check(stock, vive, work, samples):
    work.mkdir(parents=True, exist_ok=True)
    clients = [work / "stock", work / "vive"]
    for build, client in zip((stock, vive), clients):
        compile_probe(build, client)
    trace = same_output([[p] for p in clients], work, "range")
    frames = 0
    for group, filename in (("vp5", "potter512-400-partial.avi"), ("vp6", "interlaced32x32.avi"),
                            ("vp8", "sintel-signbias.ivf"), ("vp9-test-vectors", "vp90-2-05-resize.ivf")):
        args = ["-v", "error", "-threads:v", "1", "-i", samples/group/filename, "-map", "0:v:0", "-an",
                "-threads:v", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
        frames += same_output([[arm / "ffmpeg", *args] for arm in (stock, vive)], work, group)
    print(f"Matched {trace//28} range state observations and {frames} decoded bytes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work", "samples"):
        parser.add_argument("--"+name, type=Path, required=True)
    a = parser.parse_args()
    check(a.stock.resolve(), a.vive.resolve(), a.work.resolve(), a.samples.resolve())
