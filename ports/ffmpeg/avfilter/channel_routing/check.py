"""Compare public FFmpeg commands and channel routing's frame ownership against stock."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

from . import join_check, map_check, merge_check, split_check

HERE = Path(__file__).resolve().parent


def native_checks(build, destination, selected):
    # Borrow the configured FFmpeg link line, including its host libraries.
    dry = subprocess.check_output(["make", "-sn", "V=1", "-W", "fftools/ffmpeg.o", "ffmpeg_g"],
                                  cwd=build, text=True)
    link = next(shlex.split(line) for line in dry.splitlines() if "-o ffmpeg_g " in line)
    out = link.index("-o") + 1
    args = [arg for arg in link[out + 1:] if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    cases = ("split_frames", "join_buffers", "merge_custody") if selected else ("split_frames", "join_buffers")
    for name in cases:
        test = destination / name
        subprocess.run([*link[:out], test, "-I.", "-Isrc", HERE / (name + ".c"), *args],
                       cwd=build, check=True)
        result = subprocess.run([test])
        # Stock 8.1.1 drops a later AVBufferRef after an aliased input plane.
        if not selected and name == "join_buffers" and result.returncode == 2:
            print("Stock join reproduced the missing AVBufferRef (exit 2)")
        else:
            result.check_returncode()


def check(stock, candidate):
    map_check.check(stock, candidate)
    split_check.check(stock, candidate)
    join_check.compare(stock, candidate)
    merge_check.matrix(stock, candidate)
    with tempfile.TemporaryDirectory() as scratch:
        for exe in (stock, candidate):
            native_checks(exe.parent, Path(scratch), exe == candidate)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve())
