"""Compare the registered 8BPS decoder on stock and checked FFmpeg builds."""
import argparse
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def actor(build, output, compiler):
    obj = output.with_suffix(".o")
    subprocess.run([compiler, "-O2", "-I", build, "-I", build/"src", "-c",
                    HERE/"actors.c", "-o", obj], check=True)
    command = client_link(build)
    command[command.index("ffprobe_g")] = str(output)
    command.insert(1, str(obj))
    subprocess.run(command, cwd=build, check=True)


def receive(command, wire=None):
    result = subprocess.run(command, input=wire, capture_output=True)
    return result.returncode, result.stdout


def check(stock, selected, movie, compiler):
    with tempfile.TemporaryDirectory() as scratch:
        original, checked = [Path(scratch)/label for label in ("original", "checked")]
        actor(stock, original, compiler)
        actor(selected, checked, compiler)
        for depth in (8, 24, 32):
            for case in range(13):
                before, after = [receive([program, str(case), str(depth)]) for program in (original, checked)]
                if case == 9:
                    # The decoder receives a reference smaller than the underlying allocation.
                    assert before[0] == after[0] == 0 and len(after[1]) < len(before[1])
                else:
                    assert before == after and after[0] == 0, (case, depth)
        for depth in (7, 15, 16):
            before, after = [receive([program, "0", str(depth)]) for program in (original, checked)]
            assert before == after and after[0] == 0
        before, after = [receive([program, "13", "8"]) for program in (original, checked)]
        assert before[0] == -signal.SIGSEGV and after[0] == 0 and after[1].startswith(before[1])
        for route, wire in ((movie, None), ("pipe:0", movie.read_bytes())):
            before, after = [receive([program, route], wire) for program in (original, checked)]
            assert before == after and after[0] == 0
            flags = ["-nostdin", "-v", "error", "-bitexact", "-i", route, "-map", "0:v:0",
                     "-pix_fmt", "rgb24", "-c:v", "rawvideo", "-bitexact", "-f", "rawvideo", "pipe:1"]
            before, after = [receive([build/"ffmpeg", *flags], wire) for build in (stock, selected)]
            assert before == after and after[0] == 0 and after[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--selected", required=True, type=Path)
    parser.add_argument("--sample", required=True, type=Path, help="upstream 8bps/full9iron-partial.mov")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    check(args.stock.resolve(), args.selected.resolve(), args.sample.resolve(), args.cc)
    print("45 AVCodec cases and both RGB24 routes passed per build")
