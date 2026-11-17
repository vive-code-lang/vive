"""Run graph faults and live cancellation against both FFmpeg scheduler objects."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from qualify import compile_command


def check(stock, candidate):
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        # Keep FFmpeg's real callback definitions and libraries; replace only
        # the CLI entry point so the fixture can construct precisely these DAGs.
        cc = compile_command(stock, "src/fftools/ffmpeg.c", "fftools/ffmpeg.o")
        for option, suffix in [("-o", ".o"), ("-MT", ".o"), ("-MF", ".d")]:
            cc[cc.index(option) + 1] = str(work / ("ffmpeg" + suffix))
        prototype = work / "entry.h"
        prototype.write_text("int scheduler_original_ffmpeg_main(int, char **);\n")
        subprocess.run([*cc, "-include", prototype, "-Dmain=scheduler_original_ffmpeg_main"],
                       cwd=stock, check=True)
        client = work / "graph.o"
        subprocess.run([cc[0], "-I.", "-Isrc", "-c", HERE / "graph.c", "-o", client],
                       cwd=stock, check=True)
        link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
        link[link.index("fftools/ffmpeg.o")] = str(work / "ffmpeg.o")
        link.insert(1, str(client))
        for name in ("stock", "candidate"):
            exe = work / name
            link[link.index("-o") + 1] = str(exe)
            if name == "candidate":
                index = link.index("fftools/ffmpeg_sched.o")
                link[index:index+1] = [str(candidate / "fftools/ffmpeg_sched.o"),
                                       str(candidate / "link/libvive_ffmpeg_scheduler.a")]
            subprocess.run(link, cwd=stock, check=True)
            run = subprocess.run([exe], capture_output=True)
            sys.stdout.buffer.write(run.stdout)
            if run.returncode:
                sys.stderr.buffer.write(run.stderr)
                run.check_returncode()
            if name == "stock":
                expected = run.stdout
            elif run.stdout != expected:
                raise ValueError("scheduler results differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("candidate_build", type=Path)
    args = parser.parse_args()
    check(args.stock_build.resolve(), args.candidate_build.resolve())
