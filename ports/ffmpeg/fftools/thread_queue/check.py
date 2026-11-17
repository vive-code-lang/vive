"""Exercise the stock and checked queues with the same two pthreads."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile


def check(stock, candidate, out):
    flags = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffmpeg_g"],
                                    cwd=stock, text=True)
    original, = [shlex.split(line) for line in flags.splitlines() if " -o ffmpeg_g " in line]
    for name, obj, archive in (
            ("stock", stock / "fftools/thread_queue.o", []),
            ("checked", candidate / "fftools/thread_queue.o", [candidate / "link/libvive_ffmpeg_thread_queue.a"])):
        exe = out / name
        args = [arg for arg in original if not (arg.startswith("fftools/") and arg.endswith(".o"))]
        i = args.index("ffmpeg_g")
        args[i:i + 1] = [exe, "-I" + str(stock), "-I" + str((stock / "src").resolve()),
                         Path(__file__).resolve().with_name("probe.c"), obj, *archive]
        subprocess.run(args, cwd=stock, check=True)
        print(name, subprocess.check_output([exe], text=True, timeout=10).strip())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(a.stock.resolve(), a.candidate.resolve(), Path(tmp))
