"""Compare codec preferences and native QuickTime atom emission, including allocation failures."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link

SHIM = """
int ff_probe_qt_atom(AVFormatContext *, AVIOContext *, AVCodecParameters *, int, int);
int ff_probe_qt_atom(AVFormatContext *s, AVIOContext *pb, AVCodecParameters *par, int mono, int center)
{
    MOVTrack track = { .par = par, .multichannel_as_mono = mono, .mono_as_fc = center };
    return mov_write_chan_tag(s, pb, &track);
}
"""


def collect(build, folder):
    folder.mkdir(parents=True, exist_ok=True)
    src = (build / "src").resolve()
    obj = folder / "movenc.o"
    unit = folder / "movenc.c"
    unit.write_text((src / "libavformat/movenc.c").read_text() + SHIM)
    cmdlines = subprocess.check_output(["make", "-snB", "V=1", "libavformat/movenc.o"], cwd=build, text=True)
    command = shlex.split(next(line for line in cmdlines.splitlines() if " -o libavformat/movenc.o " in line))
    command[command.index("-o") + 1] = obj
    command = [unit if str(x).endswith("/movenc.c") else folder / "movenc.d"
               if str(x).endswith("/movenc.d") else x for x in command]
    command[1:1] = ["-I", src / "libavformat"]
    subprocess.run(command, cwd=build, check=True)
    exe = folder / "movie-chan"
    link = client_link(build)
    i = link.index("ffprobe_g")
    link[i:i+1] = [exe, "-std=c11", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                    HERE / "movie_probe.c", obj]
    subprocess.run(link, cwd=build, check=True)
    return subprocess.check_output([exe]).splitlines()


def compare(stock, candidate, out):
    previous = collect(stock, out / "stock")
    actual = collect(candidate, out / "surface")
    if previous != actual:
        at = next((i for i, (a, b) in enumerate(zip(previous, actual)) if a != b), min(len(previous), len(actual)))
        raise ValueError((at, previous[at:at+1], actual[at:at+1]))
    print(f"{sum(row.startswith(b'select ') for row in actual)} codec/layout/allocator selections and "
          f"{sum(row.startswith(b'atom ') for row in actual)} native MOV atom writes matched stock")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    compare(a.stock.resolve(), a.candidate.resolve(), a.out.resolve())
