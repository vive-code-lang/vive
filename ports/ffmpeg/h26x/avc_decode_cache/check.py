"""Run stock and Surface macroblock state transitions side by side inside the pinned decoder."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from qoi_upstream_check import link_line


def compile_decoder(stock, include, out):
    src = (stock / "src").resolve()
    original = (src / "libavcodec/h264_mvpred.h").read_text()
    for name in ("neighbors", "caches"):
        original = original.replace(f"static void fill_decode_{name}(",
                                    f"static void stock_decode_{name}(", 1)
    split = original.index("/**\n * decodes a P_SKIP or B_SKIP macroblock")
    (out / "pair.h").write_text(original[:split] + '#include "compare_cache.h"\n' + original[split:])
    objects = []
    for entropy in ("cabac", "cavlc"):
        unit = "libavcodec/h264_" + entropy
        file = out / (entropy + ".c")
        text = (src / (unit + ".c")).read_text().replace('#include "h264_mvpred.h"',
                                                          '#include "pair.h"')
        file.write_text(text)
        lines = subprocess.check_output(["make", "-ns", "-B", "V=1", unit + ".o"], cwd=stock,
                                        text=True).splitlines()
        cmd, = [shlex.split(s) for s in lines if " -c " in s and unit + ".o" in s]
        obj = out / (entropy + ".o")
        cmd[cmd.index("-o") + 1] = obj
        if "-MF" in cmd:
            cmd[cmd.index("-MF") + 1] = out / (entropy + ".d")
        source = next(idx for idx, word in enumerate(cmd) if str(word).endswith(unit + ".c"))
        cmd[source] = file
        cmd[1:1] = [f'-DFF_CACHE_ENTROPY="{entropy}"', "-I", include, "-I", HERE,
                    "-I", src / "libavcodec"]
        subprocess.run(cmd, cwd=stock, check=True)
        objects.append(obj)
    exe = out / "ffmpeg-compare"
    cmd = link_line(stock)
    index = cmd.index("ffmpeg_g")
    cmd[index:index+1] = [exe, *objects]
    cmd.append(include / "libvive_avc_decode_cache.a")
    subprocess.run(cmd, cwd=stock, check=True)
    return exe


def compare(stock, include, streams):
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_decoder(stock, include, Path(tmp))
        totals = {name: [0, 0, 0, 0] for name in ("cabac", "cavlc")}
        for stream in streams:
            args = ["-v", "error", "-threads", "1", "-f", "h264", "-i", stream,
                    "-frames:v", "8", "-fps_mode", "passthrough", "-c:v", "rawvideo",
                    "-f", "framecrc", "-"]
            oracle = subprocess.run([stock / "ffmpeg", *args], capture_output=True, check=True)
            actual = subprocess.run([exe, *args], capture_output=True)
            if actual.returncode:
                raise RuntimeError(f"{stream}: exit {actual.returncode}\n{actual.stderr.decode()}")
            if actual.stdout != oracle.stdout or not actual.stdout:
                raise ValueError(f"{stream}: decoded frames differ")
            for line in actual.stderr.decode().splitlines():
                if line.startswith("AVC-CACHE "):
                    _, name, *values = line.split()
                    for i, value in enumerate(values):
                        totals[name][i] += int(value)
        print("entropy neighbours cache-fill field-coded inter")
        for name, values in totals.items():
            print(name, *values)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="pinned stock FFmpeg build directory")
    parser.add_argument("include", type=Path, help="provider headers and archive directory")
    parser.add_argument("stream", nargs="+", type=Path)
    args = parser.parse_args()
    compare(args.stock.resolve(), args.include.resolve(), [s.resolve() for s in args.stream])
