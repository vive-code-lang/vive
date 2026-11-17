"""Compare independently rendered FLAC frames inside the pinned stock encoder."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import re
import shlex
import struct
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
NAMES = ("header_bits", "write_header", "write_subframe", "write_footer")


def recipe(stock, dependency, target):
    output = subprocess.check_output(["make", "-snW", dependency, "V=1", target], cwd=stock, text=True)
    line, = (s for s in output.splitlines() if f" -o {target} " in s)
    return shlex.split(line)


def build(stock, native, out):
    out.mkdir(parents=True, exist_ok=True)
    pairs = [v for name in NAMES for v in ("flac_" + name, "vive_flac_" + name)]
    subprocess.run([native, "export-many", HERE / "write.vive", out, *pairs], check=True)
    signatures, objects = [], []
    cc = recipe(stock, "src/libavcodec/flacenc.c", "libavcodec/flacenc.o")
    for name in NAMES:
        c = out / f"vive_flac_{name}.c"
        signatures.append(re.search(rf"^bool vive_flac_{name}\(.*?\)", c.read_text(), re.M)[0] + ";")
        obj = c.with_suffix(".o")
        subprocess.run([cc[0], "-O2", "-I", ROOT / "core/runtime", "-c", c, "-o", obj], check=True)
        objects.append(obj)
    (out / "surface_writers.h").write_text("#include <stdbool.h>\n" + "\n".join(signatures) + "\n")
    src = (stock / "src/libavcodec/flacenc.c").read_text()
    at = src.index("static int write_frame(FlacEncodeContext")
    src = src[:at] + '#include "write_check.h"\n' + src[at:].replace(
        "return put_bytes_output(&s->pb);",
        "return compare_surface_frame(s, avpkt, put_bytes_output(&s->pb));", 1)
    unit = out / "flacenc.c"
    unit.write_text(src)
    cc[cc.index("-o") + 1] = obj = out / "flacenc.o"
    cc[cc.index("-MF") + 1] = out / "flacenc.d"
    cc[-1] = unit
    cc[1:1] = ["-I", HERE, "-I", out, "-I", stock / "src/libavcodec"]
    subprocess.run(cc, cwd=stock, check=True)
    link = recipe(stock, "fftools/ffmpeg.o", "ffmpeg_g")
    at = link.index("-o") + 1
    link[at:at+1] = [out / "ffmpeg", obj, *objects]
    subprocess.run(link, cwd=stock, check=True)


def exercise(exe):
    rng = random.Random(14823)
    frames, subframes = [], Counter()
    for depth, channels, rate, n, signal, options in (
        (16, 1, 44100, 4593, "constant", []),
        (16, 2, 48000, 6191, "smooth", ["-lpc_type", "fixed", "-ch_mode", "mid_side"]),
        (16, 1, 32000, 4097, "noise", ["-lpc_type", "none"]),
        (24, 3, 44110, 7563, "smooth", ["-lpc_type", "levinson", "-max_partition_order", "7"]),
        (24, 2, 19000, 2051, "smooth", ["-lpc_type", "cholesky", "-lpc_passes", "2"]),
        (32, 2, 655350, 513, "wide", ["-ch_mode", "left_side"]),
        (32, 2, 96000, 508, "wide", ["-ch_mode", "right_side", "-lpc_type", "none"]),
    ):
        pcm = bytearray()
        for i in range(n):
            for ch in range(channels):
                if signal == "constant":
                    v = -8192
                elif signal == "smooth":
                    v = ((((i * (ch+1) // 3) % 1024) - 512) * (i % 7 + 3)) << (depth - 15)
                elif signal == "noise":
                    v = rng.randrange(-32768, 32768)
                else:
                    v = (-1 if ch else 1) * (0x7fffffff - i % 13)
                pcm += struct.pack("<h" if depth == 16 else "<i", v << (8 if depth == 24 else 0))
        fmt = "s16le" if depth == 16 else "s32le"
        run = subprocess.run([exe, "-v", "error", "-f", fmt, "-ar", str(rate), "-ac", str(channels),
            "-i", "pipe:0", "-c:a", "flac", "-bits_per_raw_sample", str(depth), "-strict", "experimental",
            "-frame_size", "256", *options, "-f", "flac", "pipe:1"], input=pcm,
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        if run.returncode:
            raise RuntimeError(run.stderr.decode()[-6000:])
        lines = run.stderr.decode().splitlines()
        sizes = [int(x.split()[1]) for x in lines if x.startswith("wire-frame ")]
        if not sizes:
            raise RuntimeError(f"no instrumented frames at {rate} Hz")
        frames.extend(sizes)
        subframes.update(int(x.split()[1]) for x in lines if x.startswith("wire-subframe "))
    return {"frames": len(frames), "frame_bytes": sum(frames), "subframes_by_type": subframes}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--native", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    a = p.parse_args()
    build(a.stock.resolve(), a.native.resolve(), a.out.resolve())
    print(json.dumps(exercise(a.out.resolve() / "ffmpeg"), indent=2))
