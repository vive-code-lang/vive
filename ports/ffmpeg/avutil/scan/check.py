"""Compare av_sscanf storage and errors, then run actual codec, subtitle and filter callers."""
import argparse
import json
from pathlib import Path
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def check_public(stock, vive, libraries, work, cc):
    work.mkdir(parents=True, exist_ok=True)
    outputs = []
    for role, build, extra in (("stock", stock, ()), ("vive", vive, libraries)):
        exe = work / (role + "-scan")
        subprocess.run([cc, "-std=c11", "-O2", "-Wno-format", "-I", build, "-I", build / "src",
                        HERE / "public.c", build / "libavutil/libavutil.a", *extra, "-lm", "-pthread",
                        "-o", exe], check=True)
        result = subprocess.run([exe], capture_output=True, check=True)
        outputs.append((result.stdout, result.stderr))
    if outputs[0] != outputs[1]:
        offset = next((i for i, (a, b) in enumerate(zip(outputs[0][0], outputs[1][0])) if a != b), None)
        raise ValueError(f"av_sscanf differs at {offset}, sizes {[len(x[0]) for x in outputs]}")
    print(outputs[0][1].decode().strip(), "matched", len(outputs[0][0]), "bytes")


def applications(stock, vive):
    def compare(program, args, data, success):
        outputs = []
        for build in (stock, vive):
            r = subprocess.run([build / program, "-v", "error", *args], input=data, capture_output=True)
            outputs.append((r.returncode, r.stdout))
        code, out = outputs[0]
        if outputs[0] != outputs[1] or (code == 0) != success or (success and not out):
            raise ValueError(f"{program} {args}: status/length {[(c, len(s)) for c, s in outputs]}")
        return out

    image = ["-xerror", "-abort_on", "empty_output", "-f", "image2pipe", "-c:v", "pfm", "-i", "pipe:0",
             "-frames:v", "1", "-f", "framecrc", "pipe:1"]
    for scale in ("-1.0", "+2.5e-1", "-0x1.8p-1"):
        pixels = struct.pack(("<" if scale.startswith("-") else ">") + "4f", .2, .4, .6, .8)
        out = compare("ffmpeg", image, b"Pf\n2 2\n" + scale.encode() + b"\n" + pixels, True)
        if not any(line.startswith(b"0,") for line in out.splitlines()):
            raise ValueError("PFM produced no frame")
    for scale in (b"0", b"bad", b"NaN"):
        compare("ffmpeg", image, b"Pf\n2 2\n" + scale + b"\n" + bytes(16), False)

    samples = struct.pack("<480h", *(i * 131 % 32767 for i in range(480)))
    pcm = ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "pipe:0"]
    for effect in ("aecho=0.8:0.9:3|7:0.3|0.2", "adelay=12S", "adelay=12.5"):
        out = compare("ffmpeg", [*pcm, "-af", effect, "-f", "s16le", "pipe:1"], samples, True)
        if len(out) <= len(samples):
            raise ValueError(f"{effect} supplied no delayed audio")
    packets = compare("ffprobe", ["-f", "lrc", "-show_packets", "-of", "json", "pipe:0"],
                      b"[00:00.01]first\n[00:00.15]second\n", True)
    if [p["pts_time"] for p in json.loads(packets)["packets"]] != ["0.010000", "0.150000"]:
        raise ValueError("LRC timestamp conversion did not produce the expected packets")
    print("PFM frames and refusals, audio delay and echo samples, LRC packet times matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    check_public(args.stock, args.vive, args.library, args.work, args.cc)
    applications(args.stock, args.vive)
