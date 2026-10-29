"""Check packet ownership through AVBSF and through actual FFmpeg commands."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0, str(PORT / "upstream"))
sys.path.insert(0, str(PORT))
from avclient import client_link
from bsf.build import ENTRIES
from pipe_test import pipe_output


def output(*command, data=None):
    if data is not None:
        return pipe_output(command, data)
    return subprocess.run(command, capture_output=True, check=True).stdout


def client(build, work, *, refuse=None, instrumentation=(), replacements=(), fixture="probe.c"):
    line = client_link(build)
    pos = line.index("ffprobe_g")
    exe = work / (build.name + "-" + (refuse or ("san" if instrumentation else "api")))
    inputs = [exe, "-std=c11", "-I", build, "-I", (build / "src").resolve(), "-I", HERE, HERE / fixture, *replacements]
    if instrumentation:
        inputs += ["-DCHECK_DIRECT_BOUNDS", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", *instrumentation]
    if refuse:
        inputs += ["-DREFUSE_" + refuse.upper(), HERE / "refuse.c"]
    line[pos:pos + 1] = inputs
    subprocess.run(line, cwd=build, check=True)
    return exe


def checked_objects(build, work, runtime, cc):
    objs = []
    for name in ENTRIES:
        obj = work / (name + ".o")
        subprocess.run([cc, "-std=c11", "-O1", "-g", "-fsanitize=address,undefined",
                        "-fno-sanitize-recover=all", "-I", runtime, "-c",
                        build.parent / "link" / (name + ".c"), "-o", obj], check=True)
        objs.append(obj)
    # Instrument the same registered callbacks and physical AVPacket leaves as the checked procedures.
    src = (build / "src").resolve()
    for name in ("bsf", "bsf/chomp", "bsf/dump_extradata", "bsf/movsub", "bsf/aac_adtstoasc",
                 "bsf/dca_core", "bsf/eac3_core", "bsf/imx_dump_header"):
        obj = work / (name.replace("/", "_") + "-ff.o")
        subprocess.run([cc, "-std=c17", "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                        "-I", HERE, "-I", build, "-I", src, "-I", src / "libavcodec", "-I", src / "compat/stdbit",
                        "-I", src / "compat/dispatch_semaphore", "-DHAVE_AV_CONFIG_H", "-D_ISOC11_SOURCE",
                        "-D_FILE_OFFSET_BITS=64", "-D_LARGEFILE_SOURCE", "-c", src / "libavcodec" / (name + ".c"),
                        "-o", obj], check=True)
        objs.append(obj)
    return objs


def ffmpeg(exe, args, data=None):
    return output(exe, "-nostdin", "-hide_banner", "-loglevel", "error", "-xerror", *args, data=data)


def commands(stock, vive, reference, work):
    blocks = [bytes([i + 1]) * (16 - i) + bytes(i) for i in range(16)]
    wire = b"".join(blocks) + bytes(16)
    raw = work / "packets.bin"
    raw.write_bytes(wire)
    expected_chomp = b"".join(block.rstrip(b"\0") for block in blocks)
    comparisons = {}
    for transport in ("file", "pipe"):
        args = ["-f", "data", "-raw_packet_size", "16", "-i", raw if transport == "file" else "pipe:0",
                "-map", "0:d", "-c", "copy", "-bsf:d", "chomp", "-f", "data", "pipe:1"]
        data = None if transport == "file" else wire
        for exe in (stock, vive):
            assert ffmpeg(exe, args, data) == expected_chomp
        comparisons["chomp_" + transport] = len(expected_chomp)

    movie = work / "video.mp4"
    frames = bytes((i*37 + (i//61)*5) & 255 for i in range(6*32*32*3//2))
    ffmpeg(reference, ["-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "32x32", "-r", "12", "-i", "pipe:0",
                       "-c:v", "mpeg4", "-g", "3", "-bf", "0", "-flags", "+global_header", "-movflags", "+faststart", movie], frames)
    for transport in ("file", "pipe"):
        src, stdin = (movie, None) if transport == "file" else ("pipe:0", movie.read_bytes())
        for mode in ("copy", "keyframe", "all"):
            args = ["-i", src, "-map", "0:v:0", "-c:v", "copy"]
            if mode != "copy":
                args += ["-bsf:v", "dump_extra=freq=" + mode]
            args += ["-f", "data", "pipe:1"]
            baseline = ffmpeg(stock, args, stdin)
            assert ffmpeg(vive, args, stdin) == baseline
            comparisons[f"dump_{transport}_{mode}"] = len(baseline)
        assert comparisons[f"dump_{transport}_copy"] < comparisons[f"dump_{transport}_keyframe"] < comparisons[f"dump_{transport}_all"]
    movie = work / "mpeg2.mov"
    ffmpeg(reference, ["-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "32x32", "-r", "25", "-i", "pipe:0",
                       "-c:v", "mpeg2video", "-g", "3", "-bf", "0", "-movflags", "+faststart", movie], frames)
    for transport in ("file", "pipe"):
        src, stdin = (movie, None) if transport == "file" else ("pipe:0", movie.read_bytes())
        args = ["-i", src, "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "imxdump", "-f", "data", "pipe:1"]
        baseline = ffmpeg(stock, args, stdin)
        assert baseline and ffmpeg(vive, args, stdin) == baseline
        comparisons["imxdump_" + transport] = len(baseline)
    return comparisons


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--vive-build", type=Path, required=True)
    p.add_argument("--reference", type=Path, required=True, help="stock FFmpeg with MPEG-4 and MPEG-2 video encoding")
    p.add_argument("--runtime", type=Path, default=PORT.parents[1] / "core/runtime")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    stock, vive = args.stock_build.resolve(), args.vive_build.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        controls = output(client(stock, work)).decode()
        normal = output(client(vive, work)).decode()
        objects = checked_objects(vive, work, args.runtime, args.cc)
        sanitized = output(client(vive, work, instrumentation=objects)).decode()
        assert controls == normal == sanitized
        imx = output(client(stock, work, fixture="imx_probe.c")).decode().strip()
        for instrumentation in ((), objects):
            assert output(client(vive, work, fixture="imx_probe.c", instrumentation=instrumentation)).decode().strip() == imx
        refusals = {name: output(client(vive, work, refuse=name), name).decode().strip()
                    for name in ("chomp", "prefix", "prepend")}
        result = dict(ffmpeg="8.1.1", public_api=controls.splitlines(), imxdump=imx,
                      refusals=refusals, commands=commands(stock/"ffmpeg", vive/"ffmpeg", args.reference.resolve(), work))
    report = json.dumps(result, indent=2) + "\n"
    if args.report:
        args.report.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
