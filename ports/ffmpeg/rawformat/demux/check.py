"""Compare the registered shared raw decoder, its AVIO behavior and its MJPEG score to FFmpeg 8.1.1."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from upstream.packages.raw_demux import package
from upstream.registered_client import compile_recipe, link_client, overlay, registered_object
from rawformat.demux.fixtures import AUDIO, VIDEO, generate
from rawformat.demux.mjpeg_fixtures import corpus, pictures


def run(cmd, data=None):
    result = subprocess.run(cmd, input=data, capture_output=True)
    if result.returncode:
        raise RuntimeError((cmd, result.returncode, result.stderr.decode(errors="replace")[-2500:]))
    return result.stdout


def binaries(stock, work, native, sanitizer_cc):
    rel = Path(package.caller + ".c")
    cc = compile_recipe(stock, rel)[0]
    link = work / "link"
    lib = package.library(link, native, cc, CORE / "runtime")
    source = overlay(stock, work, package)
    obj = registered_object(stock, rel, source, work / "rawdec.o", "-I" + str(link), "-DCONFIG_LIBVIVE_RAW_DEMUX=1")
    arms = {}
    for name in ("inspect", "subtitle", "mjpeg_scores"):
        arms[name] = [link_client(stock, HERE / (name + ".c"), work / (name + "-" + arm),
                                  [obj] if checked else [], [lib] if checked else [])
                      for arm, checked in (("stock", False), ("surface", True))]
    lines = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffmpeg_g"], cwd=stock, text=True)
    cmd = shlex.split(next(row for row in lines.splitlines() if " -o ffmpeg_g " in row))
    ffmpeg = work / "ffmpeg"
    i = cmd.index("ffmpeg_g")
    cmd[i:i + 1] = [ffmpeg, obj]
    subprocess.run([*cmd, lib], cwd=stock, check=True)
    arms["ffmpeg"] = [stock / "ffmpeg", ffmpeg]

    for name in ("safety", "mjpeg_views"):
        # The small isolated clients use the same emitted C with full ASan/UBSan
        # instrumentation, including the MJPEG inputs with no trailing padding.
        roots = package.roots[:2] if name == "safety" else package.roots[2:]
        exe = work / name
        run([sanitizer_cc or cc, "-std=c11", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-I", HERE, "-I", CORE / "runtime", HERE / (name + ".c"),
             *(link / (root + ".c") for root in roots), "-o", exe])
        run([exe])
    return arms


def check(stock, work, native, samples, sanitizer_cc):
    apps = binaries(stock, work, native, sanitizer_cc)
    counts = Counter()
    files = work / "media"
    generate(files, stock / "ffmpeg", samples / "lossless-audio/inside.m4a", samples / "h264/frame_num_gap_wrap.h264")
    run([apps["subtitle"][0], "encode", files / "dvbsub"])
    (files / "dvbtxt").write_bytes(b"\x10" + (bytes((2, 44, 0xe4, 0xe4)) + bytes([0x20]) * 42) * 7)
    raw = work / "packets"

    def paired(group, pair, invoke):
        ref, new = (invoke(exe) for exe in pair)
        assert ref == new, (group, str(pair), "different observable output")
        counts[group] += 1
        return ref

    def observe(fmt, file, pipe, mode, size, rate="-", maximum=4096, error=-1):
        def read(exe):
            result = run([exe, fmt, "pipe:0" if pipe else file, str(size), rate, mode, str(maximum), str(error), raw, "packets"],
                         file.read_bytes() if pipe else None)
            return result.splitlines(), raw.read_bytes()
        return paired("AVFormat", apps["inspect"], read)

    roster = paired("registry", apps["inspect"], lambda exe: run([exe, "--roster"]))
    assert b"shn audio partial" in roster and b"mjpeg video partial" in roster and b"dvbsub subtitle partial" in roster
    formats = {**{name: name for name in AUDIO}, **{name: "mpegvideo" if name in ("mpeg1", "mpeg2") else name for name in VIDEO},
               **{name: name for name in ("h264", "ingenient", "data", "dvbsub", "dvbtxt")}}
    for name, fmt in formats.items():
        file = files / name
        for pipe in (False, True):
            for mode, size in (("chunks", "-"), ("chunks", 257), ("ordinary", 257)):
                rate = "30000/1001" if name in VIDEO or name in ("h264", "ingenient") else "-"
                rows, payload = observe(fmt, file, pipe, mode, size, rate)
                assert rows[0] == b"open 0" and payload, (name, rows)
                if name == "data" and mode == "chunks":
                    assert payload == file.read_bytes()
            observe("auto", file, pipe, "chunks", 257)
            if name not in ("data", "dvbtxt", "dvbsub"):
                options = (["-map", "0:a:0", "-f", "s16le"] if name in AUDIO
                           else ["-map", "0:v:0", "-pix_fmt", "yuv420p", "-threads", "1", "-f", "rawvideo"])
                decoded = paired("decoded_media", apps["ffmpeg"], lambda exe: run(
                    [exe, "-v", "error", "-threads", "1", "-f", fmt, "-raw_packet_size", "257", "-i",
                     "pipe:0" if pipe else file, *options, "pipe:1"], file.read_bytes() if pipe else None))
                assert decoded, name
    for pipe in (False, True):
        for size, maximum, error in ((1,4096,-1), (257,73,-1), (257,73,615), (2147483647,4096,-1), (0,4096,-1)):
            rows, payload = observe("data", files / "data", pipe, "chunks", size, maximum=maximum, error=error)
            if error >= 0:
                assert payload == (files / "data").read_bytes()[:error] and rows[-2].startswith(b"stop -5 ")
    for rate in ("-", "film", "24000/1001", "0", "1/0", "-2"):
        observe("mjpeg", files / "mjpeg", False, "chunks", 257, rate)

    def subtitle(exe):
        info = run([exe, "decode", files / "dvbsub", raw])
        return info, raw.read_bytes()
    assert paired("decoded_subtitle", apps["subtitle"], subtitle)[1]

    images = pictures(work, stock / "ffmpeg", samples)
    _, cases = corpus(images)
    wire = b"".join(struct.pack("<IBB", len(data), ext, mime) + data for _, data, ext, mime in cases)
    scores = [run([exe], wire).splitlines() for exe in apps["mjpeg_scores"]]
    for (label, *_), ref, new in zip(cases, *scores, strict=True):
        assert ref == new, (label, ref, new)
        counts["probe_scores_and_winner"] += 1
    counts["instrumented_boundary_clients"] = 2
    return dict(counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured default FFmpeg 8.1.1 with ffmpeg and ffprobe")
    parser.add_argument("samples", type=Path, help="FATE samples root")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--sanitizer-cc", help="compiler with ASan and UBSan runtimes installed")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        results = check(args.stock.resolve(), Path(temp), args.native.resolve(), args.samples.resolve(), args.sanitizer_cc)
        print(json.dumps(results))
        if args.report:
            args.report.write_text(json.dumps(results, indent=2) + "\n")
