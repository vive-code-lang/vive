"""Check H.264 spatial predictors against FFmpeg's selected functions and full streams."""
import argparse
import collections
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
UP = HERE / "upstream"
sys.path[:0] = [str(UP), str(HERE)]
from build import PIN, REPO
from h264_idct_check import decode, link_line, run
from h264_pred_streams.generate_lossless import FIXTURES, FRAMES, WIDTH, HEIGHT, source_pixels
from h264_pred_build import ENTRIES, H264_ENTRIES, OUT

MODES = ("vertical", "horizontal", "dc", "plane", "left_dc", "top_dc", "midpoint",
         "down_left", "down_right", "vertical_right", "horizontal_down", "vertical_left", "horizontal_up")


CHROMA_MODES = (*MODES[:7], "left0_top", "left1_top", "left0", "left1")


def guard(tmp, stock, build, cc):
    obj = tmp / "guard.o"
    ref = tmp / "reference.o"
    objects = [str(ref)]
    exe = tmp / "guard"
    flags = ["-std=c11", "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    run(cc, *flags, "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", stock / "src",
        "-c", stock / "src/libavcodec/h264pred.c", "-o", ref)
    run(cc, *flags, "-I", stock, "-I", stock / "src", "-I", UP,
        "-c", UP / "h264_pred_guard.c", "-o", obj)
    for name in ENTRIES:
        generated = tmp / (name + ".o")
        run(cc, *flags, "-I", REPO / "core/runtime", "-c", build.parent / "link" / (name + ".c"), "-o", generated)
        objects.append(str(generated))
    cmd = [arg for arg in link_line(stock) if arg != "-Qunused-arguments"
           and not (arg.startswith("fftools/") and arg.endswith(".o"))]
    cmd[0] = cc
    i = cmd.index("ffmpeg_g")
    cmd[i:i+1] = [str(exe), str(obj), *objects, "-fsanitize=address,undefined"]
    run(*cmd, cwd=stock)
    return run(exe, capture_output=True, text=True).stdout.strip()


def tracing(tmp, build, cc):
    capture, archive, exe = (tmp / n for n in ("capture.o", "libvive_h264_pred.a", "ffmpeg"))
    objects = []
    for name in ENTRIES:
        obj = tmp / (name + "-trace.o")
        interpose = [f"-Dvive_{name}=vive_traced_{name}"] if name in H264_ENTRIES else []
        run(cc, "-O3", "-std=c11", "-fPIC", "-I", REPO / "core/runtime",
            *interpose, "-c", build.parent / "link" / (name + ".c"), "-o", obj)
        objects.append(obj)
    run(cc, "-O3", "-std=c11", "-I", UP, "-c", UP / "h264_pred_capture.c", "-o", capture)
    run("ar", "rcs", archive, capture, *objects)
    cmd = link_line(build)
    cmd[cmd.index("ffmpeg_g")] = str(exe)
    cmd[cmd.index("-lvive_h264_pred")] = str(archive)
    run(*cmd, cwd=build)
    return exe


def generated(encoder, tmp, depth):
    width, height, frames = 128, 112, 16
    raw = bytearray()
    for t in range(frames):
        for component, (w, h) in enumerate(((width,height),(width//2,height//2),(width//2,height//2))):
            for y in range(h):
                for x in range(w):
                    mode = (x // 32 + y // 32 + t) % 4
                    if mode == 0:
                        value = ((x ^ (x >> 2)) * 13 + t) & 255
                    elif mode == 1:
                        value = ((y ^ (y >> 2)) * 11 + t) & 255
                    elif mode == 2:
                        value = 30 + ((x // 32 + y // 32 + t) % 6) * 31
                    else:
                        value = 25 + (2 * x + y + 7 * t) % 211
                    value = (value + 27 * component) & 255
                    if depth == 8:
                        raw.append(value)
                    else:
                        raw.extend(struct.pack("<H", (value << 2) | (t & 3)))
    fmt = "yuv420p" if depth == 8 else "yuv420p10le"
    stream = tmp / f"intra16-{depth}.h264"
    run(encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", fmt, "-s", f"{width}x{height}",
        "-r", "16", "-i", "pipe:0", "-c:v", "libx264", "-profile:v", "high" if depth == 8 else "high10",
        "-pix_fmt", fmt, "-crf", "24", "-x264-params",
        "keyint=1:min-keyint=1:scenecut=0:analyse=none:8x8dct=0:threads=1", "-f", "h264", stream, input=raw)
    return stream, fmt, frames, width * height * 3 // 2 * (1 + (depth > 8))


def compare(tmp, stock, checked, traced, stream, fmt, frames, frame_bytes, evidence):
    target = decode(stock / "ffmpeg", stream, fmt)
    if stream.stem in dict(FIXTURES):
        assert target == source_pixels(fmt), stream
    actual = decode(checked / "ffmpeg", stream, fmt)
    path = tmp / (stream.stem + ".records")
    path.write_bytes(b"")
    instrumented = decode(traced, stream, fmt, {**os.environ, "VIVE_H264_PRED_TRACE": str(path)})
    assert actual == target == instrumented and len(target) == frames * frame_bytes, stream
    counts = collections.Counter()
    for depth, side, mode in struct.iter_unpack("3B", path.read_bytes()):
        assert 8 <= depth <= 14 and side in (4, 8, 16, 40, 48, 68, 72, 80, 100, 104, 112)
        if side < 32:
            counts[f"{side}x{side}/{MODES[mode]}"] += 1
        elif side < 64:
            counts[f"chroma8x{side-32}/{CHROMA_MODES[mode]}"] += 1
        else:
            group = {68:"add4",72:"add8",80:"filter_add8",100:"chroma_add8x8",
                     104:"chroma_add8x16",112:"add16"}[side]
            counts[f"{group}/{MODES[mode]}"] += 1
    if evidence:
        (evidence / stream.name).write_bytes(stream.read_bytes())
        (evidence / path.name).write_bytes(path.read_bytes())
        (evidence / (stream.stem + ".rawvideo")).write_bytes(target)
    return dict(pixel_format=fmt, frames=frames, raw_bytes=len(target), callbacks=dict(sorted(counts.items())))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, default=OUT / "vive")
    p.add_argument("--encoder", type=Path)
    p.add_argument("--extended", type=Path, help="directory with the frozen H.264 reconstruction streams")
    p.add_argument("--json", type=Path)
    p.add_argument("--evidence", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = p.parse_args()
    stock, checked = args.stock.resolve(), args.vive.resolve()
    if args.evidence:
        args.evidence.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as w:
        tmp = Path(w)
        result = dict(ffmpeg_commit=PIN, sanitized=guard(tmp, stock, checked, args.cc), streams={})
        traced = tracing(tmp, checked, args.cc)
        streams = []
        if args.extended:
            reference = json.loads((UP / "h264_idct_blocks_results.json").read_text())
            for name, row in reference["streams"].items():
                streams.append((args.extended / (name + ".h264"), row["pixel_format"], row["frames"], row["raw_bytes"] // row["frames"]))
        else:
            for name in ("baseline", "high", "high10"):
                fmt = "yuv420p10le" if name == "high10" else "yuv420p"
                streams.append((HERE / "results/h264-idct/streams" / (name + ".h264"), fmt, 48,
                                320 * 192 * 3 // 2 * (2 if name == "high10" else 1)))
        if args.extended and not args.encoder:
            for d in (8, 10):
                clip = args.extended / f"intra16-{d}.h264"
                if clip.is_file():
                    streams.append((clip, "yuv420p" if d == 8 else "yuv420p10le",
                                    16, 128 * 112 * 3 // 2 * (1 + (d > 8))))
        if args.encoder:
            streams.extend(generated(args.encoder, tmp, depth) for depth in (8, 10))
        for tag, fmt, frame_bytes in (("420", "yuv420p", 160 * 128 * 3 // 2),
                                      ("422", "yuv422p10le", 160 * 128 * 4)):
            streams.extend((path, fmt, 3, frame_bytes) for path in
                           sorted((HERE / "h264_pred_streams").glob(f"mbaff{tag}-*.h264")))
        for name, fmt in FIXTURES:
            n = WIDTH * HEIGHT * (3 if fmt == "yuv420p" else 4) // 2
            streams.append((HERE / "h264_pred_streams" / (name + ".h264"), fmt, FRAMES, n))
        for stream, fmt, frames, frame_bytes in streams:
            result["streams"][stream.stem] = compare(tmp, stock, checked, traced, stream, fmt,
                                                     frames, frame_bytes, args.evidence)
        counts = set().union(*(s["callbacks"] for s in result["streams"].values()))
        expected = {f"chroma8x{height}/{mode}" for height in (8, 16) for mode in CHROMA_MODES}
        if args.encoder or any(s[0].stem.startswith("intra16-") for s in streams):
            expected.update(f"16x16/{m}" for m in MODES[:7])
            expected.update(f"4x4/{m}" for m in MODES if m != "plane")
            if args.extended:
                expected.update(f"8x8/{m}" for m in MODES if m != "plane")
        expected.update(f"{key}/{mode}" for key in
                        ("add4","add8","filter_add8","add16","chroma_add8x8","chroma_add8x16")
                        for mode in MODES[:2])
        assert expected <= counts, expected - counts
        data = json.dumps(result, indent=2) + "\n"
        if args.json:
            args.json.write_text(data)
        print(data, end="")


if __name__ == "__main__":
    main()
