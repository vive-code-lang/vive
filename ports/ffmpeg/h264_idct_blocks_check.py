"""Compare complete H.264 decodes and the active inverse-transform callbacks with FFmpeg 8.1.1."""
import argparse
import collections
from functools import partial
import json
import os
import re
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from h264_idct_check import HERE, UP, decode, dispatch_symbols, link_line, run
sys.path.insert(0, str(UP))
from build import PIN, REPO
from h264_idct_build import BLOCK_NAMES, NAMES, OUT

TAGS = ("4x4", "4x4_dc", "8x8", "8x8_dc", "inter16", "intra16", "inter8x8", "chroma420", "chroma422",
        "luma_dc_dequant", "chroma420_dc_dequant", "chroma422_dc_dequant", "bypass4", "bypass8")


def trace(tmp, build, cc):
    objs = []
    for name in (*NAMES, *BLOCK_NAMES):
        obj = tmp / (name + ".o")
        run(cc, "-O3", "-std=c11", "-fPIC", "-I", REPO / "core/runtime",
            "-Dvive_" + name + "=vive_traced_" + name,
            "-c", build.parent / "link" / (name + ".c"), "-o", obj)
        objs.append(obj)
    capture = tmp / "capture.o"
    run(cc, "-O3", "-std=c11", "-I", UP, "-c", UP / "h264_idct_blocks_capture.c", "-o", capture)
    archive = tmp / "libvive_h264_idct.a"
    run("ar", "rcs", archive, capture, *objs)
    cmd = link_line(build)
    exe = tmp / "ffmpeg"
    cmd[cmd.index("ffmpeg_g")] = str(exe)
    cmd[cmd.index("-lvive_h264_idct")] = str(archive)
    run(*cmd, cwd=build)
    return exe


def guards(tmp, stock, build, cc, sanitize):
    flags = ("-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all") if sanitize else ("-O2",)
    reports = []
    for source in ("h264_idct_blocks_guard.c", "h264_idct_word_guard.c"):
        exe = tmp / Path(source).stem
        run(cc, "-std=c11", *flags, "-I", stock, "-I", stock.parent / "src-stock", "-I", UP,
            "-I", REPO / "core/runtime", UP / source,
            *[build.parent / "link" / (name + ".c") for name in (*NAMES, *BLOCK_NAMES)],
            stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a", "-lm", "-pthread", "-o", exe)
        reports.append(run(exe, capture_output=True, text=True).stdout.strip())
    return "\n".join(reports)


def generated(encoder, tmp, pixfmt, profile, interlaced=False, lossless=False):
    width, height, count = 96, 80, 20
    subsampling = pixfmt[3:6]
    chroma_width = width if subsampling == "444" else width // 2
    chroma_height = height // 2 if subsampling == "420" else height
    depth = 10 if "10" in pixfmt else 8
    raw = bytearray()
    for t in range(count):
        for plane, (w, h) in enumerate(((width, height), (chroma_width, chroma_height), (chroma_width, chroma_height))):
            for y in range(h):
                for x in range(w):
                    # Mix smooth regions, edges and textured areas on all planes.
                    value = ((x // 8 * 21 + y // 8 * 29 + t + plane * 39) if x < w // 2 else
                             ((x * 3 + t * 2) ^ (y * 5 + plane * 53)) + ((x + t) // 8) * 7) & 255
                    if depth == 10:
                        raw.extend(struct.pack("<H", (value << 2) + (t & 3)))
                    else:
                        raw.append(value)
    stream = tmp / (pixfmt + ("-field" if interlaced else "") + ("-lossless" if lossless else "") + ".h264")
    run(encoder, "-hide_banner", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", pixfmt,
        "-s", f"{width}x{height}", "-r", "20", "-i", "pipe:0", "-c:v", "libx264",
        "-profile:v", profile, "-pix_fmt", pixfmt, "-qp" if lossless else "-crf", "0" if lossless else "26",
        "-x264-params", "threads=1:scenecut=0:keyint=10:cabac=0:bframes=0:8x8dct=1" +
                        (":interlaced=1:tff=1" if interlaced else ""),
        "-f", "h264", stream, input=raw)
    if lossless:
        stream.with_suffix(".yuv").write_bytes(raw)
    return stream, width * height + 2 * chroma_width * chroma_height, count


def with_depth(stream, depth, *, input_depth=10):
    # Preserve every CAVLC slice from the 10-bit encoder. This fixture uses
    # ordinary residual macroblocks and no inline PCM. Re-author only SPS
    # profile/bit depths to exercise the decoder's 9-, 12- and 14-bit paths.
    def ue(n):
        bits = f"{n + 1:b}"
        return "0" * (len(bits) - 1) + bits

    def rewrite(nal):
        if not nal or (nal[0] & 31) != 7:
            return nal
        rbsp = nal[1:].replace(bytes([0, 0, 3]), bytes(2))
        bits = "".join(f"{v:08b}" for v in rbsp).rstrip("0")
        pos = 24

        def take_ue():
            nonlocal pos
            zeros = bits.index("1", pos) - pos
            number = int(bits[pos + zeros:pos + 2 * zeros + 1], 2) - 1
            pos += 2 * zeros + 1
            return number

        take_ue()  # seq_parameter_set_id
        assert take_ue() == 1  # 4:2:0
        prefix = bits[8:pos]
        assert take_ue() == take_ue() == input_depth - 8
        bits = f"{244:08b}" + prefix + ue(depth - 8) * 2 + bits[pos:]
        escaped = bytearray([nal[0]])
        zeros = 0
        for i in range(0, len(bits), 8):
            byte = int(bits[i:i + 8].ljust(8, "0"), 2)
            if zeros == 2 and byte <= 3:
                escaped.append(3)
                zeros = 0
            escaped.append(byte)
            zeros = zeros + 1 if byte == 0 else 0
        return bytes(escaped)

    parts = re.split(b"(\x00\x00(?:\x00)?\x01)", stream)
    return b"".join(part if i % 2 else rewrite(part) for i, part in enumerate(parts))


def compare(stock, vive, traced, tmp, stream, fmt, depth, samples_per_frame, frame_count, *, evidence=None):
    path = tmp / (stream.stem + ".records")
    reference = decode(stock / "ffmpeg", stream, fmt)
    actual = decode(vive / "ffmpeg", stream, fmt)
    recorded = decode(traced, stream, fmt, {**os.environ, "VIVE_IDCT_CAPTURE_FILE": str(path)})
    assert reference == actual == recorded, stream
    assert len(reference) == frame_count * samples_per_frame * (1 + (depth > 8))
    if evidence:
        (evidence / stream.name).write_bytes(stream.read_bytes())
        (evidence / path.name).write_bytes(path.read_bytes())
        (evidence / (stream.stem + ".rawvideo")).write_bytes(reference)
    tally = collections.defaultdict(lambda: dict(calls=0, full=0, dc=0, skipped=0))
    for tag, bits, full, dc, skipped in struct.iter_unpack("5B", path.read_bytes()):
        assert bits == depth
        r = tally[TAGS[tag]]
        r["calls"] += 1
        r["full"] += full
        r["dc"] += dc
        r["skipped"] += skipped
    assert tally and (any(c["full"] for c in tally.values()) or tally.get("bypass4") or tally.get("bypass8"))
    if stream.with_suffix(".yuv").is_file():
        assert actual == stream.with_suffix(".yuv").read_bytes()
    return dict(pixel_format=fmt, frames=frame_count, raw_bytes=len(reference), callbacks=dict(sorted(tally.items())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, default=OUT / "stock")
    parser.add_argument("--vive", type=Path, default=OUT / "vive")
    parser.add_argument("--encoder", type=Path, help="FFmpeg with libx264 for additional chroma profiles")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--json", type=Path)
    parser.add_argument("--evidence", type=Path, help="retain exact encoded inputs, stock raw frames and per-call records")
    args = parser.parse_args()
    stock, vive = args.stock.resolve(), args.vive.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        result = dict(ffmpeg_commit=PIN, linked_checked_exports=dispatch_symbols(vive), streams={})
        assert not dispatch_symbols(stock)
        assert result["linked_checked_exports"] == sorted("vive_" + n for n in (*NAMES, *BLOCK_NAMES))
        result["direct"] = guards(tmp, stock, vive, args.cc, args.sanitize)
        result["sanitized"] = args.sanitize
        traced = trace(tmp, vive, args.cc)
        if args.evidence:
            args.evidence.mkdir(parents=True, exist_ok=True)
        decoded = partial(compare, stock, vive, traced, tmp, evidence=args.evidence)
        for name in ("baseline", "high", "high10"):
            depth = 10 if name == "high10" else 8
            fmt = "yuv420p10le" if depth == 10 else "yuv420p"
            stream = HERE / "results/h264-idct/streams" / (name + ".h264")
            result["streams"][name] = decoded(stream, fmt, depth, 320*192*3//2, 48)
        if args.encoder:
            result["encoder"] = run(args.encoder, "-version", capture_output=True, text=True).stdout.splitlines()[0]
            for fmt, profile, field in (("yuv422p", "high422", False), ("yuv422p10le", "high422", True),
                                        ("yuv444p", "high444", False), ("yuv444p10le", "high444", False)):
                stream, samples, frames = generated(args.encoder, tmp, fmt, profile, field)
                result["streams"][stream.stem] = decoded(stream, fmt,
                                                         10 if "10" in fmt else 8, samples, frames)
            for fmt in ("yuv420p", "yuv444p10le"):
                stream, samples, frames = generated(args.encoder, tmp, fmt, "high444", lossless=True)
                result["streams"][stream.stem] = decoded(stream,
                                                         fmt, 10 if "10" in fmt else 8, samples, frames)
                for tag in ("bypass4", "bypass8"):
                    assert result["streams"][stream.stem]["callbacks"][tag]["calls"]
            seed, samples, frames = generated(args.encoder, tmp, "yuv420p10le", "high10")
            for depth in (9, 12, 14):
                stream = tmp / f"cavlc-sps-{depth}.h264"
                stream.write_bytes(with_depth(seed.read_bytes(), depth))
                result["streams"][stream.stem] = decoded(stream,
                                                         f"yuv420p{depth}le", depth, samples, frames)
                assert result["streams"][stream.stem]["callbacks"]["inter8x8"]["full"]
                assert result["streams"][stream.stem]["callbacks"]["inter8x8"]["dc"]
        observed = set().union(*(s["callbacks"] for s in result["streams"].values()))
        required = set(TAGS) if args.encoder else set(TAGS[:7]) | {"chroma420", "luma_dc_dequant", "chroma420_dc_dequant"}
        assert required <= observed, required - observed
        text = json.dumps(result, indent=2) + "\n"
        if args.json:
            args.json.write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
