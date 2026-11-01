"""Check complete QOI packets against the pinned, unmodified FFmpeg executable."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "tests/bindings"))
from qoi_codec import CORE, SENTINEL, WORD, Codec, check_refusals, run
from reference import CACHE, RELEASE
sys.path.insert(0, str(HERE / "tests/unit"))
from qoi_wire import MARKER, packet


def original(built, reference, *, rgba=None, w=0, h=0):
    if rgba is not None:
        return run(reference, "-v", "error", "-f", "rawvideo", "-pixel_format", "rgba",
                   "-video_size", f"{w}x{h}", "-i", "pipe:0", "-frames:v", "1",
                   "-c:v", "qoi", "-f", "image2pipe", "pipe:1", data=rgba)
    return run(reference, "-v", "error", "-f", "image2", "-c:v", "qoi", "-i", built,
               "-frames:v", "1", "-pix_fmt", "rgba", "-f", "rawvideo", "pipe:1")


def check_planes(codec, decode_with_ffmpeg):
    w, h = 7, 5
    for channels in (3, 4):
        row = w * channels
        stride = row + 9
        cap = stride * (h - 1) + row
        rows = [bytes((37 * y + 91 * x) & 255 for x in range(row)) for y in range(h)]
        rgba = b"".join(line if channels == 4 else b"".join(line[i:i + 3] + b"\xff"
                        for i in range(0, row, 3)) for line in rows)
        formats = []
        for reverse in (0, 1):
            memory = bytearray(b"\xa5" * cap)
            for y, line in enumerate(rows):
                at = (h - 1 - y if reverse else y) * stride
                memory[at:at + row] = line
            encoded = codec.frame(codec.encode_frame, bytes(memory), 5 * w * h + 22,
                                  w, h, stride, channels, reverse, 1)
            formats.append(encoded)
            meta = WORD()
            assert codec.info(encoded, len(encoded), ct.byref(meta)) and meta.value == channels * 256 + 1
            assert decode_with_ffmpeg(encoded) == rgba
            dest = (ct.c_ubyte * (cap + 16))(*([0xA5] * (cap + 16)))
            n = WORD(SENTINEL)
            assert codec.decode_frame(encoded, len(encoded), ct.byref(dest, 8), cap,
                                      stride, channels, reverse, ct.byref(n))
            assert n.value == row * h and bytes(dest[8:-8]) == memory
            assert bytes(dest[:8]) == bytes(dest[-8:]) == b"\xa5" * 8
            codec.frame(codec.decode_frame, encoded, cap - 1, stride, channels, reverse, valid=False)
            codec.frame(codec.decode_frame, encoded, cap, row - 1, channels, reverse, valid=False)
            codec.frame(codec.encode_frame, bytes(memory), 5 * w * h + 22, w, h, stride,
                        channels, reverse, 2, valid=False)
        assert formats[0] == formats[1]


def check(codec, ffmpeg, temp, fate_images):
    path = temp / "frame.qoi"

    def decode_with_ffmpeg(src):
        path.write_bytes(src)
        return original(path, ffmpeg)

    def compare(w, h, raw):
        upstream = original(path, ffmpeg, rgba=raw, w=w, h=h)
        assert codec.dimensions(upstream[:14]) == (w, h)
        assert codec.frame(codec.decode, upstream, len(raw)) == raw
        ours = codec.frame(codec.encode, raw, 5 * w * h + 22, w, h)
        assert decode_with_ffmpeg(ours) == raw
        assert codec.frame(codec.decode, ours, len(raw)) == raw
        assert codec.frame(codec.encode, raw, len(ours), w, h) == ours
        codec.frame(codec.encode, raw, len(ours) - 1, w, h, valid=False)
        return ours

    # RUN, RGBA, RGB, DIFF, LUMA, INDEX, and a 62-pixel run crossing rows.
    body = bytes.fromhex("c1 ff fa 0a 64 09 fe 04 05 06 4c 9d a4 3f fd")
    colors = [(0, 0, 0, 255)] * 2 + [(250, 10, 100, 9), (4, 5, 6, 9), (2, 6, 4, 9),
                                     (1, 3, 253, 9)] + [(250, 10, 100, 9)] * 63
    raw = b"".join(bytes(pixel) for pixel in colors)
    for channels in (3, 4):
        src = packet(23, 3, body, channels, 1)
        want = raw if channels == 4 else b"".join(bytes((*p[:3], 255)) for p in colors)
        assert codec.frame(codec.decode, src, len(want)) == want == decode_with_ffmpeg(src)

    check_planes(codec, decode_with_ffmpeg)

    rng = random.Random(81)
    for n in (1, 61, 62, 63, 124, 125):
        compare(n, 1, bytes((0, 0, 0, 255)) * n)
    compare(23, 3, raw)
    compare(31, 17, rng.randbytes(31 * 17 * 4))
    compare(19, 11, bytes((i + i // 4) & 255 for i in range(19 * 11 * 4)))
    compare(2, 2, bytes(16))  # transparent black is already present at index zero

    check_refusals(codec)

    receipts = []
    if fate_images:
        images = sorted(fate_images.glob("*.qoi"))
        assert len(images) == 13, f"expected 13 retained fate-lavf-qoi frames, found {len(images)}"
        for image in images:
            src = image.read_bytes()
            w, h = codec.dimensions(src)
            raw = original(image, ffmpeg)
            assert codec.frame(codec.decode, src, w * h * 4) == raw
            ours = codec.frame(codec.encode, raw, 5 * w * h + 22, w, h)
            assert decode_with_ffmpeg(ours) == raw
            receipts.append({"image": image.name, "width": w, "height": h, "rgba_bytes": len(raw),
                             "stock_packet_bytes": len(src), "vive_rgba_packet_bytes": len(ours),
                             "stock_packet_decoded_by_vive_matches": True,
                             "vive_packet_decoded_by_stock_matches": True})
        print("All 13 retained fate-lavf-qoi frames match in both directions.")
    print("QOI cross-decoding, all six tags, both row directions, bad packets, and bounded writes passed.")
    return receipts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, default=CACHE / "build/ffmpeg")
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--fate-images", type=Path, help="retained fate-lavf-qoi output directory")
    parser.add_argument("--report", type=Path, help="write JSON results for a retained FATE run")
    args = parser.parse_args()
    assert run(args.reference, "-version").decode().splitlines()[0].startswith(f"ffmpeg version {RELEASE} ")
    with tempfile.TemporaryDirectory() as d:
        temp = Path(d)
        frames = check(Codec(temp, args.native_c.resolve(), args.cc), args.reference.resolve(), temp, args.fate_images)
    if args.report:
        args.report.write_text(json.dumps({"ffmpeg_release": RELEASE, "checks_passed": True,
                                          "fate_lavf_qoi_cross_decodes": frames}, indent=2) + "\n")


if __name__ == "__main__":
    main()
