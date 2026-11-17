"""Prepare original FATE images and deterministic encoded frames for the named demuxers."""
import argparse
from pathlib import Path
import shutil
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from imagepipe.build import PIPES

# Paths are relative to the FFmpeg FATE sample collection.
FATE = {
    "dds": "dds/fate_monob.dds", "dpx": "dpx/lena_4x_concat.dpx", "exr": "exr/rgb_b44a_half_negative_4x4.exr",
    "gif": "gif/m4nb.gif", "j2k": "jpeg2000/itu-iso/codestreams_profile0/p0_11.j2k", "jpegxs": "jxs/lena.jxs",
    "pictor": "pictor/MFISH.PIC", "psd": "psd/duotone-color.psd", "qdraw": "quickdraw/TRU256.PCT",
    "sgi": "sgi/libav_rgb24.sgi", "sunrast": "sunraster/lena-1bit-rle.sun", "tiff": "tiff/zip_rgbf32le.tif",
    "webp": "webp/rgba_q80.webp", "xbm": "xbm/xl.xbm", "jpegxl": "jxl/belgium.jxl",
}


def authored():
    w, h = 64, 48
    sensor = b"".join(struct.pack("<H", (x * 691 + y * 503) & 65535) for y in range(h) for x in range(w))
    def tag(code, payload):
        return struct.pack("<II", code, len(payload)) + payload
    cri = tag(1, b"DVCC") + tag(100, struct.pack("<4I", w, h, 88, 1)) + tag(101, bytes(4)) + tag(103, sensor)
    gem = struct.pack(">8H", 1, 8, 1, 1, 32, 32, w, h) + b"".join(
        bytes([128, w // 8]) + bytes((x * 19 + y * 11) & 255 for x in range(w // 8)) for y in range(h))
    thumbnail = bytearray(8192)
    thumbnail[:7] = b"PCD_OPA"
    thumbnail[10:12] = struct.pack("<H", 1)
    thumbnail.extend(bytes((x * 11 + x // 192) & 255 for x in range(192 * 128 * 3 // 2)))
    return {"cri": cri, "gem": gem, "photocd": thumbnail,
            "pgx": b"PG ML + 8 4 3\n" + bytes(range(0, 240, 20)),
            "svg": b'<svg xmlns="http://www.w3.org/2000/svg" width="4" height="3"><rect width="4" height="3" fill="blue"/></svg>\n',
            "xpm": b'/* XPM */\nstatic const char *image[] = {\n"4 3 3 1",\n". c #000000",\n"a c #f16e21",\n"b c #199dea",\n"..ab",\n"abba",\n"ba.b"\n};\n'}


def prepare(ffmpeg, samples, out):
    handmade = authored()
    # The 37th input exercises the unmodified original JPEG XL implementation.
    for name in (*PIPES, "jpegxl"):
        folder = out / name
        folder.mkdir(parents=True, exist_ok=True)
        if name in FATE:
            original = samples / FATE[name]
            shutil.copyfile(original, folder / original.name)
        elif name in handmade:
            (folder / ("pattern." + name)).write_bytes(handmade[name])
        else:
            codec = "mjpeg" if name == "jpeg" else name
            frame = bytes((x * 19 + y * 23 + c * 67) & 255 for y in range(48) for x in range(64) for c in range(3))
            encoding = ["-pix_fmt", "rgba"] if name == "vbn" else []
            image = subprocess.check_output([ffmpeg, "-nostdin", "-v", "error", "-threads", "1", "-f", "rawvideo",
                  "-pixel_format", "rgb24", "-video_size", "64x48", "-i", "pipe:0", "-frames:v", "1", "-threads", "1",
                  "-c:v", codec, *encoding, "-f", "image2pipe", "pipe:1"], input=frame)
            (folder / ("pattern." + name)).write_bytes(image)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("ffmpeg", "samples", "out"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    prepare(args.ffmpeg.resolve(), args.samples.resolve(), args.out.resolve())
