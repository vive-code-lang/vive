"""Compare the registered hardware encoder's HEVC parameter builder with the pinned implementation."""
import argparse
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.tests.hw_parameters import registered_probe

PARAMS = Path("libavcodec/hw_base_encode_h265.c")
LEVELS = Path("libavcodec/h265_profile_level.c")
INIT = "ff_hw_base_encode_init_params_h265"
BACKENDS = (("hevc_vulkan", "vulkan_encode_h265"), ("hevc_vaapi", "vaapi_encode_h265"),
            ("hevc_d3d12va", "d3d12va_encode_hevc"))


def client(native, surface, work):
    return registered_probe(native, surface, work, HERE / "probe.c", params=PARAMS, levels=LEVELS,
                            init=INIT, original="stock_hevc_parameters", root="vive_hwe_parameters",
                            backends=BACKENDS, level_symbols=("ff_h265_guess_level", "ff_h265_get_profile"))


def decode(build, source, depth):
    fmt = "yuv420p" if depth == 8 else "yuv420p10le"
    return subprocess.check_output([build / "ffmpeg", "-nostdin", "-v", "error", "-xerror", "-threads", "1",
                                    "-f", "hevc", "-i", source, "-c:v", "rawvideo", "-pix_fmt", fmt,
                                    "-f", "rawvideo", "pipe:1"])


def independent_slices(native, surface, exe, work):
    count = total = 0
    for rec in json.loads((HERE / "slices.json").read_text()):
        width, height, depth = (rec[k] for k in ("width", "height", "depth"))
        args = list(map(str, (width, height, depth)))
        headers = [subprocess.check_output([exe, mode, *args]) for mode in ("original", "surface")]
        if not headers[0] or headers[0] != headers[1]:
            raise ValueError(f"{args}: constructed headers differ")
        original = work / "original.hevc"
        original.write_bytes(bytes.fromhex(rec["annex_b"]))
        units = re.split(rb"\x00\x00(?:\x00)*\x01", original.read_bytes())[1:]
        joined = work / "with-constructed-headers.hevc"
        joined.write_bytes(headers[1] + b"".join(b"\x00\x00\x00\x01" + u for u in units
                                                if ((u[0] >> 1) & 63) < 32))
        expected = decode(native, original, depth)
        y = width * height * (1 if depth == 8 else 2)
        chroma = y // 4
        planes = (expected[:y], expected[y:y+chroma], expected[y+chroma:])
        if len(expected) != y + 2 * chroma or [f"{zlib.adler32(b, 0):08x}" for b in planes] != rec["plane_crc"]:
            raise ValueError(f"{args}: the original decode differs from the independent VideoToolbox reference")
        for build in (native, surface):
            if decode(build, joined, depth) != expected:
                raise ValueError(f"{args}: rebuilt headers changed a decoded plane in {build}")
        count += 1
        total += len(expected)
    print(f"{count} independent x265 pictures with constructed headers, {total:,} decoded bytes match", flush=True)


def check(native, surface):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        exe = client(native, surface, work)
        subprocess.run([exe], check=True)
        independent_slices(native, surface, exe, work)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("surface", type=Path)
    a = parser.parse_args()
    check(a.native.resolve(), a.surface.resolve())
