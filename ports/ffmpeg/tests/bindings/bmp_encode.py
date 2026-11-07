"""Exercise palette refusal and row padding through the public BMP C exports."""
import ctypes as ct
import os
from pathlib import Path
import subprocess
import sys
import tempfile

FFMPEG = Path(__file__).resolve().parents[2]
CORE = FFMPEG.parents[1] / "core"
sys.path.insert(0, str(FFMPEG))
from native_exports import export_sources


def check(lib):
    view = [ct.c_void_p, ct.c_size_t]
    word = ct.c_uint64
    palette = lib.vive_bmp_encode_palette
    palette.argtypes, palette.restype = view * 2 + [word, word], ct.c_bool
    colors = [0xDA102030, 0xEB405060, 0xFC708090]
    for endian in ("little", "big"):
        src = b"".join(color.to_bytes(4, endian) for color in colors)
        for input_size, output_size in ((9, 70), (12, 64)):
            packet = bytearray([0xA7] * 70)
            dest = (ct.c_ubyte * len(packet)).from_buffer(packet)
            assert not palette(src, input_size, dest, output_size, 10, endian == "big")
            assert packet == bytes([0xA7] * 54) + bytes.fromhex("30201000 60504000") + bytes([0xA7] * 8)

    rows = lib.vive_bmp_encode_rows
    rows.argtypes, rows.restype = view * 3 + [word] * 7, ct.c_bool
    for width in range(1, 5):
        first, second = b"abcd"[:width], b"efgh"[:width]
        packet = bytearray([0xA7] * 10)
        dest = (ct.c_ubyte * len(packet)).from_buffer(packet)
        assert rows(first, width, second, width, dest, 8, 0, 5, 5, width, 4, 2, 0)
        assert packet == second.ljust(4, b"\x00") + first.ljust(4, b"\x00") + b"\xa7\xa7"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        sources = export_sources(CORE / ".lake/build/bin/nativeC", folder, [
            (FFMPEG / "bmp/encode.vive", ["bmp_encode_palette", "bmp_encode_rows"]),
        ])
        library = folder / "bmp.so"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-shared", "-fPIC",
                        "-I", CORE / "runtime", *sources, "-o", library], check=True)
        check(ct.CDLL(str(library)))
