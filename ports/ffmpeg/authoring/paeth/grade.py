"""Grade independently authored Paeth row procedures against real PNG files and all byte triples."""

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
import zlib

import tiktoken

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check import compile_candidate
from fixtures import execute, verify_reference
from reference import REVISION, ROOT


def chunk(kind, payload):
    return (struct.pack(">I", len(payload)) + kind + payload +
            struct.pack(">I", zlib.crc32(kind + payload)))


def stock_rows(reference, rng):
    formats = [(1, 8, 0, "gray"), (2, 16, 0, "gray16be"), (3, 8, 2, "rgb24"),
               (4, 8, 6, "rgba"), (6, 16, 2, "rgb48be"), (8, 16, 6, "rgba64be")]
    for bpp, depth, color, pixel_format in formats:
        for width in (1, 17, 128):
            size = width * bpp
            above, row = rng.randbytes(size), rng.randbytes(size)
            ihdr = struct.pack(">IIBBBBB", width, 2, depth, color, 0, 0, 0)
            png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr) +
                   chunk(b"IDAT", zlib.compress(b"\0" + above + b"\4" + row)) + chunk(b"IEND", b""))
            raw = execute([reference, "-v", "error", "-xerror", "-threads", "1", "-f", "image2pipe",
                           "-c:v", "png", "-i", "pipe:0", "-frames:v", "1", "-pix_fmt", pixel_format,
                           "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"], png)
            assert len(raw) == 2 * size and raw[:size] == above
            yield "stock_png", row, above, bpp, raw[size:]


def model(row, above, bpp):
    result = bytearray()
    for i, residual in enumerate(row):
        left = result[i-bpp] if i >= bpp else 0
        up = above[i]
        corner = above[i-bpp] if i >= bpp else 0
        p = left + up - corner
        prediction = min((left, up, corner), key=lambda value: abs(p - value))
        result.append((residual + prediction) & 255)
    return bytes(result)


def cases(reference):
    rng = random.Random(239)
    yield from stock_rows(reference, rng)
    for bpp in range(1, 9):
        for size in sorted({0, 1, bpp-1, bpp, bpp+1, 17, 63, 257, 4097}):
            row, above = rng.randbytes(size), rng.randbytes(size)
            yield "modeled", row, above, bpp, model(row, above, bpp)
        yield "refusal", bytes(11), bytes(10), bpp, None
        yield "refusal", bytes(10), bytes(11), bpp, None
    for bpp in (0, 9, 256, (1 << 64) - 1):
        for size in (0, 13):
            yield "refusal", bytes(size), bytes(size), bpp, None


def grade(source, args, tmp, vectors):
    library, error = compile_candidate(source, args.native_c.resolve(), args.cc, tmp, entries=[("paeth_row",)])
    report = {"source": source.name, "build": error or "passed",
              "source_tokens": {name: len(tiktoken.get_encoding(name).encode(source.read_text()))
                                for name in ("o200k_base", "cl100k_base")}}
    if error:
        return report
    fn = library.vive_paeth_row
    fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t, ct.c_uint64, ct.POINTER(ct.c_uint64)]
    fn.restype = ct.c_bool
    totals = {"stock_png": 0, "modeled": 0, "refusal": 0}
    for category, row, above, stride, expected in vectors:
        for offset in (0, 1, 3):
            prefix, suffix = b"\xa5" * offset, b"\x5a" * 5
            original, previous = prefix + row + suffix, prefix + above + suffix
            dst, src = ct.create_string_buffer(original, len(original)), ct.create_string_buffer(previous, len(previous))
            written = ct.c_uint64(0xcafe)
            accepted = fn(ct.byref(dst, offset), len(row), ct.byref(src, offset), len(above), stride, ct.byref(written))
            valid = expected is not None
            if (accepted != valid or written.value != (len(row) if valid else 0xcafe) or
                    dst.raw != prefix + (expected if valid else row) + suffix or src.raw != previous):
                return {**report, "first_failure": {"category": category, "row_bytes": len(row),
                                                    "bpp": stride, "alignment_offset": offset}}
            totals[category] += 1
    binary = tmp / "exhaustive"
    subprocess.run([args.cc, "-std=c11", "-O3", HERE / "exhaustive.c", library._name, "-o", binary], check=True)
    result = subprocess.run([binary], capture_output=True, text=True)
    if result.returncode:
        return {**report, "passed": totals, "first_failure": result.stderr.strip()}
    return {**report, "passed": totals, "exhaustive_left_up_corner_triples": 256**3}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference", type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    p.add_argument("--compiler-revision", required=True)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--report", type=Path)
    p.add_argument("sources", type=Path, nargs="+")
    args = p.parse_args()
    ref = args.reference.resolve()
    banner = verify_reference(ref)
    if any("--enable-libvive" in line for line in banner):
        p.error("supply the unmodified stock FFmpeg decoder as --reference")
    version = banner[0]
    result = {"ffmpeg_revision": REVISION, "stock_ffmpeg": version, "core_revision": args.compiler_revision,
              "protocol_revision": "bb40cecf45146be8fce49f81947220f8eb60d489",
              "tiktoken_version": tiktoken.__version__, "cc": execute([args.cc, "--version"]).decode().splitlines()[0]}
    vectors = list(cases(ref))
    result["unique_stock_png_files"] = sum(case[0] == "stock_png" for case in vectors)
    result["candidates"] = []
    for source in args.sources:
        with tempfile.TemporaryDirectory() as tmp:
            result["candidates"].append(grade(source.resolve(), args, Path(tmp), vectors))
    out = json.dumps(result, indent=2) + "\n"
    if args.report:
        args.report.write_text(out)
    print(out, end="")
    sys.exit(any(r["build"] != "passed" or "first_failure" in r for r in result["candidates"]))
