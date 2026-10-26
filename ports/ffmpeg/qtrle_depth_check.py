"""Compare every registered QTRLE depth to authored pixels and unmodified FFmpeg 8.1.1."""
import argparse
import ctypes as ct
import filecmp
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from qtrle_check import PIN, PTR, REPO, SENTINEL, SIZE, UP, WORD, build_api, chunk, link_line

DEPTHS = (1, 2, 4, 8, 16, 24, 32, 33, 34, 36, 40)
GROUP = {1: 16, 2: 16, 4: 8, 8: 4, 16: 1, 24: 1, 32: 1}
MOVIES = {1: "Animation-Monochrome.mov", 2: "Animation-4Greys.mov", 4: "Animation-16Greys.mov",
          8: "criticalpath-credits.mov", 16: "mr-cork-rle.mov", 24: "aletrek-rle.mov",
          32: "ultra_demo_720_480_32bpp_rle.mov"}
CACHED = REPO / ".research-cache/ffmpeg"


def pixel_bytes(bits):
    return max(1, bits // 8)


def payload(group, bits):
    value = 0
    for pixel in group:
        value = (value << bits) | pixel
    return value.to_bytes(len(group) * bits // 8, "big")


def frame_bytes(rows, w, bits, endian):
    return b"".join(pixel.to_bytes(pixel_bytes(bits), endian if bits == 16 else "big")
                    for row in rows for pixel in sum(row, [])[:w])


def fixtures(depth, seed=211, endian=sys.byteorder):
    bits = depth - 32 if depth > 32 else depth
    g = GROUP[bits]
    w, h = g * 4 - (g > 1), 4
    rng = random.Random(seed)
    def group():
        return [rng.getrandbits(bits) for _ in range(g)]
    def run(n, values):
        return bytes([n & 255]) + b"".join(payload(v, bits) for v in values)
    # Each operation is (groups skipped, encoded run). The one-bit format carries
    # skips on every operation and signals new rows in bit 7 of their first skip.
    def program(rows):
        body = bytearray()
        for row in rows:
            for i, (skip, data) in enumerate(row):
                if bits == 1:
                    body.append(skip | (128 if i == 0 else 0))
                elif i == 0:
                    body.append(skip + 1)
                elif skip:
                    body.extend((0, skip + 1))
                body.extend(data)
            if bits != 1:
                body.append(255)
        return bytes(body) + (b"\0\0" if bits == 1 else b"\0")

    base = [[group() for _ in range(4)] for _ in range(h)]
    red, blue, green = group(), group(), group()
    delta = [r.copy() for r in base]
    delta[1][1:3] = [red, red]
    delta[2][0], delta[2][3] = blue, green
    follow = [r.copy() for r in delta]
    follow[0][0] = green
    solid = [[blue] * 4 for _ in range(h)]
    packets = {
        "key": chunk(program([[(0, run(4, row))] for row in base])),
        "delta": chunk(program([[(1, run(-2, [red]))],
                                [(0, run(1, [blue])), (2, run(1, [green]))]]), 1, 2, 0x80000000),
        "duplicate": chunk(b"\0"),
        "bad": chunk(program([[(0, run(1, [blue]))], [(0, run(-5, [red]))]]), 1, 2),
        "follow": chunk(program([[(0, run(1, [green]))]]), 0, 1),
        "key2": chunk(program([[(0, run(-4, [blue]))]] * h)),
        "palette-only": chunk(b"\0\0" if bits == 1 else b"\1\xff", 0, 1),
        "short-palette": chunk(b"\0"),
    }
    frames = {n: frame_bytes(rows, w, bits, endian) for n, rows in
              [("key", base), ("delta", delta), ("follow", follow), ("key2", solid)]}
    return bits, w, h, packets, frames


def palette(seed):
    return b"".join(((0x01234567 * i + seed) & 0xffffffff).to_bytes(4, sys.byteorder) for i in range(256))


class Direct:
    def __init__(self, build, tmp):
        so = tmp / "depth.so"
        link = build.parent / "link"
        subprocess.run([os.environ.get("CC", "cc"), "-shared", "-fPIC", "-O2", "-std=c11",
                        "-I", REPO / "core/runtime", link / "qtrle_depth.c", link / "qtrle_rgb24.c",
                        "-o", so], check=True)
        self.lib = ct.CDLL(str(so))
        self.d = self.lib.vive_qtrle_depth
        self.rgb = self.lib.vive_qtrle_rgb24
        for fun, words in [(self.d, 6), (self.rgb, 4)]:
            fun.restype = ct.c_bool
            fun.argtypes = [PTR, SIZE, PTR, SIZE, *([WORD] * words), ct.POINTER(WORD)]

    def call(self, depth, data, buf, guard, width, height, pitch, flip, big, expected, *, size=None):
        before = bytes(buf)
        at = ct.addressof((ct.c_ubyte * len(buf)).from_buffer(buf)) + guard
        args = [data, len(data), at, len(buf)-2*guard if size is None else size, width, height, pitch, flip]
        out = WORD(SENTINEL)
        if depth == 24:
            valid = self.rgb(*args, ct.byref(out))
        else:
            valid = self.d(*args, depth, big, ct.byref(out))
        assert (valid, out.value) == (expected is not None, SENTINEL if expected is None else expected), (
            depth, width, flip, data.hex(), valid, out.value, expected)
        if not valid:
            assert bytes(buf) == before


def direct_checks(d, depth):
    count = 0
    for seed in (211, 124, 1829, 15877):
        for big in ([0, 1] if depth == 16 else [int(sys.byteorder == "big")]):
            bits, w, h, packets, imgs = fixtures(depth, seed, "big" if big else "little")
            row = w * pixel_bytes(bits)
            pitch, guard = row + 11, 17
            for flip in (0, 1):
                buf = bytearray([0xa5]) * (2*guard + (h-1)*pitch + row)
                for name, kind, expected in (("key", 2, "key"), ("delta", 1, "delta"), ("duplicate", 0, "delta"),
                                             ("bad", None, "delta"), ("follow", 1, "follow"), ("key2", 2, "key2"),
                                             ("palette-only", 0, "key2"), ("short-palette", 0, "key2")):
                    d.call(depth, packets[name], buf, guard, w, h, pitch, flip, big, kind)
                    want = bytearray([0xa5]) * len(buf)
                    for y in range(h):
                        at = guard + (h-1-y if flip else y) * pitch
                        want[at:at+row] = imgs[expected][y*row:(y+1)*row]
                    assert buf == want, (depth, name, flip)
                    count += 1
                for malformed in (packets["key"][:-1], packets["delta"][:-2], chunk(b"", h, 1),
                                  struct.pack(">I", 3), b"\x00"):
                    d.call(depth, malformed, buf, guard, w, h, pitch, flip, big, None)
                    count += 1
                d.call(depth, packets["follow"], buf, guard, w, h, pitch, flip, big, None,
                       size=len(buf)-2*guard-1)
                count += 1
    bits = depth - 32 if depth > 32 else depth
    g = GROUP[bits]
    rng = random.Random(2026)
    groups = [[rng.getrandbits(bits) for _ in range(g)] for _ in range(128)]
    fields = b"".join(payload(v, bits) for v in groups[1:])
    if bits == 1:
        body = b"\x80\xff\x00\x80" + payload(groups[0], bits) + b"\x00\x7f" + fields + b"\x00\x00"
    else:
        body = b"\x01\x80" + payload(groups[0], bits) + b"\x7f" + fields + b"\xff"
    width = 255 * g
    pixels = frame_bytes([[groups[0]] * 128 + groups[1:]], width, bits, sys.byteorder)
    buf = bytearray(len(pixels))
    d.call(depth, chunk(body), buf, 0, width, 1, len(buf), 0, int(sys.byteorder == "big"), 2)
    assert buf == pixels, depth
    return count + 1


def history(exe, tmp, depth, strict, negative):
    bits, w, _, packets, imgs = fixtures(depth)
    directory = tmp / f"api-{int(strict)}-{negative}-{depth}"
    directory.mkdir()
    for name, data in packets.items():
        (directory / (name + ".pkt")).write_bytes(data)
    pals = {p: b"" for p in ("key", "delta", "bad", "key2", "palette-only", "short-palette")}
    if bits <= 8:
        pals = {p: palette(i * 0x1000189) for i, p in enumerate(pals, 1)}
        for name, pal in pals.items():
            (directory / (name + ".pal")).write_bytes(pal)
    run = subprocess.run([exe, directory, str(int(strict)), str(negative), str(w), str(depth)], capture_output=True)
    assert run.returncode == 0, (depth, strict, negative, run.stdout, run.stderr, run.returncode)
    status = {k: int(v) for k, v in (line.split() for line in run.stdout.decode().splitlines())}
    expected = {"key": ("key", "key"), "delta": ("delta", "delta"), "duplicate": ("delta", "delta"),
                "held-key": ("key", "key"), "held-delta": ("delta", "delta"), "key2": ("key2", "key2"),
                "held-key2": ("key2", "key2"), "palette-only": ("key2", "palette-only"),
                "short-palette": ("key2", "palette-only"), "after-palette": ("key2", "palette-only")}
    if strict:
        expected.update({"after-bad": ("delta", "delta"), "follow": ("follow", "delta")})
    for out, (pixels, pal) in expected.items():
        assert (directory / (out + ".frame")).read_bytes() == imgs[pixels] + pals[pal], (depth, out, strict, negative)
    published = (directory / "bad.frame").is_file()
    return {"negative_stride": bool(negative), "status": status, "verified_outputs": sorted(expected),
            "damaged_packet_published": published}


def refusal_client(vive, tmp):
    source, obj, exe = tmp / "reject.c", tmp / "reject.o", tmp / "reject"
    source.write_text('''#include <inttypes.h>
#include <stdio.h>
#include "qtrle_vive.h"
bool vive_qtrle_rgb24_pass(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t w,uint64_t h,
                          uint64_t p,uint64_t f,uint64_t paint,uint64_t *out) {
    fputs("VIVE_REFUSED_24\\n",stderr); return false;
}
bool vive_qtrle_depth_pass(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t w,uint64_t h,
                          uint64_t p,uint64_t f,uint64_t depth,uint64_t big,uint64_t paint,uint64_t *out) {
    fprintf(stderr,"VIVE_REFUSED_%" PRIu64 "\\n",depth); return false;
}
''')
    link = link_line(vive)
    subprocess.run([link[0], "-std=c11", "-I", UP, "-c", source, "-o", obj], check=True)
    link[link.index("ffmpeg_g")] = str(exe)
    link.insert(link.index("-lvive_qtrle"), str(obj))
    subprocess.run(link, cwd=vive, check=True)
    return exe


def official(stock, vive, samples, tmp):
    builds = {"stock": stock, "vive": vive}
    for build in builds.values():
        subprocess.run(["make", "-j2", "KEEP_FILES=1", "SAMPLES="+str(samples), "fate-qtrle"],
                       cwd=build, check=True)
    refuse = refusal_client(vive, tmp)
    result = {}
    for depth, name in MOVIES.items():
        movie = samples / "qtrle" / name
        info = json.loads(subprocess.check_output([stock / "ffprobe", "-v", "error", "-select_streams", "v:0",
            "-count_frames", "-show_entries", "stream=codec_name,pix_fmt,width,height,nb_read_frames",
            "-of", "json", movie]))["streams"][0]
        assert info["codec_name"] == "qtrle"
        flags = ["-v", "error", "-xerror", "-threads", "1", "-i", movie, "-map", "0:v:0",
                 "-fps_mode", "passthrough", "-pix_fmt", info["pix_fmt"], "-c:v", "rawvideo", "-f", "rawvideo"]
        receipts = {}
        for mode, build in builds.items():
            subprocess.run([build / "ffmpeg", "-y", *flags, tmp / (mode+".raw")], check=True)
            target = f"qtrle-{depth}bit"
            receipt = (build / "tests/data/fate" / (target+".rep")).read_text().strip()
            assert receipt.startswith(target+":0:"), receipt
            receipts[mode] = receipt
        assert filecmp.cmp(tmp/"stock.raw", tmp/"vive.raw", shallow=False), movie
        bad = subprocess.run([refuse, *flags, "pipe:1"], capture_output=True)
        tags = [int(line.split(b"_")[-1]) for line in bad.stderr.splitlines() if line.startswith(b"VIVE_REFUSED_")]
        assert bad.returncode and not bad.stdout and tags and len(set(tags)) == 1, (movie, bad.stderr)
        assert tags[0] in ([depth, depth + 32] if depth <= 8 else [depth]), (movie, tags[0])
        result[depth] = {"movie": name, **info, "visible_bytes_including_palette": (tmp/"stock.raw").stat().st_size,
                         "dispatch_depth": tags[0], "forced_refusal_status": bad.returncode, "fate": receipts}
    return result


def sanitized(vive, tmp):
    guard = tmp / "guard"
    subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O1", "-g", "-fsanitize=address,undefined",
                    "-fno-sanitize-recover=all", "-I", UP, "-I", REPO/"core/runtime",
                    UP/"qtrle_depth_guard.c", vive.parent/"link/qtrle_depth.c", "-o", guard], check=True)
    counts = {}
    for depth in DEPTHS:
        if depth == 24:  # The original RGB24 sanitizers guard this separately.
            continue
        bits, w, h, packets, _ = fixtures(depth)
        key = packets["key"]
        subprocess.run([guard, str(depth), str(w), str(h), str(w * pixel_bytes(bits))], input=key, check=True)
        counts[depth] = len(key) + 513
    return counts


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, default=CACHED / "qtrle-depth/stock")
    p.add_argument("--vive", type=Path, default=CACHED / "qtrle-depth/vive")
    p.add_argument("--samples", type=Path, help="official FATE samples root containing qtrle/")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    stock, vive = args.stock.resolve(), args.vive.resolve()
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        direct = Direct(vive, tmp)
        native, checked = build_api(stock, tmp, "stock"), build_api(vive, tmp, "vive")
        result = {"ffmpeg": PIN, "depths": {}}
        result["callback_imports"] = {}
        for mode, build in (("stock", stock), ("vive", vive)):
            nm = subprocess.check_output(["nm", "-u", build/"libavcodec/qtrle.o"], text=True)
            symbols = sorted(s for line in nm.splitlines() if line.split()
                             and (s := line.split()[-1].lstrip("_")).startswith("vive_qtrle_"))
            assert symbols == ([] if mode == "stock" else ["vive_qtrle_depth_pass", "vive_qtrle_rgb24_pass"])
            result["callback_imports"][mode] = symbols
        for depth in DEPTHS:
            result["depths"][depth] = {"direct": direct_checks(direct, depth),
                                       "stock": history(native, tmp, depth, False, 0),
                                       "vive": [history(checked, tmp, depth, True, flip) for flip in (0, 1)]}
        result["unsupported_depths"] = [0, 3, 5, 12, 15, 31, 35, 48, 64]
        for depth in result["unsupported_depths"]:
            direct.call(depth, chunk(b"\0"), bytearray(64), 0, 4, 4, 8, 0, 0, None)
            for exe in (native, checked):
                refused = subprocess.run([exe, tmp, "1", "0", "4", str(depth)], capture_output=True)
                assert refused.returncode == 2 and b"Unsupported colorspace" in refused.stderr, depth
        if args.samples:
            result["movies"] = official(stock, vive, args.samples.resolve(), tmp)
        if args.sanitize:
            result["asan_ubsan_packets"] = sanitized(vive, tmp)
    data = json.dumps(result, indent=2) + "\n"
    if args.report:
        args.report.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
