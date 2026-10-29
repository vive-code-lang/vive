"""Check the standalone PNG decoder against independently drawn pixels and FFmpeg 8.1.1."""
import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import struct
import subprocess
import sys
import tempfile
import time
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import verify_reference
from png_check import SIGNATURE, apng, chunk, decode as reference_image, planes, png, scanlines
from reference import CACHE, RELEASE, REVISION, ROOT

REFERENCE = CACHE / "vive-png-scanlines/stock/ffmpeg"
FATE = ("png", "gray16be.png", "rgb48be.png")
DEPTHS = {0: (1, 2, 4, 8, 16), 2: (8, 16), 3: (1, 2, 4, 8), 4: (8, 16), 6: (8, 16)}
PROFILE_REFUSALS = {"trailing-after-iend", "two-complete-images", "data-after-zlib-before-final-idat", "image-limit"}


@dataclass(frozen=True)
class Vector:
    name: str
    data: bytes
    pixels: bytes
    width: int
    height: int
    stock_pixels: bytes | None = None

    @property
    def ffmpeg_pixels(self):
        return self.pixels if self.stock_pixels is None else self.stock_pixels


def chunks(data):
    at = len(SIGNATURE)
    while at < len(data):
        n = int.from_bytes(data[at:at+4], "big")
        yield data[at+4:at+8], data[at+8:at+8+n]
        at += 12 + n


def assemble(records):
    return SIGNATURE + b"".join(chunk(t, body) for t, body in records)


def vectors():
    result = []
    dims = ((1, 1), (1, 9), (8, 1), (3, 2), (7, 5), (9, 9), (17, 13), (35, 21))
    for ch in (2, 6):
        for adam in (0, 1):
            for i, (w, h) in enumerate(dims):
                data, fmt, samples, _ = png(w, h, ch, 8, adam, i % 5, seed=19)
                expected = samples if fmt == "rgba" else b"".join(samples[j:j+3] + b"\xff" for j in range(0, len(samples), 3))
                result.append(Vector(f"color{ch}-adam{adam}-{w}x{h}", data, expected, w, h))

    for color in (0, 4):
        for adam in (0, 1):
            for w, h in ((1, 1), (1, 9), (9, 1), (17, 13)):
                data, _, _, _ = png(w, h, color, 8, adam, 3, seed=47)
                grid = planes(w, h, color, 8, 47)
                expected = bytes(c for row in grid for p in row for c in (*([p[0]] * 3), p[-1] if color == 4 else 255))
                result.append(Vector(f"color{color}-depth8-adam{adam}-{w}x{h}", data, expected, w, h))
                if color == 0 and w == 17:
                    key = grid[0][1][0]
                    records = list(chunks(data))
                    records.insert(1, (b"tRNS", struct.pack(">H", key)))
                    transparent = bytes(c for row in grid for (g,) in row for c in (g, g, g, 0 if g == key else 255))
                    result.append(Vector(f"gray8-key-adam{adam}", assemble(records), transparent, w, h))

    # A nonzero unused high byte in a gray8 tRNS key is ignored by FFmpeg.
    header = struct.pack(">IIBBBBB", 3, 1, 8, 0, 0, 0, 0)
    records = [(b"IHDR", header), (b"tRNS", b"\x01\x00"),
               (b"IDAT", zlib.compress(bytes([0, 0, 1, 255]))), (b"IEND", b"")]
    expected = bytes([0, 0, 0, 0, 1, 1, 1, 255, 255, 255, 255, 255])
    result.append(Vector("gray8-key-0100", assemble(records), expected, 3, 1))

    for adam in (0, 1):
        w, h = 19, 13
        grid = planes(w, h, 2, 8, 37)
        key = (19, 59, 171)
        grid[0][-1] = grid[-1][0] = grid[h//2][w//2] = key
        grid[0][0] = (key[0], key[1], key[2]+1)
        expected = bytes(v for row in grid for px in row for v in (*px, 0 if px == key else 255))
        scan, _ = scanlines(grid, 2, 8, adam, 2)
        packed = zlib.compress(scan)
        for variant in ("low-tRNS", "masked-tRNS", "last-idat-tail"):
            key_words = tuple((0x5a00 if variant == "masked-tRNS" else 0) | b for b in key)
            header = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, adam)
            record = [(b"IHDR",header), (b"pHYs",struct.pack(">IIB",3780,3780,1)),
                      (b"PLTE",b"\x00\xde\xff"), (b"tRNS",struct.pack(">HHH",*key_words)),
                      (b"tEXt",b"Title\0checked pixels"), (b"viVe",b"private metadata"),
                      (b"viwe",b"future ancillary extension"), (b"IDAT",b"")]
            if variant == "low-tRNS":
                record += [(b"IDAT",bytes([v])) for v in packed] + [(b"IDAT",b"")]
            else:
                record += [(b"IDAT",packed[:1]), (b"IDAT",b""), (b"IDAT",packed[1:-2]),
                           (b"IDAT",packed[-2:] + (b"\0\0\xde\xad" if variant == "last-idat-tail" else b""))]
            record += [(b"tEXt",b"Comment\0after data"), (b"IEND",b"")]
            result.append(Vector(f"{variant}-adam{adam}",assemble(record),expected,w,h))
    return result


def rgba_from_raw(reference, width, height, fmt, samples):
    """Convert the original samples with stock swscale, without its PNG decoder."""
    command = [reference, "-nostdin", "-v", "error", "-filter_threads", "1",
               "-f", "rawvideo", "-pixel_format", fmt, "-video_size", f"{width}x{height}",
               "-i", "pipe:0", "-threads", "1", "-pix_fmt", "rgba", "-f", "rawvideo", "pipe:1"]
    return subprocess.run(command, input=samples, capture_output=True, check=True).stdout


def sampled_png(grid, color, depth, adam, metadata=()):
    w, h = len(grid[0]), len(grid)
    scan, _ = scanlines(grid, color, depth, adam, 3)
    compressed = zlib.compress(scan)
    return assemble([(b"IHDR", struct.pack(">IIBBBBB", w, h, depth, color, 0, 0, adam)),
                     *metadata, (b"IDAT", compressed[:3]), (b"IDAT", b""),
                     (b"IDAT", compressed[3:]), (b"IEND", b"")])


def sample_vectors(reference):
    for color, depths in DEPTHS.items():
        for depth in depths:
            if depth == 8 and color != 3:
                continue  # Covered by the original RGB and gray8 grids.
            for adam in (0, 1):
                for w, h in ((1, 1), (3, 9), (17, 13)):
                    data, fmt, source, _ = png(w, h, color, depth, adam, 3, seed=47)
                    if fmt == "gray":
                        pixels = bytes(c for g in source for c in (g, g, g, 255))
                    elif fmt == "rgb24":
                        pixels = b"".join(source[i:i+3] + bytes([255]) for i in range(0, len(source), 3))
                    else:
                        pixels = rgba_from_raw(reference, w, h, fmt, source)
                    yield Vector(f"color{color}-depth{depth}-adam{adam}-{w}x{h}", data, pixels, w, h)

    for adam in (0, 1):
        for depth in (1, 2, 4):
            mask = (1 << depth) - 1
            grid = [[((x + 2*y) & mask,) for x in range(13)] for y in range(9)]
            for key in (0, 1):
                data = sampled_png(grid, 0, depth, adam, [(b"tRNS", struct.pack(">H", key))])
                def gray_frames(use_stock):
                    frame = bytearray()
                    for row in grid:
                        for (value,) in row:
                            gray = value * 255 // mask
                            transparent = value == key
                            if use_stock:
                                # 8.1.1 discards mono tRNS and compares expanded gray for 2/4-bit files.
                                transparent = depth != 1 and gray == key
                            frame.extend((gray, gray, gray, 0 if transparent else 255))
                    return bytes(frame)
                yield Vector(f"gray{depth}-key{key}-adam{adam}", data, gray_frames(False), 13, 9, gray_frames(True))

        # Sparse PLTE, a partial tRNS (remaining entries default to opaque), and
        # an invalid index in the last pixel. PNG 3 requires opaque-black recovery.
        palette = [(239, 0, 1), (19, 99, 4), (14, 84, 25)]
        grid = [[((x + y) % 3,) for x in range(9)] for y in range(5)]
        grid[-1][-1] = (3,)
        metadata = [(b"PLTE", bytes(c for p in palette for c in p)), (b"tRNS", bytes([0, 89]))]
        pixels = bytes(c for row in grid for (i,) in row for c in
                       ((*palette[i], [0, 89, 255][i]) if i < 3 else (0, 0, 0, 255)))
        yield Vector(f"palette-partial-alpha-adam{adam}", sampled_png(grid, 3, 2, adam, metadata), pixels, 9, 5)

        for color, key, raw_fmt in ((0, (0x7a40,), "ya16be"),
                                    (2, (0x7a40, 0x8100, 0x017f), "rgba64be")):
            grid = planes(17, 9, color, 16, 37)
            grid[0][0] = grid[-1][-1] = key
            grid[0][1] = (*key[:-1], key[-1] ^ 1)
            metadata = [(b"tRNS", struct.pack(">" + "H" * len(key), *key))]
            raw = b"".join(struct.pack(">" + "H" * (len(px) + 1), *px, 0 if px == key else 65535)
                           for row in grid for px in row)
            pixels = rgba_from_raw(reference, 17, 9, raw_fmt, raw)
            yield Vector(f"color{color}-key16-low-byte-adam{adam}", sampled_png(grid, color, 16, adam, metadata),
                         pixels, 17, 9)

    # The low six bits of the last byte in each row are padding; the Up
    # filter still predicts the whole packed byte from the previous row.
    header = struct.pack(">IIBBBBB", 5, 2, 2, 0, 0, 0, 0)
    scan = bytes([0, 0x1b, 0x7f, 2, 0xe4 - 0x1b, (0x80 - 0x7f) & 255])
    pixels = bytes(c for v in (0, 1, 2, 3, 1, 3, 2, 1, 0, 2) for c in (v * 85, v * 85, v * 85, 255))
    yield Vector("gray2-nonzero-row-padding", assemble([(b"IHDR", header), (b"IDAT", zlib.compress(scan)),
                                                       (b"IEND", b"")]), pixels, 5, 2)

    rng = random.Random(20261026)
    grid = [[tuple(rng.randrange(65536) for _ in range(4)) for _ in range(131)] for _ in range(37)]
    grid[0][:4] = [(0, 65535, 0, 65535), (65535, 0, 65535, 0), (128, 127, 129, 65408), (65535,) * 4]
    raw = b"".join(struct.pack(">4H", *p) for row in grid for p in row)
    pixels = rgba_from_raw(reference, 131, 37, "rgba64be", raw)
    yield Vector("rgba16-rounding-and-saturation", sampled_png(grid, 6, 16, 1), pixels, 131, 37)


def bad_vectors():
    base = vectors()[6]
    records = list(chunks(base.data))
    header, end = records[0], records[-1]
    zipped = b"".join(body for name,body in records if name == b"IDAT")
    scan = zlib.decompress(zipped)
    idat = (b"IDAT", zipped)
    error = {}

    def wire(label, records):
        error[label] = assemble(records)

    def stream(label, encoded):
        wire(label, [header, (b"IDAT",encoded), end])

    error["empty-input"] = b""
    error["trailing-after-iend"] = base.data + b"trailing"
    error["two-complete-images"] = base.data + base.data
    wire("data-after-zlib-before-final-idat",
         [header,(b"IDAT",zipped+b"extra"),(b"IDAT",b"not in final chunk"),end])
    error["signature"] = b"Not PNG!" + base.data[8:]
    error["truncated-signature"] = SIGNATURE[:-1]
    error["truncated-header"] = base.data[:25]
    error["truncated-idat-payload"] = base.data[:48]
    error["truncated-iend-crc"] = base.data[:-1]
    for label, at in (("crc-ihdr",32), ("crc-idat",len(base.data)-13), ("crc-iend",len(base.data)-1)):
        data = bytearray(base.data); data[at] ^= 1; error[label] = bytes(data)
    metadata = assemble([header, (b"tEXt",b"Comment\0note"), idat, end])
    data = bytearray(metadata); data[33+12+len(b"Comment\0note")-1] ^= 1
    error["crc-ancillary"] = bytes(data)
    wire("idat-before-ihdr", [idat,header,end])
    wire("second-ihdr", [header,header,idat,end])
    wire("idat-missing", [header,end])
    wire("iend-missing", [header,idat])
    wire("iend-data", [header,idat,(b"IEND",b"\x00")])
    wire("idat-interrupted", [header,(b"IDAT",zipped[:3]),(b"viVe",b""),(b"IDAT",zipped[3:]),end])
    wire("unknown-critical", [header,(b"VIVE",b""),idat,end])
    wire("nonalphabetic-type", [header,(b"vi1e",b""),idat,end])
    for name, entry in (("trns-duplicate", (b"tRNS",bytes(6))), ("plte-duplicate",(b"PLTE",bytes(3)))):
        wire(name, [header,entry,entry,idat,end])
    for name, entry in (("trns-late", (b"tRNS",bytes(6))), ("plte-late",(b"PLTE",bytes(3)))):
        wire(name, [header,idat,entry,end])
    wire("trns-short", [header,(b"tRNS",bytes(5)),idat,end])
    wire("plte-unaligned", [header,(b"PLTE",bytes(4)),idat,end])
    wire("plte-after-trns", [header,(b"tRNS",bytes(6)),(b"PLTE",bytes(3)),idat,end])
    rgba = list(chunks(png(3,2,6,8,0,0)[0]))
    wire("trns-on-alpha", [rgba[0], (b"tRNS",bytes(6)), *rgba[1:]])
    gray = list(chunks(png(3, 2, 0, 8, 1, 0)[0]))
    ga = list(chunks(png(3, 2, 4, 8, 1, 0)[0]))
    wire("plte-on-gray", [gray[0], (b"PLTE", bytes(3)), *gray[1:]])
    wire("plte-on-gray-alpha", [ga[0], (b"PLTE", bytes(3)), *ga[1:]])
    wire("trns-on-gray-alpha", [ga[0], (b"tRNS", bytes(2)), *ga[1:]])
    wire("trns-gray-short", [gray[0], (b"tRNS", bytes(1)), *gray[1:]])
    for label, dims in (("zero-width", (0,3)), ("zero-height",(3,0)), ("image-limit",(8193,8193)),
                        ("top-bit-width",(0x80000000,1))):
        wire(label, [(b"IHDR",struct.pack(">IIBBBBB",*dims,8,2,0,0,0)),idat,end])
    for label,field,byte in (("compression-method",10,1),("filter-method",11,1),("interlace-method",12,2)):
        body = bytearray(header[1]);body[field] = byte
        wire(label, [(b"IHDR",bytes(body)),idat,end])
    error["chunk-length-high-bit"] = base.data[:33] + struct.pack(">I",0x80000000) + b"IDAT" + base.data[41:]
    for name, bad in (("zlib-empty", b""), ("zlib-truncated", zipped[:-1]),
                      ("zlib-checksum", zipped[:-1]+bytes([zipped[-1]^1])),
                      ("short-inflated", zlib.compress(scan[:-1])), ("long-inflated", zlib.compress(scan+b"\x00")),
                      ("filter-first", zlib.compress(b"\x05"+scan[1:]))):
        stream(name,bad)
    bad = bytearray(scan)
    bad[-(base.width*3+1)] = 5
    stream("filter-last",zlib.compress(bad))
    dictionary = zlib.compressobj(zdict=b"PNG compression cannot use a preset dictionary")
    stream("preset-dictionary",dictionary.compress(scan)+dictionary.flush())
    stream("excess-deflate-output",zlib.compress(scan + bytes(65536)))
    indexed = list(chunks(png(5, 3, 3, 2, 1, 4)[0]))
    ihdr, plte, *idats = indexed
    wire("indexed-missing-plte", [ihdr, *idats])
    wire("indexed-plte-exceeds-depth", [ihdr, (b"PLTE", bytes(15)), *idats])
    wire("indexed-plte-empty", [ihdr, (b"PLTE", b""), *idats])
    wire("indexed-trns-before-plte", [ihdr, (b"tRNS", b"x"), plte, *idats])
    wire("indexed-trns-exceeds-plte", [ihdr, plte, (b"tRNS", bytes(5)), *idats])
    wire("indexed-trns-duplicate", [ihdr, plte, (b"tRNS", b""), (b"tRNS", b""), *idats])
    for color, depth in ((0, 3), (1, 8), (2, 4), (3, 16), (4, 2), (5, 8), (6, 4), (6, 32)):
        wire(f"invalid-color{color}-depth{depth}",
             [(b"IHDR", struct.pack(">IIBBBBB", 5, 3, depth, color, 0, 0, 0)), plte, *idats])
    for color, depth in ((0, 1), (3, 4), (4, 16), (6, 16)):
        data = png(17, 11, color, depth, 1, 4)[0]
        rec = list(chunks(data))
        prefix = [r for r in rec if r[0] not in (b"IDAT", b"IEND")]
        raw = zlib.decompress(b"".join(body for typ, body in rec if typ == b"IDAT"))
        wire(f"short-adam7-color{color}-depth{depth}",
             [*prefix, (b"IDAT", zlib.compress(raw[:-1])), (b"IEND", b"")])
    unsupported = {}
    unsupported["animated-rgba"] = apng(17,9,offset=True,interlace=True)[0]
    return error, unsupported


def output_args(exe, stock, source, destination, explicit=True):
    args = [str(exe)]
    if stock:
        args += ["-nostdin","-v","error","-xerror","-filter_threads","1","-threads","1"]
        source = "pipe:0" if source == "-" else source
        destination = "pipe:1" if destination == "-" else destination
    args += ["-y","-f","image2pipe"]
    if explicit:
        args += ["-c:v","png"]
    args += ["-i",str(source)]
    if stock:
        args += ["-threads","1"]
    return args + ["-pix_fmt","rgba","-f","rawvideo",str(destination)]


def decode(exe, stock, data):
    return subprocess.run(output_args(exe,stock,"-","-"),input=data,capture_output=True)


def expected_output(exe, stock, vector):
    run = decode(exe,stock,vector.data)
    assert run.returncode == 0 and run.stdout == vector.ffmpeg_pixels, (vector.name,run.returncode,len(run.stdout),run.stderr)


def sanitized_cli(tmp, native, cc):
    wrapper = tmp/"checked-cc"
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"]
    wrapper.write_text("#!/bin/sh\nexec " + shlex.join([cc,*flags]) + ' "$@"\n')
    wrapper.chmod(0o755)
    out = tmp/"cli"
    subprocess.run([sys.executable,HERE/"build.py","--native-c",native,"--cc",wrapper,"--out",out],
                   check=True,stdout=subprocess.DEVNULL)
    return out/"vive-ffmpeg"


def native_driver(tmp, native, cc, sanitized):
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"] if sanitized else []
    flags += ["-std=c11", "-O2", "-I", str(ROOT/"core/runtime")]
    exports = []
    for op in ("header","plan","collect","render"):
        name = "png_file_" + op
        exported = tmp/(name+".c")
        with exported.open("wb") as out:
            subprocess.run([native,"export",HERE/"png_file.vive",name,"vive_"+name],stdout=out,check=True)
        exports.append(exported)
    # Interpose only the adapter's own workspace allocations. zlib uses its real allocator.
    audit = tmp/"png_allocations.h"
    audit.write_text("#include <stdlib.h>\nvoid *png_test_malloc(size_t);\nvoid png_test_free(void *);\n"
                     "#define VV_MALLOC png_test_malloc\n#define VV_FREE png_test_free\n")
    adapter = tmp/"png_file.o"
    subprocess.run([cc,*flags,"-include",audit,"-c",HERE/"png_file.c","-o",adapter],check=True)
    driver = tmp/"png-file-driver"
    subprocess.run([cc,*flags,*exports,adapter,HERE/"png_file_driver.c","-lz","-o",driver],check=True)
    return driver


def direct(driver, tmp, name, data, width=0, height=0, pixels=b"", ffmpeg=False):
    path = tmp/(name+".png")
    path.write_bytes(data)
    r = subprocess.run([driver, path, str(width), str(height), *(["ffmpeg"] if ffmpeg else [])], capture_output=True)
    assert r.returncode == 0 and r.stdout == pixels, (name,r.returncode,len(r.stdout),r.stderr.decode(errors="replace"))
    status = dict(item.split("=") for item in r.stderr.decode().strip().split())
    return {"header":bool(int(status["header"])),"workspace_allocations":int(status["allocations"])}


def transaction(cli, tmp, x):
    inp, out = tmp/"source.png", tmp/"image.rgba"
    inp.write_bytes(x.data)
    named = subprocess.run(output_args(cli,False,inp,out,explicit=False),capture_output=True)
    assert named.returncode == 0 and not named.stdout and out.read_bytes() == x.ffmpeg_pixels, x.name
    pipe = subprocess.run(output_args(cli,False,"-",out,explicit=False),input=x.data,capture_output=True)
    assert pipe.returncode == 0 and not pipe.stdout and out.read_bytes() == x.ffmpeg_pixels, x.name


def reject_cli(cli, tmp, name, data):
    def ordinary_failure(r):
        assert r.returncode == 1 and not r.stdout and b"invalid or unsupported image" in r.stderr, (name,r.stderr)
        assert b"Sanitizer" not in r.stderr and b"runtime error:" not in r.stderr, (name,r.stderr)
    ordinary_failure(decode(cli,False,data))
    # The same malformed file must never publish or truncate a named output.
    source, absent, existing = tmp/"bad.png", tmp/"unpublished.rgba", tmp/"existing.rgba"
    source.write_bytes(data)
    existing.write_bytes(b"keep the old pixels")
    for dest in (existing,absent):
        ordinary_failure(subprocess.run(output_args(cli,False,source,dest),capture_output=True))
    assert existing.read_bytes() == b"keep the old pixels" and not absent.exists(), name


def official_files(stock, source_root, suite):
    if suite:
        collection = suite/"png1" if (suite/"png1").is_dir() else suite
        for name in ("lena-int_rgb24.png","lena-rgb24.png","lena-rgba.png",
                     "55c99e750a5fd6_50314226.png","lena-gray8.png","lena-gray16.png",
                     "lena-rgb48.png","lena-rgba64.png","lena-ya16.png","lena-ya8.png"):
            source = collection/name
            if source.is_file():
                yield "fate-suite/png1", source
    builds = source_root if source_root else stock.parent/"tests/data/images"
    for target in FATE:
        entries = sorted((builds/target).glob("*.png"))
        assert len(entries)==13, f"expected 13 outputs from fate-lavf-{target} in {builds}; run stock FATE with KEEP_FILES=1"
        for source in entries:
            yield "fate-lavf-"+target, source


def suite(args, tmp, driver):
    valid = [*vectors(), *sample_vectors(args.reference)]
    malformed, unsupported = bad_vectors()
    positive, errors, excluded, official = [], [], [], []
    for x in valid:
        expected_output(args.reference,True,x)
        entry = dict(name=x.name,width=x.width,height=x.height,input_bytes=len(x.data),
                     rgba_bytes=len(x.pixels),source="independent grid",
                     png_api_matches_stock=x.ffmpeg_pixels == x.pixels)
        if x.ffmpeg_pixels != x.pixels:
            entry["transparent_pixels"] = dict(png=x.pixels[3::4].count(0), ffmpeg=x.ffmpeg_pixels[3::4].count(0))
        if args.cli:
            expected_output(args.cli,False,x)
            transaction(args.cli,tmp,x)
            entry["ffmpeg_cli_matches_stock"] = True
        if args.registered:
            expected_output(args.registered, True, x)
            entry["registered_matches_stock"] = True
        if driver:
            entry.update(direct(driver,tmp,x.name,x.data,x.width,x.height,x.pixels))
            entry["ffmpeg_api"] = direct(driver, tmp, x.name, x.data, x.width, x.height, x.ffmpeg_pixels, ffmpeg=True)
        positive.append(entry)
    for group,dest in ((malformed,errors),(unsupported,excluded)):
        for name,data in group.items():
            stock = decode(args.reference,True,data)
            if group is unsupported:
                assert stock.returncode == 0 and stock.stdout, (name,stock.stderr)
            entry = dict(name=name,stock_exit=stock.returncode,stock_rgba_bytes=len(stock.stdout))
            if name == "animated-rgba":
                path = tmp/"two-frames.apng"
                path.write_bytes(data)
                _, expected_animation, _ = apng(17,9,offset=True,interlace=True)
                animation = reference_image(args.reference,path,"rgba",animation=True)
                assert animation.returncode == 0 and animation.stdout == expected_animation
                entry["stock_apng_frames"] = len(animation.stdout) // (17 * 9 * 4)
            if args.cli:
                reject_cli(args.cli,tmp,name,data)
            if driver:
                entry.update(direct(driver,tmp,name,data))
            dest.append(entry)
    for group,source in official_files(args.reference,args.fate_images,args.samples):
        data = source.read_bytes()
        w,h,depth,color,_,_,adam = struct.unpack_from(">IIBBBBB",data,16)
        stock = decode(args.reference,True,data)
        assert stock.returncode == 0 and len(stock.stdout) == w*h*4, (source,stock.stderr,len(stock.stdout))
        supported = depth in DEPTHS.get(color, ())
        entry = dict(collection=group,file=source.name,width=w,height=h,depth=depth,color=color,adam7=bool(adam),
                     supported=supported,stock_rgba_bytes=len(stock.stdout))
        if supported:
            x = Vector(source.stem,data,stock.stdout,w,h)
            if args.cli:
                expected_output(args.cli,False,x)
            if args.registered:
                expected_output(args.registered, True, x)
                entry["registered_matches_stock"] = True
            if driver:
                entry.update(direct(driver,tmp,source.stem,data,w,h,stock.stdout))
                entry["ffmpeg_api"] = direct(driver, tmp, source.stem, data, w, h, stock.stdout, ffmpeg=True)
        else:
            if args.cli:
                reject_cli(args.cli,tmp,source.stem,data)
            if driver:
                entry.update(direct(driver,tmp,source.stem,data))
        official.append(entry)
    return dict(independent_pixels=positive, malformed=[r for r in errors if r["name"] not in PROFILE_REFUSALS],
                file_profile_refusals=[r for r in errors if r["name"] in PROFILE_REFUSALS],
                unsupported_profiles=excluded, fate_images=official)


def timing(args, tmp):
    sources = []
    for w,h,color,adam in ((31,17,2,0),(641,359,6,1),(1024,768,6,0)):
        data, _, expected, _ = png(w,h,color,8,adam,2,seed=53)
        if color == 2:
            expected = b"".join(expected[j:j+3]+b"\xff" for j in range(0,len(expected),3))
        x = Vector(f"{w}x{h}-color{color}-adam{adam}",data,expected,w,h)
        sources.append(x)
    directory = args.fate_images if args.fate_images else args.reference.parent/"tests/data/images"
    data = (directory/"png/01.png").read_bytes()
    w,h = struct.unpack_from(">II",data,16)
    stock = decode(args.reference,True,data)
    assert stock.returncode == 0 and len(stock.stdout) == w*h*4
    sources.insert(1,Vector("fate-lavf-png-01",data,stock.stdout,w,h))
    programs = {"stock":args.reference,"standalone":args.cli}
    for x in sources:
        (tmp/(x.name+".png")).write_bytes(x.data)
        for name,exe in programs.items():
            expected_output(exe,name=="stock",x)
    rng = random.Random(20261026)
    rows = []
    def run(name, x):
        args_ = output_args(programs[name],name=="stock",tmp/(x.name+".png"),"-")
        start = time.perf_counter_ns()
        r = subprocess.run(args_,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
        elapsed = time.perf_counter_ns() - start
        assert r.returncode == 0, (x.name,name,r.stderr)
        return elapsed
    for x in sources:
        for name in programs:
            run(name,x)
    started = datetime.now(timezone.utc).isoformat()
    for pair in range(args.pairs):
        order = list(sources)
        rng.shuffle(order)
        for x in order:
            modes = list(programs)
            rng.shuffle(modes)
            rows.append(dict(pair=pair,case=x.name,order=modes,nanoseconds={m:run(m,x) for m in modes}))
    finished = datetime.now(timezone.utc).isoformat()
    groups = []
    for x in sources:
        obs = [r["nanoseconds"] for r in rows if r["case"] == x.name]
        ratios = [o["standalone"]/o["stock"] for o in obs]
        q1,_,q3 = statistics.quantiles(ratios,method="inclusive")
        groups.append(dict(case=x.name,width=x.width,height=x.height,bytes_in=len(x.data),bytes_out=len(x.pixels),
                           median_ms={m:statistics.median(o[m] for o in obs)/1e6 for m in programs},
                           standalone_stock_median=statistics.median(ratios),q25=q1,q75=q3))
    return dict(unit="monotonic wall ns, new process/file to stdout, stdout redirected to /dev/null",
                warmup="one complete CLI per mode and input, page cache warmed",seed=20261026,
                pairs=args.pairs,stock_threads=1,start_utc=started,end_utc=finished,cases=groups,observations=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli",type=Path,help="built standalone vive-ffmpeg; omit to check only the fixture oracles")
    parser.add_argument("--reference",type=Path,default=REFERENCE)
    parser.add_argument("--registered", type=Path, help="also compare FFmpeg built with the checked PNG scanline registration")
    parser.add_argument("--native-c",type=Path,default=ROOT/"core/.lake/build/bin/nativeC")
    parser.add_argument("--cc",default=os.environ.get("CC","cc"))
    parser.add_argument("--fate-images",type=Path,help="stock tests/data/images directory with retained FATE files")
    parser.add_argument("--samples",type=Path,help="optional official FATE sample root containing png1/")
    parser.add_argument("--direct",action="store_true",help="exercise canonical native exports with allocation refusal")
    parser.add_argument("--sanitize",action="store_true",help="instrument the direct checked exports and adapter")
    parser.add_argument("--sanitize-cli",action="store_true",help="also build and run the whole standalone CLI under ASan and UBSan")
    parser.add_argument("--report",type=Path)
    parser.add_argument("--timing",type=Path,help="run the end-to-end timing matrix only, writing this JSON")
    parser.add_argument("--pairs",type=int,default=12)
    args=parser.parse_args()
    args.reference=args.reference.resolve()
    if args.cli:
        args.cli=args.cli.resolve()
    if args.registered:
        args.registered = args.registered.resolve()
        config = subprocess.check_output([args.registered, "-version"], text=True)
        assert f"ffmpeg version {RELEASE} " in config and "--enable-libvive-png" in config
    if args.sanitize_cli and (args.cli or args.timing):
        parser.error("--sanitize-cli builds its own CLI and is separate from timing")
    if args.timing and (not args.cli or args.pairs<2):
        parser.error("--timing requires --cli and at least two pairs")
    banner=verify_reference(args.reference)
    with tempfile.TemporaryDirectory(prefix="vive-png-file-") as directory:
        tmp=Path(directory)
        if args.timing:
            data = timing(args,tmp)
            args.timing.parent.mkdir(parents=True,exist_ok=True)
            data.update(ffmpeg=RELEASE,ffmpeg_revision=REVISION,arch=platform.machine(),
                        cpu=(subprocess.check_output(["sysctl","-n","machdep.cpu.brand_string"],text=True).strip()
                             if sys.platform == "darwin" else platform.processor()),
                        os=platform.platform(),source="png_file.vive and png_file.c in this revision")
            args.timing.write_text(json.dumps(data,indent=2)+"\n")
            print([(x["case"],round(x["standalone_stock_median"],3)) for x in data["cases"]])
            return
        if args.sanitize_cli:
            args.sanitize = True
            args.cli = sanitized_cli(tmp,args.native_c.resolve(),args.cc)
        driver=native_driver(tmp,args.native_c.resolve(),args.cc,args.sanitize) if args.direct or args.sanitize else None
        data=suite(args,tmp,driver)
        data.update(ffmpeg=RELEASE,ffmpeg_revision=REVISION,stock_banner=banner[0],
                    standalone_cli=bool(args.cli),registered_scanlines=bool(args.registered),guarded_native=bool(driver),
                    sanitizers=["address","undefined"] if args.sanitize else [],
                    tested_exports=["vive_png_file_header","vive_png_file_decode","vive_png_file_decode_ffmpeg"] if driver else [],
                    allocation_scope="all adapter scratch allocations denied separately; zlib uses its own allocator" if driver else None,
                    format_scope="all 15 static PNG color type/depth combinations; ordinary or Adam7, RGBA8 output",
                    source_files=["ports/ffmpeg/png_file.vive","ports/ffmpeg/png_file_raster.vive",
                                  "ports/ffmpeg/png_file_samples.vive","core/std/crc32_step.vive",
                                  "ports/ffmpeg/png.vive","ports/ffmpeg/png_file.c","ports/ffmpeg/image.c"],
                    os=platform.platform(),compiler=subprocess.check_output([args.cc,"--version"],text=True).splitlines()[0])
        if args.cli:
            imports = subprocess.check_output(["nm","-u",args.cli],text=True)
            data["standalone_sanitizer_imports"] = [name for name,symbol in
                    (("address","__asan_init"),("undefined","__ubsan_handle")) if symbol in imports]
            if args.sanitize_cli:
                assert data["standalone_sanitizer_imports"] == ["address","undefined"]
        images = args.fate_images or args.reference.parent/"tests/data/images"
        receipts = {}
        for target in FATE:
            name = "lavf-" + target
            path = images.parent/"fate"/(name+".rep")
            if path.is_file():
                receipt = path.read_text().strip().split(":",2)[:2]
                assert receipt == [name,"0"]
                receipts["fate-"+name] = "passed"
        data["stock_fate_receipts"] = receipts
        if args.report:
            args.report.parent.mkdir(parents=True,exist_ok=True)
            args.report.write_text(json.dumps(data,indent=2)+"\n")
        print(f"{len(data['independent_pixels'])} independent pixel grids, {len(data['malformed'])} malformed, "
              f"{len(data['file_profile_refusals'])} file-policy refusals, {len(data['unsupported_profiles'])} unsupported formats, "
              f"{sum(v['supported'] for v in data['fate_images'])}/{len(data['fate_images'])} supported FATE images")


if __name__ == "__main__":
    main()
