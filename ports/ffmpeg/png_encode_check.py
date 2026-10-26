"""Compare streaming Vive PNG encoding with independent scanlines and FFmpeg 8.1.1."""
import argparse
import json
import os
from pathlib import Path
import platform
import random
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import verify_reference
from png_check import ADAM7, CHANNELS, SIGNATURE, decode as decode_file, packed, planes, residual
from png_file_check import REFERENCE, decode, rgba_from_raw
from reference import RELEASE, REVISION, ROOT

FORMATS = {
    "monob": (0, 1), "gray": (0, 8), "ya8": (4, 8), "rgb24": (2, 8), "rgba": (6, 8),
    "pal8": (3, 8), "gray16be": (0, 16), "ya16be": (4, 16), "rgb48be": (2, 16),
    "rgba64be": (6, 16),
}
PRED = ("none", "sub", "up", "avg", "paeth", "mixed")


def build_driver(path, native, cc, sanitize):
    flags = ["-std=c11", "-O2", "-I", str(ROOT / "core/runtime"), "-I", str(HERE)]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    units = []
    for op in ("plan", "prefix", "pass", "row", "chunk"):
        name = "png_encode_" + op
        unit = path / (name + ".c")
        with unit.open("wb") as out:
            subprocess.run([native, "export", HERE / "png_encode.vive", name, "vive_" + name],
                           stdout=out, check=True)
        units.append(unit)
    header = path / "alloc.h"
    header.write_text("#include <stdlib.h>\nvoid *png_test_alloc(size_t);\nvoid png_test_free(void *);\n"
                      "#define VV_MALLOC png_test_alloc\n#define VV_FREE png_test_free\n")
    adapter = path / "png_output.o"
    subprocess.run([cc, *flags, "-include", header, "-c", HERE / "png_output.c", "-o", adapter], check=True)
    program = path / "png-encode"
    subprocess.run([cc, *flags, *units, adapter, HERE / "png_encode_driver.c",
                    "-lz", "-o", program], check=True)
    return program


def stock_encode(reference, raw, fmt, w, h, adam, mode):
    cmd = [reference, "-nostdin", "-v", "error", "-filter_threads", "1", "-f", "rawvideo",
           "-pixel_format", fmt, "-video_size", f"{w}x{h}", "-i", "pipe:0", "-frames:v", "1",
           "-threads", "1", "-c:v", "png", "-pix_fmt", fmt, "-pred", PRED[mode]]
    if adam:
        cmd.extend(("-flags", "+ildct"))
    return subprocess.run([*cmd, "-f", "image2pipe", "pipe:1"], input=raw, capture_output=True, check=True).stdout


def cli_encode(cli, raw, fmt, w, h, adam, mode):
    cmd = [cli, "-v", "error", "-f", "rawvideo", "-pixel_format", fmt, "-video_size", f"{w}x{h}",
           "-i", "pipe:0", "-c:v", "png", "-pred", PRED[mode]]
    if adam:
        cmd.extend(("-flags", "+ildct"))
    return subprocess.run([*cmd, "-f", "image2pipe", "pipe:1"], input=raw, capture_output=True, check=True).stdout


def cli_edges(cli, tmp):
    frame = raw_frame(planes(3, 2, 6, 8, 7), "rgba")
    command = [cli, "-y", "-f", "rawvideo", "-video_size", "3x2", "-i", "pipe:0", "-c:v", "png"]
    def invoke(pred, dest, data):
        options = ["-pred", pred] if pred is not None else []
        return subprocess.run([*command, *options, "-f", "image2pipe", dest], input=data, capture_output=True)

    for mode in range(6):
        numeric = invoke(str(mode), "pipe:1", frame)
        assert numeric.returncode == 0 and numeric.stdout == cli_encode(cli, frame, "rgba", 3, 2, 0, mode)
    named = tmp / "encoded.png"
    default = invoke(None, named, frame)
    assert default.returncode == 0 and not default.stdout
    expected = cli_encode(cli, frame, "rgba", 3, 2, 0, 4)
    assert named.read_bytes() == expected
    for bad in (frame[:-1], frame + b"x"):
        failure = invoke(None, named, bad)
        assert failure.returncode == 1 and not failure.stdout and named.read_bytes() == expected
        failure = invoke(None, "pipe:1", bad)
        assert failure.returncode == 1 and not failure.stdout
    return ["numeric and named predictors", "default RGBA and Paeth", "named output", "short/excess input preserves output"]


def read_png(blob):
    assert blob.startswith(SIGNATURE)
    pos = len(SIGNATURE)
    chunks = []
    while pos < len(blob):
        n = int.from_bytes(blob[pos:pos+4], "big")
        end = pos + 12 + n
        assert end <= len(blob)
        kind, payload = blob[pos+4:pos+8], blob[pos+8:end-4]
        assert zlib.crc32(kind + payload) == int.from_bytes(blob[end-4:end], "big")
        chunks.append((kind, payload))
        pos = end
    assert chunks[0][0] == b"IHDR" and chunks[-1] == (b"IEND", b"")
    ids = [i for i, (kind, _) in enumerate(chunks) if kind == b"IDAT"]
    assert ids and ids == list(range(ids[0], ids[-1] + 1))
    z = zlib.decompressobj()
    scanlines = z.decompress(b"".join(chunks[i][1] for i in ids)) + z.flush()
    assert z.eof and not z.unused_data and not z.unconsumed_tail
    return chunks, scanlines


def raw_frame(grid, fmt):
    _, depth = FORMATS[fmt]
    raw = b"".join(packed([s for p in row for s in p], depth) for row in grid)
    if fmt == "pal8":
        # AARRGGBB in the rawvideo host's native word byte order.
        pal = [(i * 7 & 255, i * 57 & 255, i * 91 & 255, i if i < 229 else 255) for i in range(256)]
        raw += b"".join(((a << 24) | (r << 16) | (g << 8) | b).to_bytes(4, sys.byteorder)
                        for r, g, b, a in pal)
    return raw


def expected_scanlines(grid, color, depth, adam, mode):
    w, h = len(grid[0]), len(grid)
    bpp = (CHANNELS[color] * depth + 7) // 8
    out = bytearray()
    for x0, y0, dx, dy in ADAM7 if adam else ((0, 0, 1, 1),):
        if x0 >= w:
            continue
        prior = None
        for y in range(y0, h, dy):
            row = packed([s for x in range(x0, w, dx) for s in grid[y][x]], depth)
            choice = 0 if depth == 1 else (1 if prior is None and mode else mode)
            top = prior if prior is not None else bytes(len(row))
            if choice < 5:
                filtered = bytes([choice]) + residual(row, top, choice, bpp)
            else:
                candidates = [bytes([f]) + residual(row, top, f, bpp) for f in range(5)]
                filtered = min(candidates, key=lambda buf: sum(min(v, 256 - v) for v in buf))
            out += filtered
            prior = row
    return bytes(out)


def check_image(tmp, driver, args, name, fmt, grid, adam, mode, raw=None):
    w, h = len(grid[0]), len(grid)
    color, depth = FORMATS[fmt]
    raw = raw if raw is not None else raw_frame(grid, fmt)
    src = tmp / "source.raw"
    src.write_bytes(raw)
    run = subprocess.run([driver, src, fmt, str(w), str(h), str(mode), str(adam)], capture_output=True, check=True)
    made = run.stdout
    workspace = int(run.stderr.decode().strip().removeprefix("workspace="))
    stock = stock_encode(args.reference, raw, fmt, w, h, adam, mode)
    chunks, scan = read_png(made)
    stock_chunks, stock_scan = read_png(stock)
    assert scan == stock_scan == expected_scanlines(grid, color, depth, adam, mode), (name, "filtered rows")
    assert [(t, b) for t, b in chunks if t != b"IDAT"] == [(t, b) for t, b in stock_chunks if t != b"IDAT"], name
    sizes = [len(b) for t, b in chunks if t == b"IDAT"]
    assert all(n == 4096 for n in sizes[:-1]) and 0 < sizes[-1] <= 4096
    assert struct.unpack(">IIBBBBB", chunks[0][1]) == (w, h, depth, color, 0, 0, adam)
    decoded = decode(args.reference, True, made)
    assert decoded.returncode == 0 and decoded.stdout == rgba_from_raw(args.reference, w, h, fmt, raw), (name, decoded.stderr)
    if args.cli:
        actual = cli_encode(args.cli, raw, fmt, w, h, adam, mode)
        assert actual == made, (name, "CLI output")
    return dict(name=name, fmt=fmt, width=w, height=h, adam7=bool(adam), pred=PRED[mode],
                idats=len(sizes), compressed_bytes=sum(sizes), filtered_bytes=len(scan), rgba_bytes=len(decoded.stdout),
                adapter_workspace_bytes=workspace, byte_equal_to_stock_png=made == stock)


def fate_encodes(tmp, driver, args):
    if not args.fate_images:
        return []
    cases = []
    groups = (("png", "rgb24"), ("gray16be.png", "gray16be"), ("rgb48be.png", "rgb48be"))
    for group, fmt in groups:
        sources = sorted((args.fate_images / group).glob("*.png"))
        assert len(sources) == 13, f"expected 13 upstream-generated FATE PNGs in {group}"
        for source in sources:
            original = source.read_bytes()
            w, h = struct.unpack_from(">II", original, 16)
            raw = decode_file(args.reference, source, fmt)
            original_pixels = decode(args.reference, True, original)
            assert raw.returncode == original_pixels.returncode == 0
            path = tmp / "fate.raw"
            path.write_bytes(raw.stdout)
            for adam in (0, 1):
                run = subprocess.run([driver, path, fmt, str(w), str(h), "4", str(adam)],
                                     capture_output=True, check=True)
                stock = stock_encode(args.reference, raw.stdout, fmt, w, h, adam, 4)
                _, scan = read_png(run.stdout)
                _, stock_scan = read_png(stock)
                assert scan == stock_scan, (source, adam)
                decoded = decode(args.reference, True, run.stdout)
                assert decoded.returncode == 0 and decoded.stdout == original_pixels.stdout, (source, adam)
                if args.cli:
                    assert cli_encode(args.cli, raw.stdout, fmt, w, h, adam, 4) == run.stdout
                cases.append(dict(group=group, file=source.name, adam7=bool(adam),
                                  byte_equal_to_stock_png=run.stdout == stock,
                                  byte_equal_to_original_file=run.stdout == original))
    return cases


def suite(args, tmp, driver):
    images = []
    for fmt, (color, depth) in FORMATS.items():
        grid = planes(17, 11, color, depth, 73)
        for adam in (0, 1):
            for mode in range(6):
                name = f"{fmt}-adam{adam}-{PRED[mode]}"
                images.append(check_image(tmp, driver, args, name, fmt, grid, adam, mode))
    for w, h in ((1, 1), (1, 9), (9, 1), (2, 3)):
        for fmt in ("monob", "rgba64be"):
            color, depth = FORMATS[fmt]
            images.append(check_image(tmp, driver, args, f"narrow-{fmt}-{w}x{h}", fmt, planes(w, h, color, depth, 1), 1, 5))
    rng = random.Random(20261026)
    grid = [[tuple(rng.randbytes(4)) for _ in range(257)] for _ in range(91)]
    for adam in (0, 1):
        x = check_image(tmp, driver, args, f"multi-IDAT-adam{adam}", "rgba", grid, adam, 4)
        assert x["idats"] > 2
        images.append(x)
    raw = tmp / "refused.raw"
    malformed = [("zero-width", 0, 1, "rgba", 4, b""), ("unknown-format", 1, 1, "grayf32", 0, bytes(4)),
                 ("short-frame", 17, 11, "rgba", 5, bytes(17*11*4-1)),
                 ("extra-frame", 17, 11, "rgba", 2, bytes(17*11*4+1)),
                 ("short-palette", 1, 1, "pal8", 0, bytes(1024)),
                 ("oversize", 8193, 8193, "monob", 0, b""), ("bad-filter", 1, 1, "gray", 6, b"x")]
    for name, w, h, fmt, mode, payload in malformed:
        raw.write_bytes(payload)
        r = subprocess.run([driver, raw, fmt, str(w), str(h), str(mode), "0"], capture_output=True)
        assert r.returncode == 1 and not r.stdout and not r.stderr, (name, r.returncode, r.stderr)
    raw.write_bytes(bytes(4))
    for fault in ("readonly-sink", "deny-workspace"):
        fail = subprocess.run([driver, raw, "rgba", "1", "1", "4", "1", fault], capture_output=True)
        assert fail.returncode == 1 and not fail.stdout and not fail.stderr
    return images, [case[0] for case in malformed] + ["write-error", "allocation-refusal"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, default=REFERENCE)
    parser.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--cli", type=Path, help="also exercise the standalone encoder through stdin and stdout")
    parser.add_argument("--fate-images", type=Path, help="stock tests/data/images containing the three FATE PNG targets")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    args.reference = args.reference.resolve()
    banner = verify_reference(args.reference)[0]
    with tempfile.TemporaryDirectory(prefix="vive-png-encode-") as directory:
        tmp = Path(directory)
        driver = build_driver(tmp, args.native_c.resolve(), args.cc, args.sanitize)
        images, refusals = suite(args, tmp, driver)
        fate = fate_encodes(tmp, driver, args)
        edges = cli_edges(args.cli, tmp) if args.cli else []
    result = dict(ffmpeg=RELEASE, ffmpeg_revision=REVISION, stock_banner=banner, platform=platform.platform(),
                  sanitize=args.sanitize, cli=bool(args.cli), images=images, refusals=refusals, fate=fate, cli_edges=edges)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(images)} images matched stock and independent scanlines, {len(fate)} FATE encodes, {len(refusals)} refusals")


if __name__ == "__main__":
    main()
