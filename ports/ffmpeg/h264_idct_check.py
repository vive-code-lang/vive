"""Check the two 8-bit H.264 inverses against pinned FFmpeg and real decoder calls."""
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

HERE = Path(__file__).resolve().parent
UP = HERE / "upstream"
sys.path.insert(0, str(UP))
from build import PIN, REPO
from h264_idct_build import BLOCK_NAMES, NAMES, OUT, library
from qoi_upstream_check import link_line


def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)


class Kernels:
    def __init__(self, tmp, stock, native, cc):
        archive = library(tmp / "link", native, cc)
        shared = tmp / "idct.so"
        # This is the C object used by the pinned, unmodified stock decoder.
        run(cc, "-shared", "-fPIC", stock / "libavcodec/h264idct.o",
            *[archive.parent / (name + ".o") for name in NAMES], "-o", shared)
        lib = ct.CDLL(str(shared))
        self.c, self.vive = [], []
        for name in NAMES:
            c = getattr(lib, "ff_" + name + "_8_c")
            c.argtypes, c.restype = [ct.c_void_p, ct.c_void_p, ct.c_int], None
            checked = getattr(lib, "vive_" + name)
            checked.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t,
                                ct.c_uint64, ct.POINTER(ct.c_uint64)]
            checked.restype = ct.c_bool
            self.c.append(c)
            self.vive.append(checked)


def guarded(data, left, right):
    return ct.create_string_buffer(b'\x9b' * left + data + b'\xd7' * right, left + len(data) + right)


def differential(k, dc, stride, pixels, coeffs, pp=3, cp=2):
    # C needs aligned int16_t storage; checked bytes may start at an odd offset.
    old, new = [guarded(pixels, pp, 3) for _ in range(2)]
    b0, b1 = guarded(coeffs, 2, 4), guarded(coeffs, cp, 4)
    origin = max(0, -3 * stride)
    k.c[dc](ct.byref(old, pp + origin), ct.byref(b0, 2), stride)
    count = ct.c_uint64(0xdead)
    assert k.vive[dc](ct.byref(new, pp), len(pixels), ct.byref(b1, cp), 32, stride, ct.byref(count))
    assert count.value == 16
    assert new.raw == old.raw, (dc, stride, list(pixels), coeffs.hex())
    assert b0.raw[:2] == b'\x9b' * 2 and b1.raw[:cp] == b'\x9b' * cp
    assert b0.raw[34:] == b1.raw[cp + 32:] == b'\xd7' * 4
    output = b1.raw[cp:cp + 32]
    assert output == b0.raw[2:34] == (bytes(2) + coeffs[2:] if dc else bytes(32))
    addressed = {origin + y * stride + x for x in range(4) for y in range(4)}
    assert all(new.raw[pp + i] == b for i, b in enumerate(pixels) if i not in addressed)
    return new.raw[pp:pp + len(pixels)], output


def buffer_cases(k):
    rng = random.Random(0x264)
    cases = 0
    for stride in (0, 1, -1, 3, -3, 4, -4, 9, -9, 64, -64):
        size = 3 * abs(stride) + 4
        for dc in (0, 1):
            for value in (-32768, -32767, -97, -96, -33, -32, -31, 0, 31, 32, 33, 95, 96, 32735, 32736, 32767):
                for idx in (0, 1, 6, 15):
                    block = [0] * 16
                    block[idx] = value
                    pixels = bytes(rng.choice((0, 1, 127, 254, 255)) for _ in range(size))
                    differential(k, dc, stride, pixels, struct.pack("<16h", *block), cp=1)
                    cases += 1
            for _ in range(150):
                block = [rng.randrange(-32768, 32768) for _ in range(16)]
                differential(k, dc, stride, rng.randbytes(size), struct.pack("<16h", *block))
                cases += 1
    return cases


def refusals(k):
    cases = 0
    for fn in k.vive:
        p, b = guarded(bytes(range(32)), 0, 0), guarded(bytes(range(32)), 0, 0)
        for n, m, s, overlap in ((3, 32, 0, False), (15, 32, -4, False), (15, 32, 4, False),
                                 (16, 31, 4, False), (32, 32, 1 << 63, False), (16, 32, 4, True)):
            count = ct.c_uint64(0xbeef)
            assert not fn(p, n, p if overlap else b, m, s, ct.byref(count))
            assert count.value == 0xbeef and p.raw == b.raw == bytes(range(32))
            cases += 1
    return cases


def sanitizer(tmp, stock, cc):
    exe = tmp / "guard"
    run(cc, "-std=c11", "-O1", "-g", "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all", "-I", REPO / "core/runtime", "-I", UP,
        UP / "h264_idct_guard.c", *[tmp / "link" / (name + ".c") for name in NAMES],
        stock / "libavcodec/h264idct.o", "-o", exe)
    run(exe)
    return 134


def dispatch_symbols(build):
    lines = subprocess.check_output(["nm", "-u", build / "libavcodec/h264dsp.o"], text=True)
    return sorted(symbol for line in lines.splitlines() if line.split()
                  and (symbol := line.split()[-1].lstrip("_")).startswith("vive_"))


def trace_binary(tmp, build, cc):
    # Interpose only on exported Vive functions in a private relink. FFmpeg's
    # H264DSP dispatch table and all other stock/architecture functions persist.
    link = tmp / "trace"
    link.mkdir()
    objects = []
    for name in NAMES:
        obj = link / (name + ".o")
        run(cc, "-O3", "-std=c11", "-fPIC", "-I", REPO / "core/runtime",
            "-Dvive_" + name + "=vive_traced_" + name,
            "-c", build.parent / "link" / (name + ".c"), "-o", obj)
        objects.append(obj)
    capture = link / "capture.o"
    run(cc, "-O3", "-std=c11", "-I", UP, "-c", UP / "h264_idct_capture.c", "-o", capture)
    # This capture format observes the original 8-bit 4x4 entries. The newer
    # reconstruction callbacks are still active and use their normal objects.
    objects.extend(obj for name in BLOCK_NAMES
                   if (obj := build.parent / "link" / (name + ".o")).is_file())
    run("ar", "rcs", link / "libvive_h264_idct.a", capture, *objects)
    cmd = link_line(build)
    pos = cmd.index("ffmpeg_g")
    cmd[pos] = str(link / "ffmpeg")
    cmd[cmd.index("-lvive_h264_idct")] = str(link / "libvive_h264_idct.a")
    run(*cmd, cwd=build)
    return link / "ffmpeg"


def fixture(encoder, tmp, label, profile, fmt, crf):
    # Directional ramps favor intra4x4 prediction; the XOR texture supplies
    # higher frequencies. Replaying the stream establishes which paths ran.
    raw = bytearray()
    for frame in range(12):
        for y in range(64):
            for x in range(64):
                if x < 32:
                    level = ((x * 7) ^ (y * 11) ^ frame)
                else:
                    level = ((x // 8) * 91 if (y // 8) % 2 else (y // 8) * 91 + (x % 8) * 30)
                    level += (y % 4) * 3 + frame
                raw.append(level & 255)
        raw.extend(bytes([64 + frame]) * 1024 + bytes([190 - frame]) * 1024)
    stream = tmp / (label + ".h264")
    run(encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "64x64", "-r", "12",
        "-i", "pipe:0", "-c:v", "libx264", "-profile:v", profile, "-pix_fmt", fmt, "-crf", str(crf),
        "-x264-params", "threads=1:scenecut=0:keyint=6", "-f", "h264", stream, input=raw)
    return stream


def replay(k, records):
    assert len(records) % 101 == 0
    calls, positive, negative, ac = [0, 0], 0, 0, 0
    strides = set()
    for start in range(0, len(records), 101):
        dc, stride, before, after = struct.unpack_from("<Bi48s48s", records, start)
        pix, coeff = before[:16], before[16:]
        calls[dc] += 1
        strides.add(stride)
        words = struct.unpack("<16h", coeff)
        positive += any(x > 0 for x in words)
        negative += any(x < 0 for x in words)
        ac += any(words[1:])
        # Replay the legal decoder input against unmodified C; use tightly
        # packed rows so the comparison does not copy upstream padding.
        p, b = differential(k, dc, 4, pix, coeff)
        assert p + b == after, (dc, stride, start)
    return dict(full=calls[0], dc=calls[1], blocks_with_positive=positive,
                blocks_with_negative=negative, blocks_with_ac=ac, strides=sorted(strides))


def decode(exe, stream, fmt, env=None):
    return run(exe, "-v", "error", "-xerror", "-threads", "1", "-i", stream,
               "-fps_mode", "passthrough", "-pix_fmt", fmt,
               "-f", "rawvideo", "pipe:1", capture_output=True, env=env).stdout


def frames(k, tmp, stock, vive, encoder, cc):
    traced = trace_binary(tmp, vive, cc)
    summaries = {}
    for label, profile, fmt, crf in (("baseline", "baseline", "yuv420p", 23),
                                     ("high", "high", "yuv420p", 31),
                                     ("high10", "high10", "yuv420p10le", 24)):
        stream = fixture(encoder, tmp, label, profile, fmt, crf)
        reference = decode(stock / "ffmpeg", stream, fmt)
        path = tmp / (label + ".trace")
        path.touch()
        captured = decode(traced, stream, fmt, {**os.environ, "VIVE_IDCT_CAPTURE_FILE": str(path)})
        assert captured == reference == decode(vive / "ffmpeg", stream, fmt)
        assert len(reference) == 12 * 64 * 64 * 3 // 2 * (2 if profile == "high10" else 1), (label, len(reference))
        summary = replay(k, path.read_bytes())
        if profile == "high10":
            assert summary["full"] == summary["dc"] == 0
        else:
            assert summary["full"] and summary["dc"] and summary["blocks_with_ac"], (label, summary)
            assert summary["blocks_with_positive"] and summary["blocks_with_negative"], (label, summary)
        summaries[label] = dict(frames=12, raw_bytes=len(reference), **summary)
    return summaries


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, default=OUT / "stock")
    parser.add_argument("--vive", type=Path, default=OUT / "vive")
    parser.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    parser.add_argument("--encoder", type=Path, help="ffmpeg with 8- and 10-bit libx264 for real decoder replay")
    parser.add_argument("--sanitize", action="store_true", help="instrument the checked C on exact allocations")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        k = Kernels(tmp, args.stock.resolve(), args.native_c.resolve(), args.cc)
        result = dict(ffmpeg_commit=PIN, synthetic_comparisons=buffer_cases(k), refusals=refusals(k))
        if args.sanitize:
            result["sanitized_cases"] = sanitizer(tmp, args.stock.resolve(), args.cc)
        if args.encoder:
            result["h264dsp_references"] = {m: dispatch_symbols(p.resolve()) for m, p in
                                            (("stock", args.stock), ("vive", args.vive))}
            assert result["h264dsp_references"] == {"stock": [], "vive": sorted("vive_" + n for n in (*NAMES, *BLOCK_NAMES))}
            result["streams"] = frames(k, tmp, args.stock.resolve(), args.vive.resolve(),
                                       args.encoder.resolve(), args.cc)
        output = json.dumps(result, indent=2) + "\n"
        if args.json:
            args.json.write_text(output)
        print(output, end="")
