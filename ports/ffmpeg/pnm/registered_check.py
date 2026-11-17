"""Compare Netpbm codecs and parser through FFmpeg's registered file and pipe APIs."""
import argparse
import json
import shlex
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import pictures, refusals

NATIVE = "le" if sys.byteorder == "little" else "be"
F32 = (0.0, -0.0, 1.0007, -.125, 4.25, 6.0e-8, 65504.0, float("inf"))


def floating(count, endian, width=4):
    code = ("<" if endian == "le" else ">") + ("f" if width == 4 else "e")
    return b"".join(struct.pack(code, F32[i % len(F32)]) for i in range(count))


def raw_cases():
    w, h = 6, 4
    packed = (("pbm", "monow", (w+7)//8*h), ("pgm", "gray", w*h),
              ("pgm", "gray16be", w*h*2), ("ppm", "rgb24", w*h*3), ("ppm", "rgb48be", w*h*6),
              ("pam", "monob", (w+7)//8*h), ("pam", "gray", w*h), ("pam", "gray16be", w*h*2),
              ("pam", "ya8", w*h*2), ("pam", "ya16be", w*h*4), ("pam", "rgb24", w*h*3),
              ("pam", "rgba", w*h*4), ("pam", "rgb48be", w*h*6), ("pam", "rgba64be", w*h*8),
              ("pgmyuv", "yuv420p", w*h*3//2), ("pgmyuv", "yuv420p16be", w*h*3))
    for codec, fmt, size in packed:
        yield codec, fmt, w, h, bytes((j*89+3) & 255 for j in range(size))
    # FFmpeg accepts an odd 16-bit YUV input and emits truncated chroma rows.
    yield "pgmyuv", "yuv420p16be", 5, 3, bytes(range((15 + 2*3*2)*2))
    for codec in ("pfm", "phm"):
        for order in (("le", "be") if codec == "pfm" else (NATIVE,)):
            for fmt, planes in (("grayf32", 1), ("gbrpf32", 3)):
                yield codec, fmt + order, w, h, floating(w*h*planes, order)


def extra_images():
    for d, fmt in ((1, "gray"), (2, "ya8"), (3, "rgb24"), (4, "rgba")):
        header = f"P7\nHEIGHT 2\nWIDTH 3\nWIDTH 4\nTUPLETYPE whatever\nMAXVAL 14\nDEPTH {d}\nENDHDR\n"
        yield f"pam-duplicate-{d}", "pam", fmt, header.encode() + bytes(range(8*d))
    for maximum, fmt in ((255, "yuv420p"), (260, "yuv420p9"+NATIVE),
                         (515, "yuv420p10"+NATIVE), (2900, "yuv420p16"+NATIVE)):
        unit = 1 if maximum <= 255 else 2
        samples = b"".join(((j*61) % maximum).to_bytes(unit, "big") for j in range(24))
        yield f"pgmyuv-{maximum}", "pgmyuv", fmt, f"P5\n4 6\n{maximum}\n".encode() + samples
    for code, codec, width in (("F", "pfm", 4), ("f", "pfm", 4), ("H", "phm", 2), ("h", "phm", 2)):
        channels = 3 if code.isupper() else 1
        for sign, order in (("", "be"), ("-", "le")):
            hdr = f"P{code}\n4 3\n{sign}2.375\n".encode()
            pixels = floating(4*3*channels, order, width)
            fmt = ("gbrpf32" if channels == 3 else "grayf32") + NATIVE
            yield f"scaled-{code}-{order}", codec, fmt, hdr + pixels
            yield f"short-{code}-{order}", codec, fmt, hdr + pixels[:-1]
    for scale in ("0", "nan", "inf", "invalid"):
        yield "scale-" + scale, "pfm", "grayf32" + NATIVE, f"Pf\n1 1\n{scale}\n".encode() + bytes(4)
    yield "atoi-vertical-tab", "pgm", "gray", b"P5\n\v+2 1\n255\nxy"
    yield "atoi-form-feed", "pgm", "gray", b"P5\n2 1\n\f255\nxy"
    yield "pam-unknown-field", "pam", "gray", b"P7\nWIDTH 1\nBAD 1\nENDHDR\n\x00"
    yield "pgmyuv-odd", "pgmyuv", "yuv420p", b"P5\n3 6\n255\n" + bytes(18)
    yield "concatenated-plain", "pgm", "gray", b"P2\n2 1\n10\n1 4\n#P in comment\nP2\n2 1\n10\n9 8\n"
    yield "concatenated-raw", "ppm", "rgb24", (b"P6\n2 1\n255\n" + bytes(range(6))) * 3


def api_probe(build, output, source_name):
    # Use the registered command's link flags on the host that built FFmpeg.
    plan = subprocess.check_output(["make", "-sn", "-W", "libavcodec/libavcodec.a",
                                    "V=1", "ffmpeg_g"], cwd=build, text=True)
    link, = [shlex.split(line) for line in plan.splitlines() if " -o ffmpeg_g " in line]
    source = Path(__file__).with_name(source_name).resolve()
    obj = output.with_suffix(".o")
    subprocess.run([link[0], "-I.", "-Isrc", "-c", source, "-o", obj], cwd=build, check=True)
    link = [arg for arg in link if not arg.endswith(".o")]
    link[link.index("-o")+1:link.index("-o")+2] = [str(output), str(obj)]
    subprocess.run(link, cwd=build, check=True)
    return output


def check_parser(stock, vive, scratch):
    tools = [api_probe(build, scratch / ("parse-" + build.name), "parser_probe.c") for build in (stock, vive)]
    cases = (("pgm", b"P2\n2 1\n9\n1 8# split P 2\nP2\n2 1\n9\n7 4"),
             ("ppm", b"P6\n2 1\n255\nP65432" * 3),
             ("pbm", b"garbageP4\n8 2\n#+P4\n8 2\n~A"),
             ("pgm", b"P5\n0 2\n255\nxyzP5\n2 1\n16\n\x00\x10"),
             ("pam", b"P7\nWIDTH 2\nHEIGHT 2\nDEPTH 1\nMAXVAL 1\nTUPLTYPE X\nENDHDR\n\0\1\1\0" * 2),
             ("pfm", b"Pf\n2 1\n-2.0\n" + floating(2, "le")))
    for codec, data in cases:
        path = scratch / (codec + ".stream")
        path.write_bytes(data)
        outputs = [subprocess.run([tool, codec, path], capture_output=True, check=True).stdout for tool in tools]
        if outputs[0] != outputs[1]:
            first = next((i for i, (a, b) in enumerate(zip(*outputs)) if a != b),
                         min(map(len, outputs)))
            raise AssertionError(f"{codec} parser trace differs at {first}, stock {len(outputs[0])} B, Vive {len(outputs[1])} B")
    return sum(len(data) for _, data in cases)


def check(stock, vive, scratch):
    same = {"decode": 0, "encode": 0, "probe": 0}
    rejected = 0

    def run(ff, args, data):
        result = subprocess.run([ff, "-v", "error", *args], input=data, capture_output=True)
        return result.returncode, result.stdout, result.stderr

    def compare(role, name, args, data, *, require_output=False):
        program = "ffprobe" if role == "probe" else "ffmpeg"
        a = run(stock / program, args, data)
        b = run(vive / program, args, data)
        if a[:2] != b[:2] or (require_output and (a[0] or not a[1])):
            detail = f"{role} {name} stock={a[0]}, {len(a[1])} B {a[2][-800:]!r}; vive={b[0]}, {len(b[1])} B {b[2][-800:]!r}"
            if a[1] != b[1]:
                mismatch = next((i for i,(x,y) in enumerate(zip(a[1], b[1])) if x != y), min(len(a[1]), len(b[1])))
                detail += f", first difference at {mismatch}: {a[1][mismatch:mismatch+12].hex()} / {b[1][mismatch:mismatch+12].hex()}"
            raise AssertionError(detail)
        same[role] += 1
        return a

    def decode(name, codec, fmt, image):
        nonlocal rejected
        path = scratch / ("image." + codec)
        path.write_bytes(image)
        for source in ("file", "pipe"):
            args = (["-f", "image2", "-pattern_type", "none"] if source == "file" else ["-f", "image2pipe"])
            args += ["-c:v", codec, "-i", str(path) if source == "file" else "pipe:0"]
            data = image if source == "pipe" else b""
            result = compare("decode", name+"-"+source,
                             ["-xerror", "-threads", "1", "-filter_threads", "1", *args,
                              "-c:v", "rawvideo", "-threads", "1", "-pix_fmt", fmt, "-f", "rawvideo", "pipe:1"], data)
            rejected += result[0] != 0

    for codec, fmt, w, h, data in raw_cases():
        args = ["-xerror", "-threads", "1", "-filter_threads", "1", "-f", "rawvideo", "-pix_fmt", fmt,
                "-video_size", f"{w}x{h}", "-i", "pipe:0", "-c:v", codec, "-threads", "1",
                "-pix_fmt", fmt, "-f", "image2pipe", "pipe:1"]
        _, image, _ = compare("encode", codec+"-"+fmt, args, data, require_output=True)
        decode("roundtrip-"+codec+"-"+fmt, codec, fmt, image)
    for case in (*pictures(), *refusals()):
        decode(case.name, case.family, case.fmt, case.wire)
    for case in extra_images():
        decode(*case)
    # Probe the registered decoder's negotiated pixel format and coded size.
    for suffix, name, data in (("pgm", "pgm", b"P5\n2 1\n255\n\x01\xfe"),
                               ("pam", "pam", b"P7\nWIDTH 1\nHEIGHT 1\nDEPTH 4\nMAXVAL 255\nTUPLTYPE X\nENDHDR\n1234")):
        path = scratch / ("probe." + suffix)
        path.write_bytes(data)
        a = compare("probe", name, ["-show_entries", "stream=codec_name,pix_fmt,width,height", "-of", "json",
                                    "-f", "image2", str(path)], b"", require_output=True)
        state = json.loads(a[1])["streams"][0]
        assert state["codec_name"] == name and state["height"] == 1, state
    assert rejected and same["decode"] > rejected, (rejected, same)
    traces = []
    for build in (stock, vive):
        tool = api_probe(build, scratch / ("floating-" + build.name), "float_probe.c")
        traces.append(subprocess.check_output([tool]))
    if traces[0] != traces[1]:
        at = next(i for i, (a, b) in enumerate(zip(*traces)) if a != b)
        raise AssertionError(f"Floating runtime trace mismatch at {at}: {traces[0][at:at+8].hex()} vs {traces[1][at:at+8].hex()}")
    return dict(same, rejected_decodes=rejected, parser_chunkings=check_parser(stock, vive, scratch),
                float_rounding_modes=4)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path, help="directory containing stock/ and vive/ FFmpeg")
    args = p.parse_args()
    with TemporaryDirectory() as directory:
        print(json.dumps(check(args.build / "stock", args.build / "vive", Path(directory)), indent=2))
