"""Exercise the registered FFmpeg QOI callbacks, their FATE targets and error paths."""
import argparse
import json
import os
from pathlib import Path
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[2] / "upstream"
sys.path.insert(0, str(HERE))
from qoi_build import CORE, ENTRIES, OUT
sys.path.insert(0, str(HERE.parent))
from reference import RELEASE, REVISION

FATE = ("fate-lavf-qoi", "fate-lavf-qoipipe")
SYMBOLS = {"qoidec": ["vive_qoi_header", "vive_qoi_info", "vive_qoi_decode_frame"],
           "qoienc": ["vive_qoi_encode_frame"]}


def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)


def link_line(build):
    lines = subprocess.check_output(["make", "-snW", "libavcodec/libavcodec.a", "V=1", "ffmpeg_g"],
                                   cwd=build, text=True).splitlines()
    links = [shlex.split(line) for line in lines if " -o ffmpeg_g " in line]
    assert len(links) == 1, "could not locate the unstripped FFmpeg link command"
    return links[0]


def verify_callbacks(build, patched, temp):
    banner = subprocess.check_output([build / "ffmpeg", "-version"]).decode().splitlines()[0]
    assert banner.startswith(f"ffmpeg version {RELEASE} ")
    for codec, functions in SYMBOLS.items():
        names = subprocess.check_output(["nm", "-u", build / "libavcodec" / (codec + ".o")],
                                        text=True).splitlines()
        names = {line.split()[-1].lstrip("_") for line in names if line.split()}
        assert all((name in names) == patched for name in functions), (codec, names)

    # Link a public libavcodec client with this build's actual libraries.
    # It supplies negative linesizes on the encoder input and through a
    # decoder get_buffer2 callback; the expected logical rows are identical.
    source = Path((build / "src").resolve())
    original = link_line(build)
    obj, exe = temp / "frame.o", temp / "frames"
    run(original[0], "-std=c11", "-I", source, "-I", build, "-x", "c", "-c",
        HERE / "qoi_frame_check.h", "-o", obj)
    link = [arg for arg in original if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    pos = link.index("ffmpeg_g")
    link[pos:pos+1] = [str(exe), str(obj)]
    run(*link, cwd=build)
    run(exe)
    return {codec: functions if patched else [] for codec, functions in SYMBOLS.items()}


def decode(exe, source):
    return subprocess.check_output([exe, "-v", "error", "-xerror", "-f", "image2",
                                    "-c:v", "qoi", "-i", source, "-frames:v", "1",
                                    "-f", "rawvideo", "-pix_fmt", "rgba", "pipe:1"])


def compare_images(stock, vive):
    items = []
    files = sorted((stock / "tests/data/images/qoi").glob("*.qoi"))
    assert len(files) == 13, "use KEEP_FILES=1 when running fate-lavf-qoi"
    for a in files:
        b = vive / "tests/data/images/qoi" / a.name
        raw = decode(stock / "ffmpeg", a)
        assert decode(vive / "ffmpeg", a) == raw and decode(stock / "ffmpeg", b) == raw
        stock_data, vive_data = a.read_bytes(), b.read_bytes()
        w, h = struct.unpack_from(">II", stock_data, 4)
        assert len(raw) == w * h * 4
        items.append({"image": a.name, "width": w, "height": h, "rgba_bytes": len(raw),
                      "stock_packet_bytes": len(stock_data), "vive_packet_bytes": len(vive_data),
                      "stock_to_vive_rgba_equal": True, "vive_to_stock_rgba_equal": True,
                      "encoded_bytes_identical": stock_data == vive_data})
    return items


def expect_error(exe, image, encode, marker, env=None):
    args = [exe, "-hide_banner", "-loglevel", "error", "-xerror"]
    if encode:
        args += ["-f", "rawvideo", "-pixel_format", "rgba", "-video_size", "3x2", "-i", "pipe:0",
                 "-frames:v", "1", "-c:v", "qoi", "-f", "image2pipe", "pipe:1"]
    else:
        args += ["-f", "image2", "-c:v", "qoi", "-i", image, "-frames:v", "1",
                 "-pix_fmt", "rgba", "-f", "rawvideo", "pipe:1"]
    result = subprocess.run(args, input=bytes(24), capture_output=True, env=env)
    assert result.returncode and marker in result.stderr and not result.stdout, result.stderr


def verify_refusal(build, temp, image):
    # Relink a separate executable, replacing only the four Vive symbols. A
    # marker proves FFmpeg really called the simulated refusing/short codec.
    link = link_line(build)
    obj, exe = temp / "refusal.o", temp / "ffmpeg-refusal"
    run(link[0], "-std=c11", "-I", HERE, "-x", "c", "-c", HERE / "qoi_refusal.h", "-o", obj)
    link[link.index("ffmpeg_g")] = str(exe)
    link[link.index("-lvive_qoi")] = str(obj)
    run(*link, cwd=build)
    modes = ["header-refuse", "info-refuse", "decode-refuse", "decode-short",
             "encode-refuse", "encode-short", "encode-overflow"]
    for mode in modes:
        expect_error(exe, image, mode.startswith("encode"), f"Vive QOI probe: {mode}".encode(),
                     {**os.environ, "VIVE_QOI_PROBE": mode})
    return modes



def verify_cache_failure(build, temp, image):
    # Keep the real checked opcode/row code and FFmpeg's own allocator.
    # Deny only its 64-word Vive color-cache allocation in a separate binary.
    hook = temp / "deny.h"
    hook.write_text("#include <stddef.h>\nvoid *deny_qoi_cache(size_t, size_t);\n"
                    "#define VV_CALLOC deny_qoi_cache\n")
    impl = temp / "deny.c"
    impl.write_text('#include <stdio.h>\n#include <stdlib.h>\n'
                    'void *deny_qoi_cache(size_t n, size_t width) {\n'
                    '    if (n == 64 && width == 8) { fputs("Vive QOI cache refused\\n", stderr); return NULL; }\n'
                    '    return calloc(n, width);\n}\n')
    link = link_line(build)
    objects = [temp / "deny.o"]
    run(link[0], "-std=c11", "-O2", "-c", impl, "-o", objects[0])
    for name in ENTRIES:
        obj = temp / (name + ".o")
        run(link[0], "-std=c11", "-O2", "-I", CORE / "runtime", "-include", hook, "-c",
            build.parent / "link" / (name + ".c"), "-o", obj)
        objects.append(obj)
    exe = temp / "ffmpeg-cache-refused"
    link[link.index("ffmpeg_g")] = str(exe)
    i = link.index("-lvive_qoi")
    link[i:i + 1] = list(map(str, objects))
    run(*link, cwd=build)
    for encode in (False, True):
        expect_error(exe, image, encode, b"Vive QOI cache refused")
    return ["decode", "encode"]

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", type=Path, default=OUT / "stock")
    p.add_argument("--vive-build", type=Path, default=OUT / "vive")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    stock, vive = args.stock_build.resolve(), args.vive_build.resolve()
    report = {"ffmpeg_release": RELEASE, "ffmpeg_source_revision": REVISION,
              "fate_targets": list(FATE), "builds": {}}
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        for name, build in (("stock", stock), ("vive", vive)):
            run("make", "-j4", *FATE, "KEEP_FILES=1", cwd=build)
            result = {(target.removeprefix("fate-")):
                      (build / "tests/data/fate" / (target.removeprefix("fate-") + ".rep")).read_text().strip()
                      for target in FATE}
            for target, value in result.items():
                assert value.startswith(target + ":0:"), value
            report["builds"][name] = {"fate": result, "codec_objects_reference":
                verify_callbacks(build, name == "vive", temp), "positive_negative_avframe_cases": 8}
        report["frames"] = compare_images(stock, vive)
        image = temp / "valid.qoi"
        image.write_bytes(struct.pack(">4sIIBB", b"qoif", 3, 2, 4, 0) + bytes([0xC5]) + b"\0" * 7 + b"\1")
        report["refusal_modes"] = verify_refusal(vive, temp, image)
        report["actual_color_cache_denials"] = verify_cache_failure(vive, temp, image)
    print("Both native FFmpeg executables pass QOI FATE; all 13 frames match in both directions. "
          "RGB/RGBA positive and negative AVFrame strides, four linked exports, seven refusal/short-output hooks, and both real cache denials passed.")
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
