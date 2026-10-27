"""Compare actual registered VP8 decode, direct native callbacks and source mutations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import sys

from native_build import HERE, NAMES, ROOT
sys.path.insert(0, str(HERE.parent / "upstream"))
from qoi_upstream_check import link_line


def run(args, **options):
    return subprocess.run(args, check=True, capture_output=True, **options).stdout


def callback_guard(work, stock, link, cc, runtime):
    flags = ["-std=c11", "-O1", "-g", "-fsanitize=address,undefined",
             "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-DHAVE_AV_CONFIG_H",
             "-I", stock, "-I", stock / "src", "-I", HERE, "-I", runtime]
    objects = []
    for src in (HERE / "dsp_guard.c", stock / "src/libavcodec/vp8dsp.c",
                *(link / (name + ".c") for name in NAMES)):
        obj = work / (src.stem + ".o")
        run([cc, *flags, "-c", src, "-o", obj])
        objects.append(obj)
    args = [s for s in link_line(stock) if s != "-Qunused-arguments" and
            not (s.startswith("fftools/") and s.endswith(".o"))]
    args[0] = cc
    exe = work / "guard"
    i = args.index("ffmpeg_g")
    args[i:i + 1] = [exe, *objects, "-fsanitize=address,undefined"]
    run(args, cwd=stock)
    return run([exe]).decode().strip()


def input_pixels(w, h, frames):
    pixels = bytearray()
    for t in range(frames):
        for plane in range(3):
            width, height = (w, h) if plane == 0 else ((w + 1) // 2, (h + 1) // 2)
            for y in range(height):
                for x in range(width):
                    a, b = x + (3 * t) // 2, y + t // 2
                    pixels.append((a * 7 + b * 3 + (a // 9 % 2) * 47 +
                                   (b // 7 % 2) * 19 + plane * 79) % 240 + 8)
    return bytes(pixels)


def decode(binary, path, pipe=False):
    args = [binary, "-v", "error", "-xerror", "-threads", "1", "-f", "ivf", "-i",
            "pipe:0" if pipe else path, "-pix_fmt", "yuv420p", "-f", "rawvideo", "pipe:1"]
    return run(args, input=path.read_bytes() if pipe else None)


def packet_tags(data):
    pos = int.from_bytes(data[6:8], "little")
    tags = []
    while pos < len(data):
        size = int.from_bytes(data[pos:pos + 4], "little")
        tag = data[pos + 12]
        assert size >= 3 and pos + 12 + size <= len(data)
        tags.append((int.from_bytes(data[pos + 4:pos + 12], "little"),
                     (tag >> 1) & 7, not (tag & 1), bool(tag & 16)))
        pos += 12 + size
    return tags


def probed(build, path):
    return run([build / "ffprobe", "-v", "error", "-threads", "1", "-show_packets", "-show_frames",
                "-show_entries", "packet=pts,dts,duration,flags,size:frame=pts,key_frame,pict_type,width,height",
                "-of", "json", path])


MUTATIONS = {
    "motion": ("motion", "vp8_motion", "  bytes.store dst dp pixel ?",
               "  xor pixel pixel 1\n  bytes.store dst dp pixel ?"),
    "edge": ("filter", "vp8_filter_edge", "eq i length -> done sample", "eq i i -> done sample"),
    "residual": ("reconstruct", "vp8_residual_add", "  add value value delta", "  sub value value delta"),
    "walsh": ("reconstruct", "vp8_scatter_dc", "bytes.write blocks at u16le value",
              "bytes.write blocks at u16le 0"),
}


def mutant(work, checked, link, key, native, cc, runtime):
    module, name, original, replacement = MUTATIONS[key]
    altered = work / key
    altered.mkdir(exist_ok=True)
    for source in HERE.glob("*.vive"):
        shutil.copyfile(source, altered / source.name)
    src = altered / (module + ".vive")
    body = src.read_text()
    assert body.count(original) == 1, (name, original)
    src.write_text(body.replace(original, replacement))
    generated = altered / (name + ".c")
    generated.write_bytes(run([native, "export", src, name, "vive_" + name]))
    obj = generated.with_suffix(".o")
    run([cc, "-O3", "-std=c11", "-I", runtime, "-c", generated, "-o", obj])
    archive = altered / "libvive_vp8_dsp.a"
    run(["ar", "rcs", archive, *(obj if n == name else link / (n + ".o") for n in NAMES)])
    args = link_line(checked)
    args[args.index("-lvive_vp8_dsp")] = archive
    exe = altered / "ffmpeg"
    args[args.index("ffmpeg_g")] = exe
    run(args, cwd=checked)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True)
    parser.add_argument("--native-c", type=Path, required=True)
    parser.add_argument("--core-revision", help="Git revision of the supplied nativeC")
    parser.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    parser.add_argument("--encoder", default="ffmpeg", help="FFmpeg with libvpx, used only for input generation")
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    stock, checked, work = args.stock.resolve(), args.checked.resolve(), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    link = checked.parent / "link"
    imported = {}
    for mode, build in (("stock", stock), ("checked", checked)):
        imports = run(["nm", "-u", build / "libavcodec/vp8dsp.o"]).decode()
        imported[mode] = [n for n in NAMES if "vive_" + n in imports]
    assert imported == {"stock": [], "checked": list(NAMES)}, imported
    report = {"ffmpeg": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1", "core_revision": args.core_revision,
              "guard_compiler": run([args.cc, "--version"]).decode().splitlines()[0],
              "encoder": run([args.encoder, "-version"]).decode().splitlines()[0],
              "imports": imported, "callback_guard": callback_guard(work, stock, link, args.cc, args.runtime.resolve()),
              "streams": [], "mutations": {}}
    for w, h in ((80, 64), (67, 49)):
        frames = 24
        raw = input_pixels(w, h, frames)
        for profile in range(4):
            path = work / f"{w}x{h}-p{profile}.ivf"
            run([args.encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", f"{w}x{h}",
                 "-r", "12", "-i", "pipe:0", "-threads", "1", "-c:v", "libvpx", "-b:v", "160k",
                 "-g", "9", "-profile:v", str(profile), "-f", "ivf", "-y", path], input=raw)
            tags = packet_tags(path.read_bytes())
            assert len(tags) == frames and {t[1] for t in tags} == {profile}
            expected = decode(stock / "ffmpeg", path)
            assert expected == decode(checked / "ffmpeg", path) == decode(checked / "ffmpeg", path, pipe=True)
            timeline = probed(stock, path)
            assert timeline == probed(checked, path) and len(expected) == len(raw)
            kinds = Counter(f["pict_type"] for f in json.loads(timeline)["packets_and_frames"] if f["type"] == "frame")
            assert kinds["I"] and kinds["P"] and sum(kinds.values()) == frames
            report["streams"].append({"input": path.name, "profile": profile, "coded_size": path.stat().st_size,
                                      "frames": dict(kinds), "decoded_bytes": len(expected),
                                      "packets": len(tags), "time_base": "1/12"})
            if (w, h, profile) == (80, 64, 0):
                frame_size = len(raw) // frames
                for kind in MUTATIONS:
                    exe = mutant(work, checked, link, kind, args.native_c.resolve(), args.cc, args.runtime.resolve())
                    changed = decode(exe, path)
                    assert len(changed) == len(expected) and changed != expected, kind
                    first = next(i for i, (a, b) in enumerate(zip(expected, changed)) if a != b)
                    report["mutations"][kind] = {"first_changed_frame": first // frame_size,
                                                "first_changed_byte_in_frame": first % frame_size}
                assert report["mutations"]["motion"]["first_changed_frame"] > 0
    args.results.write_text(json.dumps(report, indent=2) + "\n")
    print(report["callback_guard"], len(report["streams"]), "streams and", len(MUTATIONS), "effective source mutations")


if __name__ == "__main__":
    main()
