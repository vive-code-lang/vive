"""Compare the registered H.264 qpel table with pinned portable and native FFmpeg."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0, str(PORT))
from h264_idct_check import decode, link_line, run
from h264_mc_chroma import fixtures
from h264_mc_luma.native_build import EXPORTS, NAMES, ROOT, library
from h264_mc_luma.oracle import check_luma

PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def guard(tmp, stock, build, runtime, cc):
    flags = ["-std=c11", "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-DHAVE_AV_CONFIG_H", "-I", HERE, "-I", runtime]
    qpel = Path("src/libavcodec/h264qpel.c")
    sources = [(HERE / "guard.c", stock, []), (stock / qpel, stock, ["-Dff_h264qpel_init=stock_qpel_init"]),
               (build / qpel, build, [])]
    sources.extend((build.parent / "link" / (name + ".c"), stock, []) for name in EXPORTS)
    objects = []
    for i, (source, configured, defines) in enumerate(sources):
        obj = tmp / f"guard-{i}.o"
        run(cc, *flags, "-I", configured, "-I", configured / "src", *defines, "-c", source, "-o", obj)
        objects.append(obj)
    args = [arg for arg in link_line(stock) if arg != "-Qunused-arguments" and
            not (arg.startswith("fftools/") and arg.endswith(".o"))]
    args[0] = cc
    exe = tmp / "guard"
    i = args.index("ffmpeg_g")
    args[i:i+1] = [exe, *objects, "-fsanitize=address,undefined"]
    run(*args, cwd=stock)
    return run(exe, stdout=subprocess.PIPE, text=True).stdout.strip()


def relink(build, archive, exe, *objects):
    args = link_line(build)
    i = args.index("ffmpeg_g")
    args[i:i+1] = [exe, *objects]
    args[args.index("-lvive_h264_mc_luma")] = archive
    run(*args, cwd=build)
    return exe


def observed(tmp, build, runtime, cc):
    src = (build / "src/libavcodec/h264_mb.c").read_text()
    marker = "static av_always_inline void mc_dir_part("
    assert src.count(marker) == 1
    src = src.replace(marker, "void qpel_reference(int,int,int,int,int,int);\n" + marker)
    for component, index in (("y", 0), ("cb", 1), ("cr", 2)):
        marker = f"qpix_op[luma_xy](dest_{component}, src_{component}, sl->mb_linesize);"
        assert src.count(marker) == 1
        src = src.replace(marker, f"qpel_reference({index}, list, emu, !!MB_FIELD(sl), "
                          "pic->parent == h->cur_pic_ptr, !!pic->parent->long_ref);\n        " + marker)
    mb = tmp / "h264_mb.o"
    (tmp / "h264_mb.c").write_text(src)
    run(cc, "-std=c11", "-O3", "-fPIC", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
        "-I", build / "src/libavcodec", "-c", tmp / "h264_mb.c", "-o", mb)
    objects = [tmp / "observe.o"]
    run(cc, "-std=c11", "-O3", "-I", HERE, "-c", HERE / "observe.c", "-o", objects[0])
    for name in NAMES:
        obj = tmp / (name + "-observed.o")
        run(cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, f"-Dvive_{name}=observe_{name.split('_')[-1]}",
            "-c", build.parent / "link" / (name + ".c"), "-o", obj)
        objects.append(obj)
    archive = tmp / "observed.a"
    run("ar", "rcs", archive, *objects)
    return relink(build, archive, tmp / "observed-ffmpeg", mb)


def mutation(tmp, build, native, runtime, cc):
    root = tmp / "mutation-source"
    path = root / HERE.relative_to(ROOT) / "qpel.vive"
    path.parent.mkdir(parents=True)
    (root / "core").symlink_to(ROOT / "core", target_is_directory=True)
    for unit in HERE.glob("*.vive"):
        if unit.name != path.name:
            (path.parent / unit.name).symlink_to(unit)
    source = (HERE / "qpel.vive").read_text()
    marker = "fn diagonal_precision() -> shift = 10"
    assert source.count(marker) == 1
    path.write_text(source.replace(marker, "fn diagonal_precision() -> shift = 9"))
    archive = library(tmp / "mutation-link", native, cc, runtime, path)
    return relink(build, archive, tmp / "mutated-ffmpeg")


def compare(tmp, stock, release, observer, path, fmt, frames, size):
    target = decode(stock / "ffmpeg", path, fmt)
    actual = decode(release / "ffmpeg", path, fmt)
    record = tmp / "trace"
    record.write_bytes(b"")
    traced = decode(observer, path, fmt, {**os.environ, "VIVE_H264_QPEL_TRACE": str(record)})
    assert target == actual == traced and len(actual) == frames * size, path.name
    slots, components, refs = Counter(), Counter(), Counter()
    phase_calls = [0] * 16
    for d, side, xy, avg, plane, li, emu, field, same, long_ref in struct.iter_unpack("10B", record.read_bytes()):
        assert d in (8, 9, 10, 12, 14) and side in (4, 8, 16) and xy < 16
        assert plane < 3 and max(avg, li, emu, field, same, long_ref) < 2
        slots[d, side, avg, xy] += 1
        phase_calls[xy] += 1
        components[plane] += 1
        refs['list' + str(li)] += 1
        for flag, value in (("emulated", emu), ("field", field), ("same_picture", same), ("long_term", long_ref)):
            refs[flag] += value
    masks = {}
    for depth, side, avg, xy in sorted(slots):
        key = f"{depth}/{side}/{'avg' if avg else 'put'}"
        masks[key] = masks.get(key, 0) | (1 << xy)
    return target, {"frames": frames, "raw_bytes": len(actual), "calls": sum(slots.values()),
                    "component_calls": dict(components), "references": dict(refs), "phase_calls": phase_calls,
                    "phase_masks": {key: f"{value:04x}" for key, value in masks.items()}}


def shared_consumers(tmp, stock, release, observer, samples):
    raw = tmp / "moving.yuv"
    width, height = 96, 64
    with raw.open("wb") as out:
        for t in range(12):
            out.write(bytes((((x + t) * 19 ^ (y + t // 2) * 13) + x * y) & 255
                            for y in range(height) for x in range(width)))
            for plane in (1, 2):
                out.write(bytes((((x + t) * 29 ^ (y + 2 * t) * 11) + x * y + plane * 97) & 255
                                for y in range(height // 4) for x in range(width // 4)))
    cases = {codec: ["-i", samples / "real" / filename, "-an", "-frames:v", "12", "-c:v", "rawvideo"]
             for codec, filename in (("rv30", "rv30.rm"), ("rv40", "spygames-2MB.rmvb"))}
    # Four motion vectors and 4:1:0 chroma select the 2x2 quarter-pixel table.
    cases["snow-encode"] = ["-f", "rawvideo", "-pix_fmt", "yuv410p", "-s", f"{width}x{height}",
                            "-i", raw, "-c:v", "snow", "-qscale:v", "2", "-flags", "+qpel+mv4+bitexact",
                            "-motion_est", "iter", "-dia_size", "2", "-cmp", "12", "-subcmp", "12"]
    common = ["-v", "fatal", "-bitexact", "-threads", "1"]
    stream = tmp / "snow.nut"
    run(stock / "ffmpeg", *common, *cases["snow-encode"], "-threads", "1", "-f", "nut", stream)
    cases["snow-decode"] = ["-i", stream, "-c:v", "rawvideo"]
    result = {}
    for name, args in cases.items():
        trace = tmp / "shared.trace"
        trace.write_bytes(b"")
        outputs = [subprocess.check_output([exe, *common, *args,
                                            "-threads", "1", "-f", "framecrc", "-"], env=env)
                   for exe, env in ((stock / "ffmpeg", None), (release / "ffmpeg", None),
                                    (observer, os.environ | {"VIVE_H264_QPEL_TRACE": str(trace)}))]
        frames = sum(line.startswith(b"0,") for line in outputs[0].splitlines())
        records = list(struct.iter_unpack("10B", trace.read_bytes()))
        assert frames and outputs[0] == outputs[1] == outputs[2] and records, name
        widths = Counter(row[1] for row in records)
        if name.startswith("snow-"):
            assert widths[2] > 0, name
        result[name] = {"frames": frames, "checked_calls": len(records), "calls_by_width": dict(widths),
                        "phases": sorted({row[2] for row in records})}
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--vive", required=True, type=Path)
    p.add_argument("--shared-samples", type=Path, help="FATE sample root for RealVideo and Snow dispatch")
    p.add_argument("--extended", type=Path, help="retained 20-stream reconstruction corpus")
    p.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    p.add_argument("--cc", default="cc")
    p.add_argument("--guard-cc", help="compiler with ASan/UBSan runtimes")
    p.add_argument("--report", type=Path, required=True)
    args = p.parse_args()
    stock, build = args.stock.resolve(), args.vive.resolve()
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        result = {"ffmpeg": PIN, "guard": guard(tmp, stock, build, args.runtime, args.guard_cc or args.cc),
                  "streams": {}}
        print(result["guard"], flush=True)
        trace = observed(tmp, build, args.runtime, args.cc)
        mutant = mutation(tmp, build, args.native_c, args.runtime, args.cc)
        profiles = json.loads((PORT / "upstream/h264_pred_lossless_results.json").read_text())["streams"]
        for name, row in profiles.items():
            src = PORT / "results/h264-idct/streams" / (name + ".h264")
            if not src.is_file():
                if not args.extended:
                    continue
                src = args.extended / (name + ".h264")
            _, out = compare(tmp, stock, build, trace, src, row["pixel_format"], row["frames"],
                             row["raw_bytes"] // row["frames"])
            result["streams"][name] = out
        for depth, chroma in [(d, 1) for d in (8, 9, 10, 12, 14)] + [(10, 2)]:
            fmt = ("yuv420p" if chroma == 1 else "yuv422p") + ("" if depth == 8 else f"{depth}le")
            path = tmp / ("phases-" + fmt + ".h264")
            path.write_bytes(fixtures.stream(depth, chroma, 8))
            size = fixtures.WIDTH * fixtures.HEIGHT * (3 if chroma == 1 else 4) // 2 * (1 + (depth > 8))
            raw, row = compare(tmp, stock, build, trace, path, fmt, 24, size)
            assert len(row["phase_masks"]) == 6 and set(row["phase_masks"].values()) == {"ffff"}, (fmt, row)
            row["independent_b_picture_luma_samples"] = check_luma(raw, depth, 8, size)
            result["streams"][path.stem] = row
            if depth == 8:
                changed = decode(mutant, path, fmt)
                assert len(raw) == len(changed)
                diffs = [sum(a != b for a, b in zip(raw[i:i+size], changed[i:i+size])) for i in range(0, len(raw), size)]
                assert all(diffs[i] > 0 if i % 3 == 1 else diffs[i] == 0 for i in range(24)), diffs
                result["mutation"] = {"change": "diagonal shift 10 to 9", "stream": path.stem,
                                      "different_bytes_per_frame": diffs}
        for depth, chroma in ((8, 1), (10, 2)):
            fmt = "yuv420p" if chroma == 1 else "yuv422p10le"
            path = tmp / ("complementary-" + fmt + ".h264")
            path.write_bytes(fixtures.field_stream(depth, chroma))
            size = fixtures.WIDTH * fixtures.HEIGHT * (3 if chroma == 1 else 4) // 2 * (1 + (depth > 8))
            raw, row = compare(tmp, stock, build, trace, path, fmt, 1, size)
            row["independent_samples"] = fixtures.check_field_pixels(raw, depth, chroma)
            assert row["references"]["same_picture"] == row["calls"] > 0
            result["streams"][path.stem] = row
        if args.shared_samples:
            result["shared_consumers"] = shared_consumers(tmp, stock, build, trace, args.shared_samples.resolve())
        args.report.write_text(json.dumps(result, indent=2) + "\n")
        print("Matched", len(result["streams"]), "streams and", sum(r["calls"] for r in result["streams"].values()), "calls")


if __name__ == "__main__":
    main()
