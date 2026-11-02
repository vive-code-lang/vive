"""Run bounded swscale frames through the original linked FFmpeg 8.1.1 controls."""
import argparse
import ctypes
import importlib.util
from itertools import permutations
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[6]
HERE = ROOT / "ports/ffmpeg/swscale"
sys.path.insert(0, str(HERE.parents[3] / "upstream"))
sys.path.insert(0, str(HERE))
import check as packed
import geometry_check as geometry
import geometry_bench
import geometry_native
import nearest_check
import planar_check as planar
from avclient import client_link


def invoke(exe, *args):
    run = subprocess.run([str(exe), *map(str, args)], text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError((exe, args, run.stderr, run.stdout))
    return run.stdout


def capture(family, shape, source, expected):
    directory = ROOT / "benchmarks/cases/ports/ffmpeg/swscale" / ("video_swscale_" + family)
    assert (directory / (shape + ".input")).read_bytes() == source
    assert (directory / (shape + ".stock")).read_bytes() == expected


def storage_imports(directory, compiler):
    # Old sources selected the storage frontend explicitly. Unified Core selects it from the checked graph.
    if "import storage" not in (compiler.parents[3] / "std/bit_reader_le.vive").read_text().splitlines():
        for source in directory.glob("*.vive"):
            source.write_text(source.read_text().removeprefix("import storage\n"))


def packed_frames(a, work):
    cmd = client_link(a.stock_build)
    output = work / "packed-client"
    pos = cmd.index("ffprobe_g")
    flags = ["-DVIVE_SWS_WITH_FFMPEG=1"]
    if a.family == "packed-ir":
        spec = importlib.util.spec_from_file_location("packed_ir", HERE / "packed-ir/compare.py")
        recipe = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(recipe)
        original, candidate = recipe.source(work)
        storage_imports(original.parent, a.compiler)
        storage_imports(candidate.parent, a.compiler)
        units = packed.compile_exports(a.compiler, work, candidate, image_entry="sws_image")
        control = work / "control.c"
        with control.open("wb") as stream:
            subprocess.run([a.compiler, "export", original, "sws_image", "vive_sws_generic"], stdout=stream, check=True)
        for label, unit in [("ordinary", units[0]), ("published", control)]:
            obj = work / (label + ".o")
            result = subprocess.run([os.getenv("CC", "clang"), "-O3", "-Rpass=loop-vectorize", "-I",
                                     a.compiler.parents[3] / "runtime", "-c", unit, "-o", obj],
                                    text=True, capture_output=True, check=True)
            a.artifacts[label] = {"c_bytes": unit.stat().st_size, "instruction_labels": len(re.findall(rb"(?m)^L\d+:", unit.read_bytes())),
                                  "object_bytes": obj.stat().st_size, "vectorized_loops": result.stderr.count("remark: vectorized loop")}
        units.append(control)
        flags = ["-DCOMPARE_GENERIC"]
    else:
        units = packed.compile_exports(a.compiler, work)
    cmd[pos:pos+1] = [output, "-O3", "-std=c11", *flags, "-I", HERE,
                       "-I", a.compiler.parents[3] / "runtime", "-I", a.stock_build,
                       "-I", (a.stock_build / "src").resolve(), HERE / "compare.c", *units]
    subprocess.run(cmd, cwd=a.stock_build, check=True)
    pairs = [(f, 6) for f in range(9)] + [(6, t) for t in range(9) if t != 6]
    for f, t in pairs:
        w, h = (32 if a.family == "packed-ir" else 33), 8
        source = packed.pixels(f, w, h, False)
        inp, oracle = work / "source", work / "oracle"
        inp.write_bytes(source)
        oracle.write_bytes(packed.stock(a.ffmpeg, source, f, t, w, h))
        samples = invoke(output, f, t, w, h, inp, oracle, a.calls, a.blocks)
        yield {"from": packed.FORMATS[f], "to": packed.FORMATS[t], "size": [w, h],
               "elapsed_rows": [line.split() for line in samples.splitlines()]}
    for f, t, label in [(2, 6, "gray-rgba"), (4, 6, "rgb24-rgba"), (6, 4, "rgba-rgb24"), (6, 2, "rgba-gray")]:
        source = packed.pixels(f, 31, 4, False)
        capture("packed", label, source, packed.stock(a.ffmpeg, source, f, t, 31, 4, scalar=True))


def resize_frames(a, work):
    control = geometry_bench.checkout_control(work, "ba46fd75d97413d493062d2fd1f278a140b738b3") if a.family == "gray-filter" else None
    if control:
        storage_imports(control, a.compiler)
    exe = geometry_native.build_caller(a.compiler, a.stock_build, work, False, control)
    dims = (32, 11, 17, 9)
    rows = [(fmt, mode, dims) for fmt in range(9) for mode in range(3) if geometry.admitted(fmt, mode, dims)]
    rows.extend([(fmt, 0, (32, 11, 15, 7)) for fmt in (4, 6)])
    rows.extend([(2, mode, (32, 4, 16, 4)) for mode in (1, 2)])
    if control:
        rows = [(2, mode, geom) for mode in (1, 2) for geom in [(32, 4, 16, 4), (64, 18, 21, 7)]]
    for fmt, mode, (sw, sh, dw, dh) in rows:
        dim = (sw, sh, dw, dh)
        data = (nearest_check.source_image(fmt, sw, sh) if mode == 0 and fmt in (4, 6)
                else random.Random(3 + sw * 7919 + sh * 17 + fmt).randbytes(packed.row_bytes(fmt, sw) * sh))
        inp, oracle = work / "source", work / "oracle"
        inp.write_bytes(data)
        expected = geometry.resize_stock(a.ffmpeg, data, fmt, dim, geometry.FILTERS[mode])
        oracle.write_bytes(expected)
        if (fmt, mode, dim) in [(2, 0, dims), (6, 0, dims)]:
            capture("resize", "nearest-gray" if fmt == 2 else "nearest-rgba", data, expected)
        if fmt == 2 and mode in (1, 2) and dim == (32, 4, 16, 4):
            capture("resize", "bilinear-gray" if mode == 1 else "bicubic-gray", data, expected)
        clocks = [a.calls, a.blocks] if a.blocks or control else []
        result = invoke(exe, fmt, mode, *dim, inp, oracle, *clocks)
        yield {"format": packed.FORMATS[fmt], "filter": geometry.FILTERS[mode], "geometry": dim,
               "elapsed_rows": [line.split() for line in result.splitlines() if len(line.split()) == 5]}


def gray_stages(a, work):
    spec = importlib.util.spec_from_file_location("gray_profile", HERE / "gray-horizontal/profile.py")
    profile = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(profile)
    source = geometry_bench.checkout_control(work, profile.REV)
    storage_imports(source, a.compiler)
    code = invoke(a.compiler, "export", source / "resize.vive", "sws_resize", "vive_sws_resize")
    observer = profile.instrument(code)
    if not a.blocks:
        observer = observer.replace(profile.intro, profile.intro + "\n#undef MEASURE\n#define MEASURE(slot, expr) (++stage[slot], (expr))\n", 1)
    base_lib, plain = profile.library(work, code, "plain", a.compiler)
    observed_lib, observed = profile.library(work, observer, "observed", a.compiler)
    stages = (ctypes.c_uint64 * 5).in_dll(observed_lib, "stage")
    for dims in [(32, 4, 16, 4), (64, 18, 21, 7)]:
        sw, sh, dw, dh = dims
        data = random.Random(3 + sw * 7919 + sh * 17 + 2).randbytes(sw * sh)
        src = (ctypes.c_ubyte * len(data)).from_buffer_copy(data)
        dst, written = (ctypes.c_ubyte * (dw * dh))(), ctypes.c_uint64()
        for mode, name in [(1, "bilinear"), (2, "bicubic")]:
            gold = geometry.resize_stock(a.ffmpeg, data, 2, dims, name)
            args = [src, len(src), dst, len(dst), 2, mode, *dims, sw, dw, ctypes.byref(written)]
            before = list(stages)
            for fn in (plain, observed):
                assert fn(*args) and written.value == len(dst) and bytes(dst) == gold
            if not a.blocks:
                assert list(stages) == [n + 1 for n in before]
            records = []
            for block in range(a.blocks):
                for call in range(a.calls):
                    sample = {}
                    for label in (("plain", "instrumented") if (block + call) % 2 == 0 else ("instrumented", "plain")):
                        start = perf_counter_ns()
                        ok = (plain if label == "plain" else observed)(*args)
                        sample[label] = perf_counter_ns() - start
                        assert ok and bytes(dst) == gold
                    sample.update(zip(profile.STAGES, stages, strict=True))
                    records.append(sample)
            yield {"filter": name, "geometry": dims, "elapsed_rows": records}


def planar_frames(a, work):
    lib = planar.load(planar.build(a.compiler, a.stock_build, work))
    lib.planar_policy(0)
    orders = list(permutations(range(3)))
    cells = [(16, 12, 0, 2, 2, 1, 0), (16, 12, 0, 1, 2, 1, 0), (17, 13, 0, 0, 2, 1, 0),
             (16, 12, 1, 3, 1, 2, 2), (16, 12, 2, 4, 9, 1, 0)]
    for w, h, sub, layout, matrix, rng, loc in cells:
        for direction in (0, 1):
            settings = (sub, layout, matrix, rng, loc, 0)
            raw = planar.sample((w, h), settings, direction)
            shapes = planar.shape(w, h, sub, layout)
            length = sum(x * y for x, y in shapes[:3]) if direction else shapes[3][0] * h
            trial = lib.planar_open(w, h, sub, layout, rng, matrix, loc, 0, direction, 0, raw, 211, 17)
            assert trial
            def pixels(arm):
                result = (ctypes.c_ubyte * length)()
                assert lib.planar_run(trial, arm, result)
                return bytes(result)
            try:
                expected = pixels(0)
                assert pixels(1) == expected == pixels(2)
                if (w, h, sub, layout, direction) in [(16, 12, 0, 2, 0), (16, 12, 0, 1, 1)]:
                    capture("planar", "bgr24-yuv420" if direction else "yuv420-rgb0", raw, expected)
                samples = []
                for block in range(a.blocks):
                    for pos, arm in enumerate(orders[block % len(orders)]):
                        samples.append([block, pos, ("stock_reused", "stock_fresh", "vive")[arm],
                                        a.calls, lib.planar_measure(trial, arm, a.calls)])
                assert pixels(0) == expected == pixels(1) == pixels(2)
            finally:
                lib.planar_close(trial)
            yield {"geometry": [w, h], "settings": settings, "inverse": direction, "elapsed_rows": samples}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("packed", "packed-ir", "resize", "gray-filter", "gray-stages", "planar"))
    parser.add_argument("--compiler", type=Path, default=os.getenv("NATIVE_C", ROOT / "core/.lake/build/bin/nativeC"))
    parser.add_argument("--stock-build", type=Path, default=os.getenv("VIVE_FFMPEG_BUILD",
                        ROOT / ".research-cache/ffmpeg/vive-media-img2dec-close-builtin/stock"))
    parser.add_argument("--ffmpeg", type=Path, default=os.getenv("VIVE_FFMPEG"), help="8.1.1 rawvideo CLI when separate from the linked build")
    parser.add_argument("--calls", type=int, default=8)
    parser.add_argument("--blocks", type=int, default=6, help="zero verifies all outputs without timing")
    args = parser.parse_args()
    args.compiler, args.stock_build = args.compiler.resolve(), args.stock_build.resolve()
    args.ffmpeg = (args.ffmpeg or args.stock_build / "ffmpeg").resolve()
    if args.calls < 1 or args.blocks < 0:
        parser.error("calls must be positive and blocks nonnegative")
    version = invoke(args.ffmpeg, "-version").splitlines()[0]
    if not version.startswith("ffmpeg version 8.1.1 "):
        parser.error("the swscale rawvideo oracle requires the pinned FFmpeg 8.1.1")
    family = {"packed": packed_frames, "packed-ir": packed_frames, "resize": resize_frames,
              "gray-filter": resize_frames, "gray-stages": gray_stages, "planar": planar_frames}[args.family]
    args.artifacts = {}
    with tempfile.TemporaryDirectory(prefix="vive-swscale-replay-") as directory:
        rows = list(family(args, Path(directory).resolve()))
    print(json.dumps({"family": args.family, "stock": version, "frames": rows, "compiled_artifacts": args.artifacts}))


if __name__ == "__main__":
    main()
