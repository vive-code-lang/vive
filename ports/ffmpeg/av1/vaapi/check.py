"""Compare submitted VA-API buffers and lifecycle with the registered FFmpeg implementation."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link

DRIVER = {
    "ff_thread_get_buffer": "probe_get_buffer",
    "ff_vaapi_decode_make_param_buffer": "probe_param",
    "ff_vaapi_decode_make_slice_buffer": "probe_slice",
    "ff_vaapi_decode_issue": "probe_issue",
    "ff_vaapi_decode_cancel": "probe_cancel",
    "ff_vaapi_decode_init": "probe_init",
    "ff_vaapi_decode_uninit": "probe_uninit",
    "ff_vaapi_common_frame_params": "probe_frame_params",
    "av_frame_alloc": "probe_alloc",
    "av_frame_free": "probe_free",
    "av_frame_ref": "probe_ref",
    "av_realloc_array": "probe_grow",
    "ff_av1_vaapi_hwaccel": "capture_av1_vaapi",
}

PREPARE = """
#define ff_av1_decoder capture_private_av1_decoder
#include "libavcodec/av1dec.c"
void probe_decoder_prepare(AV1DecContext *s)
{
    av_assert0(!init_tile_data(s));
    memset(s->cur_frame.gm_invalid, 0, sizeof(s->cur_frame.gm_invalid));
    memset(&s->cur_frame.film_grain, 0, sizeof(s->cur_frame.film_grain));
    global_motion_params(s);
    load_grain_params(s);
    s->cur_frame.force_integer_mv =
        s->raw_frame_header->frame_type == AV1_FRAME_KEY ||
        s->raw_frame_header->frame_type == AV1_FRAME_INTRA_ONLY ||
        s->raw_frame_header->force_integer_mv;
}
int probe_decoder_tiles(AVCodecContext *av, const AV1RawTileGroup *tiles)
{
    return get_tiles_info(av, tiles);
}
"""

def run(args, **kw):
    return subprocess.run(args, check=True, **kw)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "link", "va-include", "work", "samples", "vectors"):
        p.add_argument("--" + arg, required=True, type=lambda s: Path(s).resolve())
    p.add_argument("--grid", type=lambda s: Path(s).resolve(), action="append", default=[],
                   help="additional AV1 recording with exactly 64 tile columns or rows")
    p.add_argument("--cc", default="clang")
    p.add_argument("--ubsan-library", type=Path, help="an installed bounds sanitizer runtime")
    args = p.parse_args()
    work, build = args.work, args.stock
    work.mkdir(parents=True, exist_ok=True)
    src = (build / "src").resolve()
    original = src / "libavcodec/vaapi_av1.c"
    checked_dir = work / "libavcodec"
    checked_dir.mkdir(exist_ok=True)
    checked = checked_dir / original.name
    shutil.copyfile(original, checked)
    patch = (HERE / "ffmpeg.patch").read_text()
    run(["patch", "-f", "-p1"], cwd=work,
        input=patch[patch.index("--- a/libavcodec/vaapi_av1.c"):], text=True, stdout=subprocess.DEVNULL)
    oracle = original.read_text()
    for count, dimension in (("tile_cols", "width"), ("tile_rows", "height")):
        old = f"i < frame_header->{count}; i++"
        assert oracle.count(old) == 1
        oracle = oracle.replace(old, f"i < FFMIN(frame_header->{count}, FF_ARRAY_ELEMS(pic_param.{dimension}_in_sbs_minus_1)); i++")
    fixed = work / "bounded-oracle.c"
    fixed.write_text(oracle)
    compile = [args.cc, "-std=c17", "-O2", "-g", "-D_GNU_SOURCE", "-DHAVE_AV_CONFIG_H", "-Wno-deprecated-declarations",
               *["-I" + str(d) for d in (build, src, src / "libavcodec", args.va_include, args.link)]]
    capture = work / "capture.o"
    run([*compile, "-c", HERE / "check.c", "-o", capture])
    prepare = work / "prepare.c"
    prepare.write_text(PREPARE)
    run([*compile, "-c", prepare, "-o", work / "prepare.o"])
    link = client_link(build)
    idx = link.index("-o")
    harness = [capture, work / "prepare.o"]
    flag = "-fsanitize=bounds"
    binaries = {}
    for name, tu in (("stock", original), ("vive", checked), ("bounded", fixed), ("ubsan", original)):
        bin = work / name
        obj = work / (name + ".o")
        instrument = [flag, "-fno-sanitize-recover=bounds"] if name == "ubsan" else []
        definitions = [f"-D{k}={v}" for k,v in DRIVER.items()]
        run([*compile, *definitions, *instrument, f"-DCONFIG_LIBVIVE_AV1_VAAPI={int(name == 'vive')}",
             "-c", tu, "-o", obj])
        native = [args.link / "libvive_av1_vaapi.a"] if name == "vive" else []
        sanitize = [args.ubsan_library] if instrument and args.ubsan_library else instrument
        run([*link[:idx], "-o", bin, *harness, obj, *sanitize, *native, *link[idx+2:]], cwd=build)
        binaries[name] = bin
    cases = {"stress": ["--stress"], "max-grid": ["--max-grid"]}
    for sample in sorted([*args.samples.glob("*.ivf"), *args.samples.glob("*.obu"), *args.vectors.glob("*.ivf")]):
        cases[sample.name] = [sample]
    boundary = {"max-grid", *(sample.name for sample in args.grid)}
    cases.update({sample.name: [sample] for sample in args.grid})
    for name, case in cases.items():
        baseline = "bounded" if name in boundary else "stock"
        entries = []
        summaries = []
        for variant in (baseline, "vive"):
            out = work / f"{name}.{variant}.capture"
            with out.open("wb") as stream:
                report = run([binaries[variant], *case], stdout=stream, stderr=subprocess.PIPE)
            entries.append(out)
            summaries.append(report.stderr.decode().strip())
        run(["cmp", *entries])
        assert summaries[0] == summaries[1]
        print(f"{name}: {summaries[0]}, {entries[0].stat().st_size} captured bytes", flush=True)
    for name in sorted(boundary):
        repro = subprocess.run([binaries["ubsan"], *cases[name]], stdout=subprocess.DEVNULL,
                               stderr=subprocess.PIPE, text=True)
        assert repro.returncode and "index 63 out of bounds" in repro.stderr, repro
        print(f"{name}, original FFmpeg: {repro.stderr.splitlines()[0]}", flush=True)

if __name__ == "__main__":
    main()
