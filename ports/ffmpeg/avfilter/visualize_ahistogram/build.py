"""Build FFmpeg's registered planar audio histogram with checked Surface workers."""
from pathlib import Path
from shutil import copyfile

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FLOW = HERE.parent / "audio_visualization"
GROUPS = {"flow": ("ahistogram_activate", "ahistogram_formats"),
          "frame": ("ahist_input", "ahist_output", "ahist_frame", "ahist_uninit"),
          "histogram": ("ahist_add", "ahist_max"), "raster": ("ahist_paint",)}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTER = "--enable-filter=ahistogram"
OPTIONS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asetpts,format",
           "--enable-demuxer=pcm_f32le", "--enable-decoder=pcm_f32le", "--enable-encoder=rawvideo",
           "--enable-muxer=rawvideo,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    include = out / "vive_visualize_ahistogram"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("picture_flow_api.h", "picture_flow.h", "picture_plane.h"):
        copyfile(FLOW / name, include / name)
    std = core / "std"
    cast = std / "native/float_to_int.vive"
    family = FLOW / "flow.vive"
    groups = [(HERE / f"{module}.vive", roots, (HERE / f"{module}.vive", HERE / "raster.vive",
               family, std / "ambient_f32.vive", std / "ambient_f64.vive", cast)) for module, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("visualize_ahistogram.h", "adapter.h"), ("-fno-fast-math", *flags),
                          asm_modules={HERE / "raster.vive": (cast,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, feature="ahistogram", version3=False, programs=("ffmpeg",))
