"""Build the registered V360 projection filter against checked Surface workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"kernel": ("v360_kernel", "v360_interpolation"), "remap": ("v360_remap_row", "v360_remap_slice"),
          "project": ("v360_project",), "unproject": ("v360_unproject",),
          "cube": ("v360_cube_project", "v360_cube_unproject"),
          "atlas": ("v360_atlas_project", "v360_atlas_unproject"),
          "view": ("v360_rotation", "v360_map_plane")}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTER = "--enable-filter=v360"
OPTIONS = (FILTER, "--enable-filter=scale,format,vflip,sendcmd", "--enable-demuxer=rawvideo",
           "--enable-decoder=rawvideo", "--enable-encoder=rawvideo", "--enable-muxer=rawvideo,framecrc")


def build_library(out, core, native, cc, flags, local):
    groups = []
    for module, roots in GROUPS.items():
        source = HERE / (module + ".vive")
        math = (core / "std/ambient_f32.vive", core / "std/ambient_f64.vive") if module != "remap" else ()
        conversion = (core / "std/native/float_to_int.vive",) if module == "unproject" else ()
        dependencies = (HERE / "cube.vive", HERE / "unproject.vive") if module == "atlas" else ()
        groups.append((source, roots, (source, *math, *conversion, *dependencies)))
    return filter_library(HERE, out, native, cc, core / "runtime", groups, ("v360.h", "adapter.h"), flags,
                          asm_modules={HERE / "unproject.vive": (core / "std/native/float_to_int.vive",)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, programs=("ffmpeg",), version3=False)
