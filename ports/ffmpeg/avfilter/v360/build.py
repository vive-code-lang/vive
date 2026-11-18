"""Build the registered V360 projection filter against checked Surface workers."""
from pathlib import Path

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"config": ("v360_config", "v360_order", "v360_cube_options"), "remap": ("v360_remap_row", "v360_remap_slice"),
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
        conversion = (core / "std/native/float_to_int.vive",) if module in ("unproject", "cube", "atlas") else ()
        dependencies = (HERE / "cube.vive", HERE / "unproject.vive") if module == "atlas" else ()
        if module == "config":
            dependencies = tuple(HERE / (name + ".vive") for name in ("layout", "fov", "kernel"))
        if module == "view":
            dependencies = (HERE / "kernel.vive",)
        groups.append((source, roots, (source, *math, *conversion, *dependencies)))
    return archive_exports(out, native, core / "runtime", cc, "vive_v360.h", "libvive_v360.a", groups,
                          ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
                          headers=HERE.glob("*adapter.h"), generated_header=True,
                          asm_modules={HERE / (name + ".vive"): (core / "std/native/float_to_int.vive",)
                                       for name in ("unproject", "cube", "atlas")})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, programs=("ffmpeg",), version3=False)
