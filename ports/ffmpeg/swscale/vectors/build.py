"""Build the native FFmpeg bindings for Surface's public resampling vectors."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MATH = ("swv_allocation", "swv_gaussian_size", "swv_fill", "swv_scale", "swv_normalize",
        "swv_gaussian", "swv_overlay", "swv_without_nan", "swv_plot")
ROOTS = (*MATH, "swv_default")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_vectors.h", "swscale_vectors_adapter.h"):
        copyfile(HERE / name, out / name)
    math = HERE / "math.vive"
    default = HERE / "default.vive"
    conversion = runtime.parent / "std/native/float_to_int.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_vectors.h", "libvive_swscale_vectors.a",
                           [(math, MATH, (math,conversion)), (default, ("swv_default",), (default,math,conversion))],
                           flags=("-ffp-contract=off",), asm_modules={math: (conversion,), default: (conversion,)})
