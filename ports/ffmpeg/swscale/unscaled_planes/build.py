"""Build the scaler's shared plane transfers and unscaled grayscale conversion."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_plane_copy", "sws_plane_fill", "sws_gray_float_plane")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_sws_unscaled_planes.h", "swscale_plane_transfer.h", "swscale_gray_transfer.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(HERE.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    copyfile(HERE.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    source = HERE / "planes.vive"
    convert = runtime.parent / "std/native/float_to_int.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_unscaled_planes.h",
                           "libvive_sws_unscaled_planes.a", [(source, ROOTS, (source, convert))],
                           ("-fno-fast-math", "-fno-math-errno"), asm_modules={source: (convert,)})
