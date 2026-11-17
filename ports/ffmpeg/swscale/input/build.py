"""Build the checked input callbacks for FFmpeg's software scaler."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
UNPACK = ("sws_input_lane", "sws_input_palette", "sws_input_mono")
MATRIX = ("sws_input_matrix", "sws_input_packed_matrix")
FLOAT = ("sws_input_float_lane",)
ROOTS = UNPACK + MATRIX + FLOAT


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_input.h", "swscale_input_callbacks.h",
                 "swscale_input_rgb.h", "swscale_input_formats.h"):
        copyfile(HERE / name, out / name)
    ambient = runtime.parent / "std/ambient_f32.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_input.h",
                           "libvive_swscale_input.a", [(HERE / "unpack.vive", UNPACK, ()),
                                                      (HERE / "matrix.vive", MATRIX, (ambient,)),
                                                      (HERE / "float.vive", FLOAT, (ambient,))])
