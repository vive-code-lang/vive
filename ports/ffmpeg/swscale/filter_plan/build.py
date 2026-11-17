"""Build Surface's axis filter constructor for the public swscale dispatcher."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
AXIS = ("swf_shape", "swf_raw", "swf_expand")
REDUCE = ("swf_trim", "swf_aligned", "swf_finish")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_filter.h", "swscale_filter_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, native, runtime, cc, "vive_swscale_filter.h", "libvive_swscale_filter.a",
                           [(HERE / "axis.vive", AXIS, (HERE / "kernel.vive",)),
                            (HERE / "reduce.vive", REDUCE, ())], flags=("-ffp-contract=off",))
