"""Build libswscale's portable, unscaled conversion resolver."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_choose_unscaled",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_sws_selection.h", "swscale_selection.h", "swscale_routes.h", "swscale_endian.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "policy.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_selection.h", "libvive_sws_selection.a",
                           [(source, (*ROOTS, "sws_copy_shape"), (source,))])
