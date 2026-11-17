"""Build the checked scaler startup policy."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = tuple("sws_start_" + name for name in ("horizontal", "range", "portable", "platform"))


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_sws_startup.h", "swscale_startup.h"):
        copyfile(HERE / name, out / name)
    src = HERE / "startup.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_startup.h", "libvive_sws_startup.a",
                           [(src, ROOTS, (src,))])
