"""Build the Video4Linux capture queue and frame-ownership procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
NAMES = ("v4cap_should_copy", "v4cap_map", "v4cap_start", "v4cap_close", "v4cap_packet")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_v4cap.h", out / "vive_v4cap.h")
    module = HERE / "queue.vive"
    return archive_exports(out, native, runtime, cc, "vive_v4cap.h", "libvive_v4cap.a", [(module, NAMES, (module,))])
