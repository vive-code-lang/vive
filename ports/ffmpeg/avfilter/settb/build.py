"""Build the checked clock callbacks for FFmpeg's settb and asettb filters."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    include = out / "include"
    include.mkdir(exist_ok=True)
    for name in ("vive_settb.h", "settb_adapter.h"):
        shutil.copyfile(HERE / name, include / name)
    source = HERE / "clock.vive"
    roots = ("settb_config", "settb_pts", "settb_activate")
    return archive_exports(out, native, runtime, cc, "include/vive_settb.h", "libvive_settb.a",
                           [(source, roots, (source,))])
