from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports

MODULES = {
    "format": ("format", "geometry", "queue_full", "config_payload", "key", "sdk_format", "signal", "dimensions"),
    "capability": ("probe",),
    "sequence": ("sequence",),
    "packet": ("send", "display"),
    "output": ("frame_flags", "field_pts", "receive"),
    "lifecycle": ("open", "flush_session", "close"),
}
ROOTS = tuple("cuvid_" + name for group in MODULES.values() for name in group)
CODECS = ("av1", "h264", "hevc", "mjpeg", "mpeg1", "mpeg2", "mpeg4", "vc1", "vp8", "vp9")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_cuvid.h"
    copyfile(HERE / header, out / header)
    for path in HERE.glob("*_host.h"):
        copyfile(path, out / ("cuvid_" + path.name))
    groups = []
    for module, names in MODULES.items():
        source = HERE / (module + ".vive")
        groups.append((source, tuple("cuvid_" + n for n in names), () if module == "format" else (source,)))
    return archive_exports(out, compiler, runtime, cc, header, "libvive_cuvid.a", groups)
