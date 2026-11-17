"""Build four registered CBS metadata filter operations."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FILTERS = ("vp9", "mpeg2", "av1", "apv")


def roots(codec):
    name = codec + "_metadata"
    return (name, name + "_invalid") if codec == "mpeg2" else (name,)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = []
    for codec in FILTERS:
        source = HERE / (codec + ".vive")
        groups.append((source, roots(codec), (source,)))
    return archive_exports(out, native, runtime, cc, "vive_codec_metadata.h",
                           "libvive_codec_metadata.a", groups)
