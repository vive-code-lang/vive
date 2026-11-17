"""Build the shared RIFF image, stream clock and codec GUID services."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
READ = ("riff_bitmap_read", "riff_guid_read_result", "riff_guid_codec")
WRITE = ("riff_bitmap_write", "riff_timing_stream", "riff_guid_write", "riff_guid_find")


def library(out, native, cc, runtime):
    include = out / "riff_codec"
    include.mkdir(exist_ok=True, parents=True)
    for header in HERE.glob("*.h"):
        copyfile(header, include / header.name)
    groups = []
    for name, roots in (("bitmap", (READ[0], WRITE[0])), ("guid", (*READ[1:], *WRITE[2:])),
                        ("timing", (WRITE[1],))):
        source = HERE / (name + ".vive")
        groups.append((source, roots, (source,)))
    return archive_exports(out, native, runtime, cc, "riff_codec/abi.h", "libvive_riff_codec.a", groups)
