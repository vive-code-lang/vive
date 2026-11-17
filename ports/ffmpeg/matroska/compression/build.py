"""Build the registered Matroska content-encoding dispatcher."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
DECODE = ("mkv_compression_decode", "mkv_compression_join", "mkv_compression_zero")
ROOTS = (*DECODE, "mkv_compression_track")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_compression.h", link / "mkv_compression.h")
    src, track = HERE / "decode.vive", HERE / "track.vive"
    return archive_exports(link, native, runtime, cc, "mkv_compression.h", "libvive_mkv_compression.a",
                           ((src, DECODE, (src,)), (track, ("mkv_compression_track",), (track,))))
