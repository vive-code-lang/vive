"""Build Matroska's registered FLAC private-data reader."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_flac_read", "mkv_flac_mask")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_flac_private.h", link / "mkv_flac_private.h")
    src = HERE / "metadata.vive"
    return archive_exports(link, native, runtime, cc, "mkv_flac_private.h", "libvive_mkv_flac_private.a",
                           ((src, ROOTS, (src, HERE.parents[1] / "flac/streaminfo.vive",
                                          HERE.parents[1] / "avutil/channel_layout/names.vive")),))
