"""Build Matroska track subtitle roles and BlockAdditionMapping readers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_subtitle_classify", "mkv_mapping_read")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_track_metadata.h", link / "mkv_track_metadata.h")
    maps = HERE / "mappings.vive"
    groups = ((HERE / "subtitles.vive", ROOTS[:1], ()), (maps, ROOTS[1:], (maps,)))
    return archive_exports(link, native, runtime, cc, "mkv_track_metadata.h", "libvive_mkv_track_meta.a", groups)
