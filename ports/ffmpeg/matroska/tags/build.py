"""Build Matroska tag key, language and UID target resolution."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_tags_targets", "mkv_tags_visit", "mkv_tags_key", "mkv_tags_suffix", "mkv_tags_language")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_tags.h", link / "mkv_tags.h")
    src = HERE / "metadata.vive"
    return archive_exports(link, native, runtime, cc, "mkv_tags.h", "libvive_mkv_tags.a",
                           ((src, ROOTS, (src,)),))
