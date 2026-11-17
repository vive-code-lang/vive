"""Build codec iteration, one-time registration and encoder/decoder lookup."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("cset_equal", "cset_initialize", "cset_next", "cset_find")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_selection.h", link / "vive_codec_selection.h")
    source = HERE / "registry.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codec_selection.h", "libvive_codec_selection.a",
                           [(source, ROOTS, (source,))])
