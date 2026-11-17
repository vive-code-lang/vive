"""Build FFmpeg's AES counter-mode streaming and IV operations."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ctr_set", "ctr_increment", "ctr_stream", "ctr_context_block")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_aesctr.h", link / "vive_aesctr.h")
    copyfile(HERE.parent / "overlap_view.h", link / "overlap_view.h")
    src = HERE / "ctr.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_aesctr.h", "libvive_aesctr.a",
                           [(src, ROOTS, (src,))])
