"""Build the libavutil string, path and formatting workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_av_strlcopy", "ff_av_path_part", "ff_av_path_capacity", "ff_av_path_join",
         "ff_av_format_append", "ff_av_format_new", "ff_av_replace")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_string_storage.h", "string_storage_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "overlap_view.h", out / "vive_storage_overlap.h")
    source = HERE / "storage.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_string_storage.h", "libvive_avstorage.a",
                           [(source, ROOTS, (source,))])
