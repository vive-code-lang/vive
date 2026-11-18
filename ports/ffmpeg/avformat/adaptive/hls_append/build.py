"""Build the HLS append and filename procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hls_append_filename", "hls_append_relative", "hls_append_parse")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    source = HERE / "append.vive"
    return archive_exports(out, native, runtime, cc, "vive_hls_append.h",
                           "libvive_hls_append.a", [(source, ROOTS, (source,))])
