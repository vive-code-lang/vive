"""Build the HLS playlist writers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = tuple("hls_write_" + name for name in ("version", "audio", "subtitle", "stream",
                                                "header", "init", "entry", "endlist"))


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    source = HERE / "writer.vive"
    return archive_exports(out, native, runtime, cc, "vive_hls_playlist.h",
                           "libvive_hls_playlist.a", [(source, ROOTS, (source,))])
