"""Build incremental registered MJPEG and JPEG-LS packet framing."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("jpeg_parser_parse",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("jpeg_parser.h", "mjpeg_parser_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    source = HERE / "stream.vive"
    return archive_exports(link, compiler, runtime, cc, "jpeg_parser.h", "libvive_mjpeg_parser.a",
                           ((source, ("jpeg_parser_boundary", *ROOTS), (source,)),))
