"""Build the checked Matroska EBML element parser."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_parse_element",)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_parser.h", link / "mkv_parser.h")
    source = HERE / "element.vive"
    return archive_exports(link, native, runtime, cc, "mkv_parser.h", "libvive_mkv_parser.a",
                           ((source, ("mkv_parse_maximum", *ROOTS), (source,)),))
