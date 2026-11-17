"""Register the checked TAK frame parser with libavcodec."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("tak_parser", "tak_sync")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("tak_parser.h", "tak_parser_adapter.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "parser.vive"
    return archive_exports(out, compiler, runtime, cc, "tak_parser.h", "libvive_tak_parser.a",
                           ((source, ROOTS, (source,)),))
