"""Register the checked TAK frame parser with libavcodec."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("tak_parser", "tak_sync")


def library(out, compiler, cc, runtime):
    source = HERE / "parser.vive"
    return archive_exports(out, compiler, runtime, cc, "tak_parser.h", "libvive_tak_parser.a",
                           ((source, ROOTS, (source,)),),
                           headers=(HERE / name for name in ("tak_parser.h", "tak_parser_adapter.h")))
