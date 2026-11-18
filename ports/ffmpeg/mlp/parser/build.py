"""Register the checked MLP frame parser with libavcodec."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mlp_parser", "mlp_packet", "mlp_overread")


def library(out, compiler, cc, runtime):
    source = HERE / "parser.vive"
    return archive_exports(out, compiler, runtime, cc, "mlp_parser.h", "libvive_mlp_parser.a",
                           ((source, ROOTS, (source,)),),
                           headers=(HERE / name for name in ("mlp_parser.h", "mlp_parser_adapter.h")))
