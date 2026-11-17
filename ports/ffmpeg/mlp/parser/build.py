"""Register the checked MLP frame parser with libavcodec."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mlp_parser", "mlp_packet", "mlp_overread")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("mlp_parser.h", "mlp_parser_adapter.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "parser.vive"
    return archive_exports(out, compiler, runtime, cc, "mlp_parser.h", "libvive_mlp_parser.a",
                           ((source, ROOTS, (source,)),))
