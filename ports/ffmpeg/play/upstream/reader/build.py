"""Build the registered FFplay reader and the adapters used in fftools/ffplay.c."""
from pathlib import Path

from play.upstream.archive import player_archive

HERE = Path(__file__).resolve().parent
ROOTS = ("play_reader_run",)


def library(link, compiler, cc, runtime):
    source = HERE / "reader.vive"
    loop = HERE / "loop.vive"
    grants = (source, loop, HERE / "select.vive", HERE / "packets.vive", runtime.parent / "std/ambient_f64.vive")
    # The seek-window procedure is also a standalone configure link probe.
    # Only the reader root depends on private SDL/ffplay provider symbols.
    groups = ((source, ROOTS, grants), (loop, ("play_reader_seek_bounds",), ()))
    return player_archive(HERE, link, compiler, cc, runtime, "reader", groups)
