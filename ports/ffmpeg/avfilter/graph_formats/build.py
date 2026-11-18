"""Build the common libavfilter graph negotiation workers."""
from pathlib import Path

from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
ROOTS = ("graph_formats_connect", "graph_formats_default")


def library(out, native, cc, runtime, flags=()):
    source = HERE / "negotiation.vive"
    return filter_library(HERE, out, native, cc, runtime, [(source, ROOTS, (source,))],
                          ("graph_formats.h", "graph_formats_adapter.h"), flags)
