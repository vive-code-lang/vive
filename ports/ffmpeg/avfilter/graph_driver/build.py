"""Build the graph configuration driver and its format negotiation helpers."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("gd_configure",)


def library(out, native, cc, runtime):
    grants = tuple(HERE / (name + ".vive") for name in ("configure", "query", "access", "callbacks"))
    headers = (HERE / "graph_driver_adapter.h", HERE / "graph_driver_host.h")
    return archive_exports(out, native, runtime, cc, "vive_graph_driver.h", "libvive_graph_driver.a",
                           [(grants[0], ROOTS, grants)], headers=headers, generated_header=True)
