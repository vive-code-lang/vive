"""Build libavfilter's graph query and configuration workers."""
from pathlib import Path

from avutil.local_exports import archive_exports
from native_exports import publish_if_changed

HERE = Path(__file__).resolve().parent
MODULES = {
    "callbacks": ("gd_query_filter",),
    "query": ("gd_query_round",),
    "configure": ("gd_configure",),
}
ROOTS = tuple(root for group in MODULES.values() for root in group)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        publish_if_changed(out / header.name, header.read_bytes())
    access = HERE / "access.vive"
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"), access))
              for name, roots in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_graph_driver.h",
                           "libvive_graph_driver.a", groups, generated_header=True)
