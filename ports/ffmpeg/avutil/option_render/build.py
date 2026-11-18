"""Build the AVOption string rendering and public getter roots."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FORMAT = ("ff_render_bool", "ff_render_duration", "ff_render_hex")
GET = ("ff_render_element", "ff_render_get")
ROOTS = (*FORMAT, *GET)


def library(out, compiler, cc, runtime):
    render = HERE / "render.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_render.h", "libvive_opt_render.a",
                           [(HERE / "format.vive", FORMAT, ()), (render, GET, (render,))],
                           headers=(HERE / name for name in ("vive_opt_render.h", "opt_render_adapter.h")))
