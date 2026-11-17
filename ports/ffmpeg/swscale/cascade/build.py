"""Checked public libswscale cascade and direct-converter construction."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
STAGES = ("swk_early", "swk_blend", "swk_direct", "swk_fallback")
ROOTS = ("swk_opaque", "swk_curve", *STAGES)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_cascade.h", "swscale_cascade_adapter.h"):
        copyfile(HERE / name, out / name)
    table, plan = HERE / "table.vive", HERE / "plan.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_cascade.h", "libvive_swscale_cascade.a",
                           [(HERE / "format.vive", ("swk_opaque",), ()),
                            (table, ("swk_curve",), (table,)), (plan, STAGES, (plan,table))])
