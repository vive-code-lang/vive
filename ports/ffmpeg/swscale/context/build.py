"""Install checked legacy scaling-context policy in the public FFmpeg library."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {"cache": ("swc_construct", "swc_open"), "init": ("swc_init", "swc_preflight"), "dispose": ("swc_dispose",),
          "matrix": ("swc_equal_table", "swc_matrix"), "colors": ("swc_details", "swc_set_colors")}
SINGLE = ("swc_single",)
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_context.h", "swscale_context_adapter.h", "swscale_colorspace_adapter.h",
                 "swscale_dispose_adapter.h", "vive_swscale_single.h", "swscale_single_context.h"):
        copyfile(HERE / name, out / name)
    groups = []
    for name, roots in (*GROUPS.items(), ("single", SINGLE)):
        source = HERE / (name + ".vive")
        groups.append((source, roots, (source,)))
    return archive_exports(out, native, runtime, cc, "vive_swscale_context.h", "libvive_swscale_context.a", groups)
