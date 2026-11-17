"""Build AVOption table initialization."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_av_opt_defaults", "ff_av_opt_is_default", "ff_opt_value_bytes")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_opt_defaults.h", "defaults_adapter.h", "compare_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "defaults.vive"
    projection = HERE / "projection.vive"
    compare = HERE / "compare.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_defaults.h", "libvive_opt_defaults.a",
                           [(source, ("ff_opt_default_selected", "ff_av_opt_defaults"), (source, projection)),
                            (compare, ROOTS[1:], (compare, projection, runtime.parent / "std/ambient_f32.vive"))])
