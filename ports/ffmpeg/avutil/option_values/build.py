"""Build AVOption media-field accessors and format-range arithmetic."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_media_set", "ff_media_get")


def library(out, compiler, cc, runtime):
    source = HERE / "typed.vive"
    native_fp = runtime.parent / "std/native/float_to_int.vive"
    grants = source, HERE / "range.vive", native_fp, runtime.parent / "std/ambient_f64.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_values.h", "libvive_opt_values.a",
                           [(source, (*ROOTS, "ff_media_in_range"), grants)],
                           flags=("-frounding-math", "-ffp-contract=off"),
                           asm_modules={source: (native_fp,)},
                           headers=(HERE / name for name in ("values_adapter.h", "vive_opt_values.h")))
