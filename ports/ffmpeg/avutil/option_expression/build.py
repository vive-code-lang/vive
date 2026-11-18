"""Build checked AVOption expression selection and assignment."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_opt_expr_set", "ff_opt_expr_part")


def library(out, compiler, cc, runtime):
    source = HERE / "expression.vive"
    native_fp = runtime.parent / "std/native/float_to_int.vive"
    grants = source, native_fp, runtime.parent / "std/ambient_f64.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_expression.h",
                           "libvive_opt_expression.a", [(source, (*ROOTS, "ff_opt_expr_term"), grants)],
                           flags=("-frounding-math", "-ffp-contract=off"),
                           asm_modules={source: (native_fp,)},
                           headers=(HERE / name for name in ("vive_opt_expression.h", "expression_adapter.h")))
