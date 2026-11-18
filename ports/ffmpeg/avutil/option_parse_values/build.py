"""Build option-string dispatch and typed media parsers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_optparse_assign", "ff_optparse_set")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("parse_values_adapter.h", "vive_opt_parse_values.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "fields.vive"
    native_fp = runtime.parent / "std/native/float_to_int.vive"
    grants = source, HERE.parent / "option_values/range.vive", native_fp, runtime.parent / "std/ambient_f64.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_parse_values.h", "libvive_opt_parse_values.a",
                           [(source, (*ROOTS, "ff_optparse_keyword"), grants)],
                           flags=("-frounding-math", "-ffp-contract=off"),
                           asm_modules={source: (native_fp,)})
