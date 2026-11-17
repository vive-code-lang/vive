"""Build numeric AVOption storage and conversions."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_number_as_ratio", "ff_number_read", "ff_number_write", "ff_number_set", "ff_number_get")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_opt_number.h", "number_adapter.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "number.vive"
    std = runtime.parent / "std"
    grants = (source, std / "ambient_f32.vive", std / "ambient_f64.vive", std / "native/float_to_int.vive")
    return archive_exports(out, compiler, runtime, cc, "vive_opt_number.h", "libvive_opt_number.a",
                           [(source, ("ff_number_signed32", *ROOTS), grants)],
                           flags=("-fno-math-errno",),
                           asm_modules={source: (source, std / "native/float_to_int.vive")})
