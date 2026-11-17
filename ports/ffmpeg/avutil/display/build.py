"""Build the libavutil display matrix workers with the host math library."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("display_rotation_get", "display_rotation_set", "display_matrix_flip")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_display.h", "display_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "matrix.vive"
    native_cast = runtime.parent / "std/native/float_to_int.vive"
    return archive_exports(out, native, runtime, cc, "vive_display.h", "libvive_display.a",
                           [(source, ROOTS, (source, runtime.parent / "std/ambient_f64.vive", native_cast))],
                           asm_modules={source: (native_cast,)})
