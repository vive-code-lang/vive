"""Build the FFmpeg array-option and storage roots."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_arr_object_free", "ff_arr_object_copy", "ff_arr_from_text", "ff_arr_to_text",
         "ff_arr_size", "ff_arr_get", "ff_arr_set")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_opt_arrays.h", out / "vive_opt_arrays.h")
    for name in ("storage", "numbers", "text"):
        copyfile(HERE / (name + "_adapter.h"), out / ("opt_arrays_" + name + ".h"))
    arrays = HERE / "arrays.vive"
    std = runtime.parent / "std"
    casts = std / "native/float_to_int.vive"
    grants = (arrays, HERE / "numbers.vive", std / "ambient_f32.vive", std / "ambient_f64.vive", casts)
    return archive_exports(out, compiler, runtime, cc, "vive_opt_arrays.h", "libvive_opt_arrays.a",
                           [(arrays, ("ff_arr_pod", *ROOTS), grants)],
                           flags=("-frounding-math", "-ffp-contract=off"), asm_modules={arrays: (casts,)})
