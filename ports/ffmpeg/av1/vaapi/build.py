"""Build the registered AV1 VAAPI picture and slice submission."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PICTURE = ("av1_va_copy", "av1_va_cdef", "av1_va_extents", "av1_va_segments",
           "av1_va_grain_plane", "av1_va_start")
SUBMISSION = ("av1_va_open", "av1_va_close", "av1_va_end", "av1_va_slice")
ROOTS = PICTURE + SUBMISSION


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("av1_va_api.h", "av1_va_host.h"):
        copyfile(HERE / name, out / name)
    groups = [(HERE / file, roots, (HERE / file,)) for file, roots in
              (("picture.vive", PICTURE), ("submission.vive", SUBMISSION))]
    return archive_exports(out, compiler, runtime, cc, "av1_va_api.h", "libvive_av1_vaapi.a", groups)
