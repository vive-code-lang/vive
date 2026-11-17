"""Build the Windows SDK picture projection and AV1 hardware submission."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PICTURE = ("av1_dx_picture",)
SUBMISSION = tuple("av1_windows_" + part for part in
                   ("start", "slice", "payload", "submit", "finish", "init", "close"))
ROOTS = PICTURE + SUBMISSION


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    sources = ((HERE / "picture.vive", PICTURE), (HERE / "submission.vive", SUBMISSION))
    return archive_exports(out, compiler, runtime, cc, "av1_windows.h", "libvive_av1_windows.a",
                           [(source, roots, (source,)) for source, roots in sources])
