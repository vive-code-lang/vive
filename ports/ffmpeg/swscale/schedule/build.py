"""Build the resumable horizontal/vertical filter scheduler."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_schedule", "sws_fill_alpha")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_sws_schedule.h", "swscale_schedule.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    source = HERE / "rows.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_schedule.h", "libvive_sws_schedule.a",
                           [(source, ROOTS, (source,))])
