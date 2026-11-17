"""Build the public slice dispatcher and its checked pixel preparation."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_scale_entry", "sws_convert_slice", "sws_opaque_pixels", "sws_stash_rows", "sws_worker_slice")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_sws_legacy.h", "swscale_legacy.h", "swscale_legacy_worker.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    source = HERE / "dispatch.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_legacy.h", "libvive_sws_legacy.a",
                           [(source, (*ROOTS, "sws_slice_fits"), (source,))])
