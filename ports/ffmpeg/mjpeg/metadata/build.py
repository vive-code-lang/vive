"""Checked APP/COM marker interpretation in FFmpeg's registered MJPEG decoder."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
MARKERS = ("mjpeg_meta_avid", "mjpeg_meta_app", "mjpeg_meta_comment")
ROOTS = (*MARKERS, "mjpeg_meta_copy")


def library(link, compiler, cc, runtime):
    link.mkdir(exist_ok=True, parents=True)
    for name in ("jpeg_meta_vive.h", "jpeg_avid_adapter.h", "jpeg_meta_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    with (link / "jpeg_meta_events.h").open("w") as out:
        out.write("enum ViveJPEGEvent {\n")
        for name, _, values in checked_tables(compiler, HERE / "events.vive"):
            key, = values
            out.write(f"    {name.upper()} = {key},\n")
        out.write("};\n")
    markers = HERE / "markers.vive"
    groups = ((markers, MARKERS, (markers,)), (HERE / "text.vive", ("mjpeg_meta_copy",), ()))
    return archive_exports(link, compiler, runtime, cc, "jpeg_meta_vive.h", "libvive_mjpeg_metadata.a", groups)
