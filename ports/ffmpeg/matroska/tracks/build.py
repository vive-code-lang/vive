"""Build the registered Matroska track reader."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_tracks_read", "mkv_tracks_und", "mkv_tracks_copy")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_tracks.h", link / "mkv_tracks.h")
    read = HERE / "read.vive"
    std = HERE.parents[3] / "core/std"
    machine = std / "native/float_to_int.vive"
    group = (read, ROOTS, (read, HERE / "shape.vive", std / "ambient_f64.vive", machine))
    return archive_exports(link, native, runtime, cc, "mkv_tracks.h", "libvive_mkv_tracks.a",
                           (group,), ("-fno-fast-math", "-frounding-math", "-ffp-contract=off"),
                           asm_modules={read: (machine,)})
