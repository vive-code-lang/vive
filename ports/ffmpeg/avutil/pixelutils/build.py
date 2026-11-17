"""Build constant-width sums of absolute pixel differences."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sad_variant", "sad_two", "sad_four", "sad_eight", "sad_sixteen", "sad_thirtytwo")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_pixelutils.h", link / "vive_pixelutils.h")
    return archive_exports(link, compiler, runtime, cc, "vive_pixelutils.h", "libvive_pixelutils.a",
                           [(HERE / "sad.vive", ROOTS, ())])
