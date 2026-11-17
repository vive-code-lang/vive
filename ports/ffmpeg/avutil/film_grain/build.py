"""Build the FFmpeg film-grain parameter selection and native defaults."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("film_grain_select", "film_grain_defaults")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_film_grain.h", "film_grain_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "select.vive"
    return archive_exports(out, native, runtime, cc, "vive_film_grain.h", "libvive_film_grain.a",
                           [(source, ROOTS, (source,))])
