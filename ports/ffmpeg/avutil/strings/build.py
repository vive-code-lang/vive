"""Build the string search, comparison and extended UTF-8 providers for libavutil."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {"search": ("ff_av_prefix", "ff_av_compare", "ff_av_search", "ff_av_match_name",
                     "ff_av_match_list"), "utf8": ("ff_utf8_scalar",)}
ROOTS = tuple(name for values in GROUPS.values() for name in values)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_avstrings.h", "strings_adapter.h"):
        copyfile(HERE / name, out / name)
    groups = [(HERE / (module + ".vive"), names, ()) for module, names in GROUPS.items()]
    return archive_exports(out, compiler, runtime, cc, "vive_avstrings.h", "libvive_avstrings.a", groups)
