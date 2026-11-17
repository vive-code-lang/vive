"""Build Surface reflection and child-first traversal for AVOptions."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_opt_equal", "ff_av_opt_next", "ff_av_opt_find", "ff_av_opt_ptr",
         "ff_av_opt_flag", "ff_av_opt_default_by_name")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_opt_lookup.h", "option_lookup_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "find.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_lookup.h", "libvive_opt_lookup.a",
                           [(source, ROOTS, (source,))])
