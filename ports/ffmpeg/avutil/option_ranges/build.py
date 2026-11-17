"""Build AVOption range discovery and teardown."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_av_opt_ranges_default", "ff_av_opt_ranges_query", "ff_av_opt_ranges_free")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_opt_ranges.h", "option_ranges_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "ranges.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_ranges.h", "libvive_opt_ranges.a",
                           [(source, ("ff_opt_range_bounds", *ROOTS), (source,))])
