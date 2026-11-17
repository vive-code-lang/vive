"""Build the ProRes alpha decoder and its signed-stride plane projection."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports


HERE = Path(__file__).resolve().parent
PIXELS = ("prores_alpha_unpack", "prores_alpha_needed", "prores_alpha_store")
GEOMETRY = {"prores_alpha_rows": ("strided_range.vive", "byte_rows_within"),
            "prores_alpha_relation": ("strided_disjoint.vive", "byte_rows_relation")}
ROOTS = (*PIXELS, *GEOMETRY)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for directory, names in ((HERE, ("prores_alpha.h", "prores_alpha_frame.h")),
                             (HERE.parents[1] / "avfilter/planes", ("vive_filter_planes.h", "vive_filter_view.h"))):
        for name in names:
            copyfile(directory / name, out / name)
    groups = [(HERE / "alpha.vive", PIXELS, ())]
    for symbol, (module, _) in GEOMETRY.items():
        groups.append((runtime.parent / "std" / module, (symbol,), ()))
    return archive_exports(out, compiler, runtime, cc, "prores_alpha.h", "libvive_prores_alpha.a",
                           groups, procedures={symbol: name for symbol, (_, name) in GEOMETRY.items()})
