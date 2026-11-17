"""Build the public swscale color-primary and matrix workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MATRIX = ("swm_mul", "swm_invert", "swm_apply")
ROOTS = (*MATRIX, "swm_basis", "swm_superset")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_sws_matrix.h", "swscale_matrix.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    matrix, xy = HERE / "matrix.vive", HERE / "chromaticity.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_matrix.h", "libvive_sws_matrix.a",
                           [(matrix, MATRIX, (matrix,)), (xy, ("swm_superset",), (xy,)),
                            (HERE / "primaries.vive", ("swm_basis",), (matrix, xy))])
