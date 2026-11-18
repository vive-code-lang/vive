"""Build the checked public libavutil color-space and transfer functions."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .catalog import header

HERE = Path(__file__).resolve().parent
COLOR = ("csp_luma_row", "csp_primary_row", "csp_gamma", "csp_match")
CURVES = ("csp_transfer_kind", "csp_curve")
ROOTS = (*COLOR, *CURVES, "csp_eotf")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("vive_csp.h", "vive_transfer.h"):
        copyfile(HERE / name, link / name)
    (link / "csp_catalog.h").write_text(header(compiler, HERE / "tables.vive"))
    transfer, eotf = HERE / "transfer.vive", HERE / "eotf.vive"
    ambient = (HERE / "hlg.vive", runtime.parent / "std/ambient_f64.vive")
    groups = [(HERE / "primaries.vive", COLOR, ()), (transfer, CURVES, (transfer, *ambient)),
              (eotf, ("csp_eotf",), (transfer, eotf, *ambient))]
    return archive_exports(link, compiler, runtime, cc, "vive_csp.h", "libvive_csp.a", groups,
                           ("-fno-math-errno",))
