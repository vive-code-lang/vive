"""Build public lagged Fibonacci generation and seeded Gaussian sampling."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("lfg_seed", "lfg_seed_bytes", "lfg_draw", "lfg_gaussian")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_lfg.h", link / "vive_lfg.h")
    copyfile(HERE.parent / "overlap_view.h", link / "overlap_view.h")
    gaussian = HERE / "gaussian.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_lfg.h", "libvive_lfg.a",
                           [(HERE / "lfg.vive", ROOTS[:3], ()),
                            (gaussian, ROOTS[3:], (gaussian, runtime.parent / "std/ambient_f64.vive"))],
                           ("-fno-math-errno",))
