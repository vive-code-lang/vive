"""Install the common checked FIR stream interface."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent


def install_headers(out):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_fir_stream.h", "vive_fir_adapter.h"):
        shutil.copyfile(HERE / name, out / name)
    shutil.copyfile(HERE.parents[1] / "avutil/bessel/bessel_vive.h", out / "bessel_vive.h")
