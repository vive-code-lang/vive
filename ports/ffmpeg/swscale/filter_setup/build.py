"""Install checked standard-axis construction for public scaler contexts."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("swz_layout","swz_pair","swz_workspace")


def library(out, native, cc, runtime):
    out.mkdir(parents=True,exist_ok=True)
    for name in ("vive_swscale_setup.h","swscale_setup_adapter.h"):
        copyfile(HERE / name,out / name)
    source=HERE / "axes.vive"
    return archive_exports(out,native,runtime,cc,"vive_swscale_setup.h","libvive_swscale_setup.a",
                           [(source,ROOTS,(source,))])
