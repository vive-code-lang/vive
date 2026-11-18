"""Build checked frame-layout and bit-reservoir workers shared by WMA Pro and XMA."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {"frames": ("wmapro_tiles", "wmapro_fragment")}


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("wmapro*.h"):
        copyfile(header,out/header.name)
    return archive_exports(out,compiler,runtime,cc,"wmapro.h","libvive_wma_pro.a",
        [(HERE/(module+".vive"),names,()) for module,names in MODULES.items()])
