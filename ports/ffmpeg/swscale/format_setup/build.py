"""Normalize public scaler formats and construct the connected XYZ/RGB tables."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("swt_curves","swt_matrix","swt_jpeg","swt_prepare","swt_install")


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for name in ("vive_swscale_format_setup.h","swscale_format_setup_adapter.h"):
        copyfile(HERE/name,out/name)
    curves,prepare=HERE/"curves.vive",HERE/"prepare.vive"
    return archive_exports(out,native,runtime,cc,"vive_swscale_format_setup.h","libvive_swscale_format_setup.a",
                           [(curves,ROOTS[:2],(curves,)),(prepare,ROOTS[2:],(prepare,))])
