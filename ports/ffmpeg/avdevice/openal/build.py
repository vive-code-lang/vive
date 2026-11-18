"""Build OpenAL capture and format workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
HERE=Path(__file__).resolve().parent
NAMES=("oal_format","oal_input_open","oal_input_packet","oal_input_close")


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE/"vive_oal.h",out/"vive_oal.h")
    source=HERE/"capture.vive"
    return archive_exports(out,native,runtime,cc,"vive_oal.h","libvive_oal.a",[(source,NAMES,(source,))])
