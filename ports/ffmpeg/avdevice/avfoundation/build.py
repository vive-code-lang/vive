"""Build the AVFoundation audio/video packet reader."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
NAMES=("avf_interleave","avf_packet")


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE / "vive_avf_packet.h",out / "vive_avf_packet.h")
    source=HERE / "packet.vive"
    return archive_exports(out,native,runtime,cc,"vive_avf_packet.h","libvive_avf_packet.a",[(source,NAMES,(source,))])
