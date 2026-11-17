"""Build ALSA driver negotiation, channel permutation, and hint discovery."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
HERE=Path(__file__).resolve().parent
MODULES={"pcm":("ald_frame_size","ald_open","ald_close","ald_recover","ald_reserve","ald_reorder"),
         "list":("ald_description","ald_list")}


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE/"vive_ald.h",out/"vive_ald.h")
    groups=[(HERE/(n+".vive"),roots,(HERE/(n+".vive"),)) for n,roots in MODULES.items()]
    return archive_exports(out,native,runtime,cc,"vive_ald.h","libvive_ald.a",groups)
