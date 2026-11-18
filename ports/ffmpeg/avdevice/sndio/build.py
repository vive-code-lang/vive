"""Build sndio negotiation, capture and playback workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
MODULES={"driver":("sndio_block","sndio_open","sndio_close","sndio_advance"),
         "capture":("sndio_input_open","sndio_input_packet","sndio_input_close"),
         "playback":("sndio_output_open","sndio_output_packet","sndio_output_close")}


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE/"vive_sndio.h",out/"vive_sndio.h")
    groups=[(HERE/(key+".vive"),names,(HERE/(key+".vive"),)) for key,names in MODULES.items()]
    return archive_exports(out,native,runtime,cc,"vive_sndio.h","libvive_sndio.a",groups)
