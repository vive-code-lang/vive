"""Build ALSA capture, playback, uncoded frame and timestamp callbacks."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
MODULES={"capture":("alsa_period","alsa_capture_open","alsa_capture_packet"),
         "playback":("alsa_output_open","alsa_output_packet","alsa_output_frame","alsa_output_timestamp")}


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE/"vive_alsa_pcm.h",out/"vive_alsa_pcm.h")
    groups=[(HERE/(name+".vive"),roots,(HERE/(name+".vive"),)) for name,roots in MODULES.items()]
    return archive_exports(out,native,runtime,cc,"vive_alsa_pcm.h","libvive_alsa_pcm.a",groups)
