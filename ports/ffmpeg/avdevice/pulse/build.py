"""Build PulseAudio fragment assembly, playback and output clock workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
HERE=Path(__file__).resolve().parent
MODULES={"input":("pulse_fragment","pulse_capture_packet"),"output":("pulse_play_packet","pulse_play_frame","pulse_play_time")}


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE/"vive_pulse.h",out/"vive_pulse.h")
    groups=[(HERE/(key+".vive"),names,(HERE/(key+".vive"),)) for key,names in MODULES.items()]
    return archive_exports(out,native,runtime,cc,"vive_pulse.h","libvive_pulse.a",groups)
