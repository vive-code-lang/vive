"""Build the checked FFplay decoder, timestamp and drain protocol."""
import shutil
from pathlib import Path
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
PROCS=('ffplay_decoder_init','ffplay_decoder_destroy','ffplay_decoder_abort','ffplay_decoder_start',
       'ffplay_decoder_frame')
# The configure link probe has no FFplay process to provide codec and SDL handles.
PROBE='ffplay_decoder_video_pts'

def library(link,compiler,cc,runtime):
    link.mkdir(parents=True,exist_ok=True)
    source=HERE/'decode.vive'
    header='vive_ffplay_decoder.h'
    shutil.copyfile(HERE/header,link/header)
    shutil.copyfile(HERE/'bridge.h',link/'ffplay_decoder_bridge.h')
    return archive_exports(link,compiler,runtime,cc,header,'libvive_ffplay_decoder.a',
                           [(source,(*PROCS,PROBE),(source,))])
