"""Build FFplay display geometry, texture selection and pixel upload."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
PROCS=('ffplay_display_rect', 'ffplay_display_default_size', 'ffplay_display_fill', 'ffplay_display_format', 'ffplay_display_allocate', 'ffplay_display_upload')

def library(link, compiler, cc, runtime):
    link.mkdir(parents=True,exist_ok=True)
    source=HERE/'display.vive'
    header='vive_ffplay_display.h'
    shutil.copyfile(HERE/header,link/header)
    shutil.copyfile(HERE/'bridge.h',link/'ffplay_display_bridge.h')
    return archive_exports(link,compiler,runtime,cc,header,'libvive_ffplay_display.a',
                           [(source,PROCS,(source,))])
