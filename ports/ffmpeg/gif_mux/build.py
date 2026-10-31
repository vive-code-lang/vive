"""Build the checked GIF output packet planner and wire writer."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports

ROOTS = ('gif_mux_layout', 'gif_mux_duration', 'gif_mux_loop')

def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vive_gif_mux.h'
    shutil.copyfile(HERE / header, out / header)
    shutil.copyfile(HERE / 'output.h', out / 'vive_gif_mux_output.h')
    return archive_exports(out, compiler, runtime, cc, header, 'libvive_gif_mux.a',
                           [(HERE / 'packet.vive', ROOTS, ())], value_roots=ROOTS[:2])
