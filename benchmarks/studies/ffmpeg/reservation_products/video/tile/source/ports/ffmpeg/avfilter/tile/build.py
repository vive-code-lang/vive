from pathlib import Path
from shutil import copyfile
import subprocess

from avfilter.planes.build import rows_object

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GEOMETRY = ('tile_options', 'tile_axis', 'tile_position')
FRAMES = ('tile_accept', 'tile_finish', 'tile_close')
ROOTS = (*GEOMETRY, *FRAMES, 'tile_access', 'tile_rows_within')


def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    for name in ('vive_tile.h', 'tile_adapter.h'):
        copyfile(HERE / name, inc / name)
    frame = HERE / 'frame.vive'
    access = HERE / 'access.vive'
    lib = archive_exports(out, native, runtime, cc, 'include/vive_tile.h', 'libvive_tile.a',
                          [(HERE / 'tile.vive', GEOMETRY, ()), (frame, FRAMES, (frame,)),
                           (access, ('tile_access',), (access,))])
    bounds = rows_object(inc, native, cc, runtime, (), 'tile')
    subprocess.run(['ar', 'rcs', lib, bounds], check=True)
    return lib
