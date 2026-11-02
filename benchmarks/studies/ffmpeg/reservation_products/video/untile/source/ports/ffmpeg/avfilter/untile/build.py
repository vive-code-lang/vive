from pathlib import Path
from shutil import copyfile
import subprocess

from avfilter.planes.build import rows_object
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
EXPORTS = ('untile_grid', 'untile_dimensions', 'untile_window', 'untile_emit')
ROOTS = (*EXPORTS, 'untile_rows_within')


def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    for name in ('vive_untile.h', 'untile_adapter.h'):
        copyfile(HERE / name, inc / name)
    source = HERE / 'untile.vive'
    lib = archive_exports(out, native, runtime, cc, 'include/vive_untile.h', 'libvive_untile.a',
                          [(source, EXPORTS, (source,))])
    bounds = rows_object(inc, native, cc, runtime, (), 'untile')
    subprocess.run(['ar', 'rcs', lib, bounds], check=True)
    return lib
