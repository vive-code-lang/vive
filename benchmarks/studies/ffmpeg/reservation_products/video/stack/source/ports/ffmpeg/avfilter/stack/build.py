from pathlib import Path
import shutil
import subprocess

from avfilter.planes.build import rows_object
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {'policy.vive': ('stack_options', 'stack_formats', 'stack_timing'),
           'geometry.vive': ('stack_grid', 'stack_layout', 'stack_collisions'),
           'frame.vive': ('stack_frame', 'stack_slice', 'stack_copy')}
ROOTS = tuple(name for group in MODULES.values() for name in group) + ('stack_rows_within',)


def library(out, native, cc, runtime, cflags=()):
    include = out/'include'
    include.mkdir(parents=True, exist_ok=True)
    for name in ('vive_stack.h', 'stack_adapter.h', 'stack_frame_adapter.h', 'stack_policy_adapter.h'):
        shutil.copyfile(HERE/name, include/name)
    modules = [(HERE/source, names, (HERE/source,)) for source, names in MODULES.items()]
    library = archive_exports(out, native, runtime, cc, 'include/vive_stack.h', 'libvive_stack.a',
                              modules, flags=cflags)
    bounds = rows_object(include, native, cc, runtime, cflags, 'stack')
    subprocess.run(['ar', 'rcs', library, bounds], check=True)
    return library
