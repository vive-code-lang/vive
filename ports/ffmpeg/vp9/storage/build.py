from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

GROUPS = {
    'workspace': ('vp9_context_layout',),
    'buffers': ('vp9_release_tiles', 'vp9_activate_workspace', 'vp9_block_buffers'),
    'frames': ('vp9_acquire_frame', 'vp9_finish_decoder', 'vp9_start_decoder', 'vp9_inherit_frames'),
    'parameters': ('vp9_export_block_parameters',),
}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('vp9_storage.h', 'vp9_storage_host.h'):
        copyfile(HERE / header, out / header)
    groups = []
    for name, roots in GROUPS.items():
        module = HERE / (name + '.vive')
        groups.append((module, roots, () if name == 'workspace' else (module,)))
    return archive_exports(out, compiler, runtime, cc, 'vp9_storage.h', 'libvive_vp9_storage.a', groups)
