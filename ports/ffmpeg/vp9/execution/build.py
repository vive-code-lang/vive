from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

GROUPS = {
    'contexts': ('vp9_tile_contexts', 'vp9_prediction_border', 'vp9_clear_filter_mask',
                 'vp9_parallel_probabilities', 'vp9_accumulate_tile'),
    'picture': ('vp9_decode_picture',),
    'tiles': ('vp9_serial_tiles', 'vp9_tile_packets', 'vp9_slice_column', 'vp9_filter_worker'),
}
ROOTS = tuple(root for group in GROUPS.values() for root in group)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vp9_execution.h'
    for name in (header, 'vp9_tiles_host.h', 'vp9_picture_host.h'):
        copyfile(HERE / name, out / name)
    groups = []
    for name, roots in GROUPS.items():
        module = HERE / (name + '.vive')
        groups.append((module, roots, () if name == 'contexts' else (module,)))
    return archive_exports(out, compiler, runtime, cc, header, 'libvive_vp9_execution.a', groups)
