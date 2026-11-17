from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

GROUPS = {
    'neighbors': ('vp9_neighbor_sources', 'vp9_prepare_edges'),
    'reference': ('vp9_reference_region',),
    'transforms': ('vp9_recon_transform_plane',),
    'partitions': ('vp9_recon_predict',),
}
ROOTS = tuple(root for group in GROUPS.values() for root in group)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vp9_recon.h'
    for name in (header, 'vp9_recon_host.h'):
        copyfile(HERE / name, out / name)
    groups = []
    for name, roots in GROUPS.items():
        module = HERE / (name + '.vive')
        groups.append((module, roots, (module,) if name in ('transforms', 'partitions') else ()))
    return archive_exports(out, compiler, runtime, cc, header, 'libvive_vp9_recon.a', groups)
