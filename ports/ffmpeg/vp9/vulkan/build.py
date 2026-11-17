from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

GROUPS = {'parameters': ('vp9_vk_segments', 'vp9_vk_parameters'),
          'picture': ('vp9_vk_start', 'vp9_vk_finish')}
ROOTS = tuple(root for group in GROUPS.values() for root in group)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vp9_vk.h'
    for name in (header, 'vp9_vk_host.h'):
        copyfile(HERE / name, out / name)
    groups = []
    for name, roots in GROUPS.items():
        module = HERE / (name + '.vive')
        groups.append((module, roots, (module,) if name == 'picture' else ()))
    return archive_exports(out, compiler, runtime, cc, header, 'libvive_vp9_vulkan.a', groups)
