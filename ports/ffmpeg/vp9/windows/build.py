from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

GROUPS = {'picture': ('vp9_dxva_picture', 'vp9_dxva_segments'), 'references': ('vp9_dxva_references',),
          'packet': ('vp9_dxva_slice', 'vp9_dxva_payload', 'vp9_d3d12_profile'), 'submit': ('vp9_dxva_submit',)}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('vp9_windows.h', 'vp9_windows_submit.h', 'vp9_dxva_host.h', 'vp9_d3d12_host.h'):
        copyfile(HERE / header, out / header)
    groups = []
    for name, roots in GROUPS.items():
        module = HERE / (name + '.vive')
        groups.append((module, roots, (module,) if name in ('references', 'submit') else ()))
    return archive_exports(out, compiler, runtime, cc, 'vp9_windows.h', 'libvive_vp9_windows.a', groups,
                           procedures={'vp9_dxva_payload': 'dxva_write_bitstream'})
