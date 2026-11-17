"""Feature selection and horizontal hybrid-filter reductions for x86 AAC PS."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
PROFILE = ('aac_psdsp_x86_select', 'aac_psdsp_x86_filter')
MIXING = ('aac_psdsp_energy_x86', 'aac_psdsp_interpolate_x86')
ROOTS = (*PROFILE, *MIXING)


def groups():
    for name, roots in (('profile.vive', PROFILE), ('mix.vive', MIXING)):
        source = HERE / name
        yield source, roots, (HERE / 'arithmetic.vive',)


def install(out):
    for name in ('vive_psdsp_x86.h', 'aac_psdsp_x86_adapter.h'):
        copyfile(HERE / name, out / name)
