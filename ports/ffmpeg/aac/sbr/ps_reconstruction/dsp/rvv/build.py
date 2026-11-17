"""RISC-V PS feature selection and vector-length-sensitive floating-point kernels."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ROOTS = ('aac_psdsp_rvv_select', 'aac_psdsp_rvv_energy', 'aac_psdsp_filter_rvv',
         'aac_psdsp_rvv_interpolate')


def groups():
    module = HERE / 'profile.vive'
    yield module, ROOTS, (module, HERE.parent / 'samples_float.vive')


def install(out):
    for name in ('vive_aac_psdsp_rvv.h', 'aac_psdsp_rvv_adapter.h'):
        copyfile(HERE / name, out / name)
