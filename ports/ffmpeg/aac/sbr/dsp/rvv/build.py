"""Checked RISC-V vector SBR selection, prediction, noise and reductions."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
HIGHBAND = ('aac_sbrdsp_rvv_select', 'aac_sbrdsp_rvv_gen', 'aac_sbrdsp_rvv_noise')
REDUCTIONS = ('aac_sbrdsp_rvv_sum', 'aac_sbrdsp_rvv_corr')
ROOTS = (*HIGHBAND, *REDUCTIONS)
ASM_MODULES = {HERE / name: (HERE / name,) for name in ('highband.vive', 'reductions.vive')}


def groups():
    for name, roots in (('highband.vive', HIGHBAND), ('reductions.vive', REDUCTIONS)):
        source = HERE / name
        yield source, roots, (source,)


def install(out):
    for name in ('aac_sbrdsp_rvv.h', 'aac_sbrdsp_rvv_adapter.h', 'vive_aac_sbrdsp_rvv.h'):
        copyfile(HERE / name, out / name)
