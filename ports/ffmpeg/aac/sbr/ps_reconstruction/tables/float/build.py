"""Floating-point Parametric Stereo coefficient generation."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
HEADER = 'vive_aac_ps_tables_float.h'
ROOTS = ('aac_ps_tables_float',)


def groups():
    source = HERE / 'tables.vive'
    yield source, ROOTS, (source,)


def install(out):
    for name in (HEADER, 'psr_tables_float_adapter.h'):
        copyfile(HERE / name, out / name)
