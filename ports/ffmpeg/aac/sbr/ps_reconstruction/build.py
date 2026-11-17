"""Parametric Stereo reconstruction workers selected by the FFmpeg AAC SBR package."""
from pathlib import Path
from shutil import copyfile

from .dsp import build as dsp
from .tables.fixed import build as fixed_tables
from .tables.float import build as float_tables

HERE = Path(__file__).resolve().parent
HEADER = 'vive_aac_ps_reconstruction.h'
STAGES = ('apply', 'hybrid_analysis', 'hybrid_synthesis', 'decorrelation',
          'stereo', 'prior_matrix', 'make_matrix', 'apply_matrix')


def roots(kind):
    return tuple(f'aac_ps_{name}_{kind}' for name in STAGES)


def table_roots(kind):
    return (fixed_tables if kind == 'fixed' else float_tables).ROOTS


def groups():
    for kind in ('float', 'fixed'):
        source = HERE / f'{kind}.vive'
        trusted = (HERE / 'analysis.vive', HERE / 'decorrelation.vive', HERE / 'stereo.vive', source)
        if kind == 'float':
            trusted += (HERE / 'dsp/samples_float.vive',)
        yield source, roots(kind), trusted
    yield from dsp.groups()
    yield from float_tables.groups()
    yield from fixed_tables.groups()


def install(out):
    for name in (HEADER, 'psr_adapter.h', 'psr_stereo_adapter.h'):
        copyfile(HERE / name, out / name)
    dsp.install(out)
    float_tables.install(out)
    fixed_tables.install(out)
