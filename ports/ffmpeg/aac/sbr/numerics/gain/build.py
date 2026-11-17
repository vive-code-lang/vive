"""High-frequency envelope and limiter gains for FFmpeg's SBR reconstruction."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
HEADER = 'vive_aac_sbr_gain.h'


def roots(kind):
    return (f'aac_sbr_gain_{kind}',)


def groups():
    for kind in ('float', 'fixed'):
        source = HERE / f'{kind}.vive'
        yield source, roots(kind), (source,) if kind == 'float' else ()


def install(out):
    for name in (HEADER, 'sbr_gain_adapter.h'):
        copyfile(HERE / name, out / name)
