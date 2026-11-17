"""Numerical reconstruction workers for FFmpeg's floating and fixed SBR profiles."""
from pathlib import Path
from shutil import copyfile

from .assembly import build as assembly
from .gain import build as gain

HERE = Path(__file__).resolve().parent
HEADER = 'vive_aac_sbr_numerics.h'
PATCHES = ('numerics/ffmpeg.patch', 'numerics/gain/ffmpeg.patch', 'numerics/assembly/ffmpeg.patch')
LEVELS = ('aac_sbr_dequant_float', 'aac_sbr_dequant_fixed', 'aac_sbr_dequant_plane')
CHIRP = ('aac_sbr_chirp',)
INVERSE = ('aac_sbr_inverse_float', 'aac_sbr_inverse_fixed')


def roots(kind):
    return (f'aac_sbr_dequant_{kind}', 'aac_sbr_dequant_plane', 'aac_sbr_chirp',
            f'aac_sbr_inverse_{kind}', *gain.roots(kind), *assembly.roots(kind))


def groups():
    levels, chirp = HERE / 'levels.vive', HERE / 'chirp.vive'
    inverse = HERE / 'inverse.vive'
    return [(levels, LEVELS, (levels,)), (chirp, CHIRP, (chirp,)),
            (inverse, INVERSE, (inverse,)), *gain.groups(), *assembly.groups()]


def install(out):
    gain.install(out)
    assembly.install(out)
    for name in (HEADER, 'sbr_levels_adapter.h', 'sbr_chirp_adapter.h', 'sbr_inverse_adapter.h'):
        copyfile(HERE / name, out / name)
