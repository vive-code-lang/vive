"""Build the SBR and Parametric Stereo workers for FFmpeg's AAC decoders."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .dsp import build as sbr_dsp
from .numerics import build as numerics
from .ps_reconstruction import build as ps_reconstruction

HERE = Path(__file__).resolve().parent
HEADER = ('aac_sbr_header',)
PS = ('aac_ps_read',)
BOOKS = ('aac_sbr_install_books',)
FRAMES = ('aac_sbr_extension_float', 'aac_sbr_extension_fixed', 'aac_sbr_usac')
GRID = ('aac_sbr_grid', 'aac_sbr_copy_grid', 'aac_sbr_deltas', 'aac_sbr_inverse')
LEVELS = ('aac_sbr_levels',)
BANDS = ('aac_sbr_master', 'aac_sbr_derived', 'aac_sbr_patches', 'aac_sbr_limiter')


def paired(*names):
    return tuple('aac_sbr_' + name + '_' + profile for name in names for profile in ('float', 'fixed'))


FILTERS = ('aac_sbr_lowband', 'aac_sbr_planes', *paired('highband', 'qmf_analysis', 'qmf_synthesis'))
ENERGY = ('aac_sbr_map', *paired('estimate'))
CHANNEL = paired('turnoff', 'new', 'close')
APPLY = paired('apply')


def caller_roots(profile):
    roots = (*HEADER, *GRID, *LEVELS, *BANDS, *FRAMES, *FILTERS, *ENERGY, *CHANNEL, *APPLY)
    common = tuple(name for name in roots
                 if (not name.endswith(('_float', '_fixed')) or name.endswith('_' + profile))
                 and (name != 'aac_sbr_usac' or profile == 'float'))
    return (*common, *numerics.roots(profile))


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vive_aac_sbr.h'
    for file in (HERE / header, HERE / 'aac_ps_reader_adapter.h', *sorted(HERE.glob('aac_sbr_*.h'))):
        copyfile(file, out / file.name)
    ps_reconstruction.install(out)
    numerics.install(out)
    sbr_dsp.install(out)
    ambient = runtime.parent / 'std/ambient_f32.vive'
    modules = [
        ('header', HEADER, ()), ('grid', GRID, ()), ('bands', BANDS, (HERE / 'bandmath.vive', ambient)),
        ('ps', PS, (HERE / 'ps.vive',)), ('codebooks', BOOKS, (HERE / 'codebooks.vive',)),
        ('frames', FRAMES, (HERE / 'frames.vive',)),
        ('scales', LEVELS, (HERE / 'scales.vive',)), ('channel', CHANNEL, (HERE / 'channel.vive',)),
        ('filterbank', FILTERS, (HERE / 'filterbank.vive',)),
        ('energy', ENERGY, (HERE / 'energy.vive', ambient)), ('apply', APPLY, (HERE / 'apply.vive',)),
    ]
    groups = [(HERE / (name + '.vive'), roots, grants) for name, roots, grants in modules]
    groups.extend(ps_reconstruction.groups())
    groups.extend(numerics.groups())
    groups.extend(sbr_dsp.groups())
    return archive_exports(out, native, runtime, cc, header, 'libvive_aac_sbr.a', groups,
                           asm_modules=sbr_dsp.ASM_MODULES)
