"""Build the SBR and Parametric Stereo workers for FFmpeg's AAC decoders."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
HEADER = ('aac_sbr_header',)
PS = ('aac_ps_read',)
FRAMES = ('aac_sbr_extension_float', 'aac_sbr_extension_fixed', 'aac_sbr_usac')
GRID = ('aac_sbr_grid', 'aac_sbr_copy_grid', 'aac_sbr_deltas', 'aac_sbr_inverse')
LEVELS = ('aac_sbr_levels',)
BANDS = ('aac_sbr_master', 'aac_sbr_derived', 'aac_sbr_patches', 'aac_sbr_limiter')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vive_aac_sbr.h'
    for name in (header, 'aac_sbr_bits.h', 'aac_sbr_header_adapter.h', 'aac_ps_reader_adapter.h',
                 'aac_sbr_frame_adapter.h', 'aac_sbr_spectral_adapter.h', 'aac_sbr_bands_adapter.h'):
        copyfile(HERE / name, out / name)
    ps = HERE / 'ps.vive'
    frames = HERE / 'frames.vive'
    scales = HERE / 'scales.vive'
    band_math = HERE / 'bandmath.vive'
    return archive_exports(out, native, runtime, cc, header, 'libvive_aac_sbr.a',
                           [(HERE / 'header.vive', HEADER, ()), (ps, PS, (ps,)),
                            (frames, FRAMES, (frames,)), (HERE / 'grid.vive', GRID, ()),
                            (scales, LEVELS, (scales,)), (HERE / 'bands.vive', BANDS,
                             (band_math, runtime.parent / 'std/ambient_f32.vive'))])
