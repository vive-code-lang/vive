"""Build the checked VP6 probability and coefficient-order routines."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports

MODELS = ('vp6_coefficient_order', 'vp6_default_models', 'vp6_vector_models',
          'vp6_vector_adjustment', 'vp6_coeff_models')
HUFFMAN = ('vp6_huff_weights', 'vp6_huff_compare')
COEFFICIENTS = ('vp6_huff_coefficients',)
RANGE_COEFFICIENTS = ('vp6_range_coefficients',)
FILTER = ('vp6_filter_motion',)
FOUR_TAP = ('vp6_filter_hv4',)
DIAGONAL = ('vp6_filter_diag4',)
ROOTS = MODELS + HUFFMAN + COEFFICIENTS + RANGE_COEFFICIENTS + FILTER + FOUR_TAP + DIAGONAL


def library(out, compiler, cc, runtime, *, sanitize=False, local=False):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    for name in ('vive_vp6_models.h', 'vp6_models_roots.h', 'vp6_dsp_roots.h', 'vp6_model_callbacks.h',
                 'vp6_coeff_callbacks.h', 'vp6_huffman_callbacks.h', 'vp6_range_callbacks.h'):
        shutil.copyfile(HERE / name, inc / name)
    mod = HERE / 'models.vive'
    decoded = HERE / 'huff_coefficients.vive'
    ranged = HERE / 'range_coefficients.vive'
    motion = HERE / 'filter.vive'
    interpolator = HERE / 'four_tap.vive'
    groups = [(mod, MODELS, (mod,)), (HERE / 'huffman.vive', HUFFMAN, ()),
              (decoded, COEFFICIENTS, (decoded,)), (ranged, RANGE_COEFFICIENTS, (ranged,)),
              (motion, FILTER, (motion,)), (interpolator, FOUR_TAP, ())]
    flags = ('-fsanitize=address,undefined', '-fno-sanitize-recover=all',
             '-fno-omit-frame-pointer') if sanitize else ()
    dsp = [(interpolator, DIAGONAL, ())]
    archive = archive_exports(out, compiler, runtime, cc, 'include/vive_vp6_models.h',
                              'libvive_vp6models.a', groups + dsp, flags)
    if local:
        embed_exports(inc / 'vp6_models_roots.h', compiler, runtime,
                      'VIVE_VP6_MODELS_LOCAL', 'vive_vp6_models.h', groups)
        embed_exports(inc / 'vp6_dsp_roots.h', compiler, runtime,
                      'VIVE_VP6_DSP_LOCAL', 'vive_vp6_models.h', dsp)
    return archive
