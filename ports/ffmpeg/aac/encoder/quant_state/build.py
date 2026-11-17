"""Shared AAC encoder band constraints, quantizer statistics and generation cache."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .metrics import build as metrics

HERE = Path(__file__).resolve().parent
HEADER = 'vive_aac_quant_state.h'
BANDS = ('aacq_nextbands', 'aacq_unlink_band', 'aacq_remove_allowed', 'aacq_replace_allowed')
CACHE = ('aacq_cache_reset', 'aacq_cache_cost')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in (HEADER, 'aac_quant_band_adapter.h', 'aac_quant_cache_adapter.h', 'aac_quant_lifetime_adapter.h'):
        copyfile(HERE / name, out / name)
    metrics.install(out)
    cache = HERE / 'cache.vive'
    groups = [(HERE / 'bands.vive', BANDS, ()), (cache, CACHE, (cache,)), *metrics.groups()]
    return archive_exports(out, native, runtime, cc, HEADER, 'libvive_aac_encoder_quant_state.a', groups)
