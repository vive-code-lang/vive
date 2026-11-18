"""Build the AAC syntax and reconstruction workers used by float, fixed and LATM decoding."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    'ics/window.vive': ('aac_ics_decode',),
    'ics/table.vive': ('aac_ics_table',),
    'pce/layout.vive': ('aac_pce_layout',),
    'scale/sections.vive': ('aac_sections',),
    'scale/gains.vive': ('aac_scalefactors',),
    'scale/dequant.vive': ('aac_scale_dequant',),
    'spectrum/float.vive': ('aac_spectral_float', 'aac_spectrum_block_float'),
    'spectrum/fixed.vive': ('aac_spectral_fixed', 'aac_spectral_dequant_fixed', 'aac_spectrum_block_fixed'),
    'gain/usac.vive': ('aac_usac_offsets',),
    'gain/complex.vive': ('aac_usac_complex',),
    'gain/cce_float.vive': ('aac_coupling_float', 'aac_cce_block_float'),
    'gain/cce_fixed.vive': ('aac_coupling_fixed', 'aac_cce_block_fixed'),
    'tns/read.vive': ('aac_tns_read',),
    'tns/float.vive': ('aac_tns_filter',),
    'tns/fixed.vive': ('aac_tns_filter_fixed',),
    'stereo/read.vive': ('aac_stereo_read',),
    'stereo/float.vive': ('aac_stereo_apply',),
    'stereo/fixed.vive': ('aac_stereo_apply_fixed',),
    'noise/pulse.vive': ('aac_pulse_read',),
    'noise/float.vive': ('aac_pulse_float', 'aac_noise_float'),
    'noise/fixed.vive': ('aac_pulse_fixed', 'aac_noise_fixed'),
    'main/read.vive': ('aac_main_read',),
    'main/float.vive': ('aac_main_apply',),
    'main/fixed.vive': ('aac_main_apply_fixed',),
    'ltp/read.vive': ('aac_ltp_read',),
    'ltp/float.vive': ('aac_ltp_channel', 'aac_ltp_update'),
    'ltp/fixed.vive': ('aac_ltp_channel_fixed', 'aac_ltp_update_fixed'),
    'coupling/target.vive': ('aac_cce_target',),
    'coupling/header.vive': ('aac_cce_header',),
    'coupling/float.vive': ('aac_cce_dependent', 'aac_cce_output'),
    'coupling/fixed.vive': ('aac_cce_dependent_fixed', 'aac_cce_output_fixed'),
    'latm/decode/transport.vive': ('latmd_transport',),
}
PROCEDURES = {
    'aac_spectral_float': 'aac_spectral_band',
    'aac_spectral_fixed': 'aac_spectral_band',
    'aac_coupling_float': 'aac_coupling_gains',
    'aac_coupling_fixed': 'aac_coupling_gains',
    'aac_tns_filter_fixed': 'aac_tns_filter',
    'aac_stereo_apply_fixed': 'aac_stereo_apply',
    'aac_pulse_float': 'aac_pulse_apply',
    'aac_pulse_fixed': 'aac_pulse_apply',
    'aac_main_apply_fixed': 'aac_main_apply',
    'aac_ltp_channel': 'aac_ltp_channel_float',
    'aac_ltp_update_fixed': 'aac_ltp_update',
    'aac_cce_dependent_fixed': 'aac_cce_dependent',
    'aac_cce_output_fixed': 'aac_cce_output',
}
HOST_MODULES = {
    'ics/window.vive': ('ics/window.vive',),
    'main/read.vive': ('syntax_bits.vive',),
    'ltp/read.vive': ('syntax_bits.vive',),
    'stereo/read.vive': ('syntax_bits.vive',),
    'latm/decode/transport.vive': ('latm/decode/transport.vive',),
    'coupling/float.vive': ('coupling/float.vive',),
    'coupling/fixed.vive': ('coupling/fixed.vive',),
    'stereo/float.vive': ('stereo/float.vive',),
    'stereo/fixed.vive': ('stereo/fixed.vive',),
    'main/float.vive': ('main/float.vive',),
    'ltp/float.vive': ('ltp/float.vive', 'ltp/predict.vive'),
    'ltp/fixed.vive': ('ltp/fixed.vive', 'ltp/predict.vive'),
    'tns/float.vive': ('tns/float.vive',),
    'scale/gains.vive': ('scale/gains.vive',),
    'gain/complex.vive': ('gain/complex.vive',),
    'gain/cce_float.vive': ('gain/cce_float.vive',),
    'gain/cce_fixed.vive': ('gain/cce_fixed.vive',),
    'noise/float.vive': ('noise/float.vive',),
    'noise/fixed.vive': ('noise/fixed.vive',),
    'spectrum/float.vive': ('spectrum/float.vive',),
    'spectrum/fixed.vive': ('spectrum/fixed.vive',),
}
HEADERS = (
    'coupling/coupling_dsp_vive.h', 'coupling/coupling_read_vive.h',
    'coupling/vive_aac_coupling.h', 'gain/gain_cce_vive.h', 'gain/gain_usac_vive.h',
    'gain/vive_aac_gain.h', 'ics/ics_vive.h', 'ics/vive_aac_ics.h',
    'latm/decode/latm_decode_vive.h', 'latm/decode/vive_latm_decode.h', 'ltp/ltp_dsp_vive.h',
    'ltp/ltp_read_vive.h', 'ltp/vive_aac_ltp.h', 'main/main_dsp_vive.h',
    'main/main_read_vive.h', 'main/vive_aac_main.h', 'noise/noise_dsp_vive.h',
    'noise/vive_aac_noise.h',
    'pce/pce_vive.h', 'pce/vive_aac_pce.h', 'scale/scale_dsp_vive.h',
    'scale/scale_read_vive.h', 'scale/vive_aac_scale.h', 'spectrum/spectral_vive.h', 'spectrum/spectral_block_vive.h',
    'spectrum/vive_aac_spectrum.h', 'stereo/stereo_dsp_vive.h', 'stereo/stereo_read_vive.h',
    'stereo/vive_aac_stereo.h', 'tns/aac_tns_dsp.h', 'tns/aac_tns_read.h',
    'tns/vive_aac_tns.h',
)


# Ambient expression workers inherit the native compiler policy of the original decoder.
NATIVE_FP_ROOTS = {
    "aac_cce_dependent",
    "aac_cce_output",
    "aac_ltp_channel",
    "aac_ltp_update",
    "aac_main_apply",
    "aac_pulse_float",
    "aac_stereo_apply",
    "aac_tns_filter",
    "aac_usac_complex",
}


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for path in HEADERS:
        copyfile(ROOT / path, out / Path(path).name)
    interface = out / "vive_aac_classic.h"
    declarations = [Path(path).name for path in HEADERS if Path(path).name.startswith("vive_")]
    interface.write_text("".join(f'#include "{name}"\n' for name in declarations))
    groups = [(ROOT / name, roots, tuple(ROOT / f for f in HOST_MODULES.get(name, ())))
              for name, roots in GROUPS.items()]
    return archive_exports(out, compiler, runtime, cc, interface.name, "libvive_aac_classic.a",
                           groups, procedures=PROCEDURES, root_flags={
                               root: ("-fno-fast-math", "-frounding-math", "-ffp-contract=off")
                               for roots in GROUPS.values() for root in roots if root not in NATIVE_FP_ROOTS
                           })
