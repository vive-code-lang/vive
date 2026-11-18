"""Build the AAC syntax and reconstruction workers used by float, fixed and LATM decoding."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    'ics/window.vive': ('aac_ics_window',),
    'ics/prediction.vive': ('aac_ics_prediction', 'aac_ics_limit'),
    'pce/layout.vive': ('aac_pce_layout',),
    'scale/sections.vive': ('aac_sections',),
    'scale/gains.vive': ('aac_scalefactors',),
    'scale/dequant.vive': ('aac_scale_dequant',),
    'spectrum/float.vive': ('aac_spectral_float',),
    'spectrum/fixed.vive': ('aac_spectral_fixed', 'aac_spectral_dequant_fixed'),
    'gain/usac.vive': ('aac_usac_offsets',),
    'gain/complex.vive': ('aac_usac_complex',),
    'gain/cce_float.vive': ('aac_coupling_float',),
    'gain/cce_fixed.vive': ('aac_coupling_fixed',),
    'tns/read.vive': ('aac_tns_read',),
    'tns/plan.vive': ('aac_tns_plan', 'aac_tns_publish'),
    'tns/float.vive': ('aac_tns_kernel',),
    'tns/fixed.vive': ('aac_tns_kernel_fixed',),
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
    'ltp/float.vive': ('aac_ltp_prepare', 'aac_ltp_window', 'aac_ltp_mix', 'aac_ltp_update'),
    'ltp/fixed.vive': ('aac_ltp_prepare_fixed', 'aac_ltp_window_fixed', 'aac_ltp_mix_fixed', 'aac_ltp_update_fixed'),
    'coupling/target.vive': ('aac_cce_target',),
    'coupling/header.vive': ('aac_cce_header',),
    'coupling/float.vive': ('aac_cce_dependent', 'aac_cce_output'),
    'coupling/fixed.vive': ('aac_cce_dependent_fixed', 'aac_cce_output_fixed'),
    'latm/decode/element.vive': ('latmd_start', 'latmd_tail', 'latmd_copy_config', 'latmd_asc_window', 'latmd_asc_update'),
}
PROCEDURES = {
    'aac_spectral_float': 'aac_spectral_band',
    'aac_spectral_fixed': 'aac_spectral_band',
    'aac_coupling_float': 'aac_coupling_gains',
    'aac_coupling_fixed': 'aac_coupling_gains',
    'aac_tns_kernel_fixed': 'aac_tns_kernel',
    'aac_stereo_apply_fixed': 'aac_stereo_apply',
    'aac_pulse_float': 'aac_pulse_apply',
    'aac_pulse_fixed': 'aac_pulse_apply',
    'aac_main_apply_fixed': 'aac_main_apply',
    'aac_ltp_prepare_fixed': 'aac_ltp_prepare',
    'aac_ltp_window_fixed': 'aac_ltp_window',
    'aac_ltp_mix_fixed': 'aac_ltp_mix',
    'aac_ltp_update_fixed': 'aac_ltp_update',
    'aac_cce_dependent_fixed': 'aac_cce_dependent',
    'aac_cce_output_fixed': 'aac_cce_output',
}
HOST_MODULES = {
    'coupling/float.vive': ('coupling/float.vive',),
    'coupling/fixed.vive': ('coupling/fixed.vive',),
    'scale/gains.vive': ('scale/gains.vive',),
    'gain/complex.vive': ('gain/complex.vive',),
    'gain/cce_float.vive': ('gain/cce_float.vive',),
    'noise/float.vive': ('noise/math.vive',),
}
HEADERS = (
    'coupling/coupling_dsp_vive.h',  'coupling/coupling_read_vive.h',
    'coupling/vive_aac_coupling.h', 'gain/gain_cce_vive.h', 'gain/gain_usac_vive.h',
    'gain/vive_aac_gain.h', 'ics/ics_vive.h', 'ics/vive_aac_ics.h',
    'latm/decode/latm_decode_vive.h', 'latm/decode/vive_latm_decode.h', 'ltp/ltp_dsp_vive.h',
    'ltp/ltp_read_vive.h', 'ltp/vive_aac_ltp.h', 'main/main_dsp_vive.h',
    'main/main_read_vive.h', 'main/vive_aac_main.h', 'noise/noise_dsp_vive.h',
    'noise/noise_profile.h', 'noise/vive_aac_noise.h', 'noise/vive_aac_noise_profile.h',
    'pce/pce_vive.h', 'pce/vive_aac_pce.h', 'scale/scale_dsp_vive.h',
    'scale/scale_read_vive.h', 'scale/vive_aac_scale.h', 'spectrum/spectral_vive.h',
    'spectrum/vive_aac_spectrum.h', 'stereo/stereo_dsp_vive.h', 'stereo/stereo_read_vive.h',
    'stereo/vive_aac_stereo.h', 'tns/aac_tns_dsp.h', 'tns/aac_tns_read.h',
    'tns/vive_aac_tns.h', 'vive_aac_fp_contract.h',
)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for path in HEADERS:
        copyfile(ROOT / path, out / Path(path).name)
    interface = out / "vive_aac_classic.h"
    declarations = [Path(path).name for path in HEADERS if Path(path).name.startswith("vive_")
                    and Path(path).name not in ("vive_aac_fp_contract.h", "vive_aac_noise_profile.h")]
    interface.write_text("".join(f'#include "{name}"\n' for name in declarations))
    groups = [(ROOT / name, roots, tuple(ROOT / f for f in HOST_MODULES.get(name, ())))
              for name, roots in GROUPS.items()]
    return archive_exports(out, compiler, runtime, cc, interface.name, "libvive_aac_classic.a",
                           groups, ("-fno-fast-math", "-frounding-math", "-ffp-contract=off"),
                           procedures=PROCEDURES)
