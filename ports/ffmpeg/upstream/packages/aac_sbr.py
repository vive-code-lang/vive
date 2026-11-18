from aac.sbr.build import BOOKS, PS, caller_roots, library, numerics, ps_reconstruction, sbr_dsp
from . import Package


def decoder_callers(profile, enabled):
    suffix = '' if profile == 'float' else '_fixed'
    ps_dsp = ps_reconstruction.dsp
    return (
        ('libavcodec/aacsbr' + suffix, enabled, caller_roots(profile)),
        ('libavcodec/sbrdsp' + suffix, enabled, (*sbr_dsp.QMF, *sbr_dsp.roots(profile))),
        ('libavcodec/aacps_' + profile, enabled, ps_reconstruction.roots(profile)),
        ('libavcodec/aacpsdsp_' + profile, enabled, (*ps_dsp.roots(profile), *ps_dsp.LAYOUT)),
    )


DECODERS = (*decoder_callers('float', 'CONFIG_AAC_DECODER'),
            *decoder_callers('fixed', 'CONFIG_AAC_FIXED_DECODER'),
            *ps_reconstruction.dsp.CALLERS, *sbr_dsp.CALLERS)

package = Package(
    'aac-sbr', 'aac/sbr/ffmpeg.patch', 'libavcodec/aacps_common', (*PS, *BOOKS), library,
    ('--enable-decoder=aac,aac_fixed',),
    additional_callers=(('libavcodec/aac/aacdec_tab', BOOKS),
                        *((unit, roots) for unit, _, roots in DECODERS)),
    caller_conditions=tuple((unit, flags) for unit, flags, _ in DECODERS),
    caller_features=tuple(('libavcodec/aacps_' + profile, '!CONFIG_HARDCODED_TABLES',
                           ps_reconstruction.table_roots(profile)) for profile in ('float', 'fixed')),
    native_patches=(*numerics.PATCHES, *sbr_dsp.PATCHES,
                    'ps_reconstruction/ffmpeg.patch', *ps_reconstruction.dsp.PATCHES),
)
