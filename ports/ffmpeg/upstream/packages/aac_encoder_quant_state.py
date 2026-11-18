from aac.encoder.quant_state.build import library
from . import Package

CODER = "libavcodec/aaccoder"
INTENSITY = "libavcodec/aacenc_is"
TNS = "libavcodec/aacenc_tns"
ENABLED = "CONFIG_LIBVIVE_AAC_ENCODER_QUANT_STATE"

package = Package(
    "aac-encoder-quant-state", "aac/encoder/quant_state/ffmpeg.patch",
    "libavcodec/aacenc", ("aacq_cache_reset",), library, ("--enable-encoder=aac",),
    additional_callers=(
        (CODER, ("aacq_cache_cost", "aac_qmetric_book", "aac_qmetric_peak",
                 "aacq_nextbands", "aacq_remove_allowed", "aacq_replace_allowed")),
        (INTENSITY, ("aac_qmetric_book", "aac_qmetric_peak",
                     "aacq_nextbands", "aacq_remove_allowed")),
        (TNS, ()),
    ),
    caller_features=(
        (CODER, (ENABLED, "!CONFIG_LIBVIVE_AAC_ENCODER_SPECTRAL"), ("aac_qmetric_quant",)),
        (CODER, (ENABLED, "!CONFIG_LIBVIVE_AAC_ENCODER_NOISE"), ("aac_qmetric_lcg",)),
        (CODER, (ENABLED, "!CONFIG_LIBVIVE_AAC_ENCODER_STEREO"), ("aac_qmetric_bmax",)),
        (CODER, (ENABLED, "!CONFIG_LIBVIVE_AAC_ENCODER_TWOLOOP"),
         ("aac_qmetric_form", "aac_qmetric_minsf")),
        (INTENSITY, (ENABLED, "!CONFIG_LIBVIVE_AAC_ENCODER_INTENSITY"), ("aac_qmetric_pow34",)),
        (TNS, (ENABLED, "!CONFIG_LIBVIVE_AAC_ENCODER_TNS"), ("aac_qmetric_nearest",)),
    ),
)
