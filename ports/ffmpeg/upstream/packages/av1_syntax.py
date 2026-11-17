"""AV1 OBU grammar in the registered codec and MOV coded-bitstream readers."""
from av1.syntax.build import FORMAT_ROOTS, ROOTS, library
from cbs.instances import format_name
from . import Package

# Nested calls from other Surface productions reach these two functions directly.
NESTED = {"cbs_av1_syntax_superres", "cbs_av1_syntax_global_motion_param"}
codec_roots = tuple(root for root in ROOTS if root not in NESTED)
format_roots = tuple(format_name(root) for root in FORMAT_ROOTS if root not in NESTED)

package = Package(
    "av1-syntax", "av1/syntax/ffmpeg.patch", "libavcodec/cbs_av1", codec_roots, library,
    ("--enable-bsf=av1_metadata,trace_headers", "--enable-parser=av1",
     "--enable-demuxer=av1,ivf,obu", "--enable-muxer=ivf,mp4,obu"),
    additional_callers=(("libavformat/cbs_av1", format_roots),),
    caller_conditions=(("libavcodec/cbs_av1", "CONFIG_CBS_AV1"),
                       ("libavformat/cbs_av1", "CONFIG_MOV_MUXER")),
)
