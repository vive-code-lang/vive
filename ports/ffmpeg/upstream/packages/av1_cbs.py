"""AV1 variable-length syntax in the public codec and format CBS readers."""
from av1.cbs.build import READ, ROOTS, library
from cbs.instances import format_name
from . import Package

FORMAT = "libavformat/cbs_av1"
# The original syntax template calls these helpers through the FFmpeg TU.
# Checked syntax calls the same Surface procedures directly.
SYNTAX_HELPERS = ("cbs_av1_relative", "cbs_av1_tile_shift")
NATIVE_SYNTAX = "!CONFIG_LIBVIVE_AV1_SYNTAX"

package = Package("cbs-av1", "av1/cbs/ffmpeg.patch", "libavcodec/cbs_av1",
                  tuple(root for root in ROOTS if root not in SYNTAX_HELPERS), library,
                  ("--enable-bsf=av1_metadata,trace_headers", "--enable-parser=av1", "--enable-muxer=mp4"),
                  additional_callers=((FORMAT, tuple(format_name(root) for root in READ
                                                     if root not in SYNTAX_HELPERS)),),
                  configured_roots=tuple((NATIVE_SYNTAX, root) for root in SYNTAX_HELPERS),
                  caller_features=((FORMAT, NATIVE_SYNTAX, tuple(map(format_name, SYNTAX_HELPERS))),),
                  caller_conditions=((FORMAT, "CONFIG_MOV_MUXER"),))
