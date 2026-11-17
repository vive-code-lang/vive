from h26x.hevc_cabac.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="hevc-cabac", patch="h26x/hevc_cabac/ffmpeg.patch",
                  caller="libavcodec/hevc/cabac",
                  roots=tuple(n for names in ROOTS.values() for n in names if n not in ("h26x_start", "h26x_bypass_sign", "h26x_vvc_decision")),
                  additional_callers=(
                      ("libavcodec/cabac", ("h26x_start",)),
                      ("libavcodec/h264_slice", ("h26x_terminate",)),
                      ("libavcodec/hevc/hevcdec", ("h26x_skip",)),
                      ("libavcodec/vvc/cabac", ("h26x_vvc_decision", "h26x_bypass_field", "h26x_terminate", "h26x_skip")),
                  ),
                  # Native H.264 syntax calls the shared arithmetic directly. A checked
                  # macroblock performs the same operations inside its Surface call graph.
                  caller_features=(("libavcodec/h264_cabac",
                                    ("CONFIG_LIBVIVE_HEVC_CABAC", "!CONFIG_LIBVIVE_AVC_CABAC"),
                                    ("h26x_decision", "h26x_bypass_field", "h26x_bypass_sign", "h26x_terminate")),),
                  library=library, native_options=FLAGS)
