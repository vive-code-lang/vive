from range_coder.build import FLAGS, INITIALIZE, library
from . import Package, external_archive

package = Package("range-coder", "range_coder/ffmpeg.patch", "libavcodec/rangecoder", INITIALIZE,
                  external_archive(library), FLAGS, additional_callers=(
                      ("libavcodec/ffv1_parse", ("rac_get",)),
                      ("libavcodec/ffv1_parser", ("rac_get",)), ("libavcodec/ffv1dec", ("rac_get",)),
                      ("libavcodec/ffv1enc", ("rac_put", "rac_count")),
                      ("libavcodec/snowenc", ("rac_put",))),
                  caller_features=(("libavcodec/ffv1", "!CONFIG_LIBVIVE_FFV1_SYNTAX", ("rac_get",)),
                                   ("libavcodec/snowdec", "!CONFIG_LIBVIVE_SNOW_DECODER", ("rac_get",)),
                                   ("libavcodec/snowenc", "!CONFIG_LIBVIVE_SNOW_ENCODER", ("rac_count",))))
