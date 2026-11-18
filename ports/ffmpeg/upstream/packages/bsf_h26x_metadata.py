from bsf.h26x_metadata.build import AVC, HEVC, VVC, library
from . import Package

package = Package(feature="h26x-metadata", patch="bsf/h26x_metadata/ffmpeg.patch",
                  caller="libavcodec/bsf/h264_metadata", roots=AVC, library=library,
                  additional_callers=(("libavcodec/bsf/h265_metadata", HEVC),
                                      ("libavcodec/bsf/h266_metadata", VVC)),
                  native_options=("--enable-bsf=h264_metadata,hevc_metadata,vvc_metadata",),
                  native_patches=("native-hevc-aud.patch",))
