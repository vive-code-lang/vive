from h26x.configuration.build import ROOTS, library
from . import Package

package = Package(feature="h26x-configuration", patch="h26x/configuration/ffmpeg.patch",
                  caller="libavcodec/cbs_h264", roots=ROOTS, library=library,
                  additional_callers=(("libavcodec/cbs_h265", ROOTS), ("libavcodec/cbs_h266", ROOTS)),
                  native_options=("--enable-bsf=h264_metadata,hevc_metadata,vvc_metadata",))
