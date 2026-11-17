from h26x.lcevc_syntax.build import ROOTS, library
from . import Package

package = Package(feature="lcevc-syntax", patch="h26x/lcevc_syntax/ffmpeg.patch",
                  caller="libavcodec/cbs_lcevc", roots=ROOTS, library=library,
                  native_options=("--enable-parser=lcevc", "--enable-bsf=lcevc_metadata,trace_headers"))
