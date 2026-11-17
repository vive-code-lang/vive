from h26x.lcevc_cbs.build import ROOTS, library
from . import Package

package = Package(feature="lcevc-cbs", patch="h26x/lcevc_cbs/ffmpeg.patch",
                  caller="libavcodec/cbs_lcevc", roots=ROOTS, library=library,
                  native_options=("--enable-parser=lcevc", "--enable-bsf=lcevc_metadata"),
                  native_patches=("native-block-ownership.patch",))
