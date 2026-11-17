from bsf.vp9_superframe.build import MERGE, SPLIT, library
from . import Package

package = Package(feature="vp9-superframe", patch="bsf/vp9_superframe/ffmpeg.patch",
                  caller="libavcodec/bsf/vp9_superframe", roots=MERGE, library=library,
                  additional_callers=(("libavcodec/bsf/vp9_superframe_split", SPLIT),),
                  native_options=("--enable-bsf=vp9_superframe,vp9_superframe_split",))
