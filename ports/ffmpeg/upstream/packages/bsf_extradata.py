from bsf.extradata.build import EXTRACT, REMOVE, library
from . import Package

package = Package(feature="bsf-extradata", patch="bsf/extradata/ffmpeg.patch",
                  caller="libavcodec/bsf/extract_extradata", roots=EXTRACT, library=library,
                  additional_callers=(("libavcodec/bsf/remove_extradata", REMOVE),),
                  native_options=("--enable-bsf=extract_extradata,remove_extradata",))
