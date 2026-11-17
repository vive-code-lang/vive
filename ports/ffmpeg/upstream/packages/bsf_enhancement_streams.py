from bsf.enhancement_streams.build import DOVI, LCEVC, MEDIA100, library
from . import Package

package = Package(feature="enhancement-streams", patch="bsf/enhancement_streams/ffmpeg.patch",
                  caller="libavcodec/bsf/dovi_rpu", roots=DOVI, library=library,
                  additional_callers=(("libavcodec/bsf/lcevc_metadata", LCEVC),
                                      ("libavcodec/bsf/media100_to_mjpegb", MEDIA100)),
                  native_options=("--enable-bsf=dovi_rpu,lcevc_metadata,media100_to_mjpegb",))
