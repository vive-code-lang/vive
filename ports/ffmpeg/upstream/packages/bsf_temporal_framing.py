from bsf.temporal_framing.build import AV1_MERGE, AV1_SPLIT, EVC, library
from . import Package

package = Package(feature="temporal-framing", patch="bsf/temporal_framing/ffmpeg.patch",
                  caller="libavcodec/bsf/av1_frame_merge", roots=AV1_MERGE, library=library,
                  additional_callers=(("libavcodec/bsf/av1_frame_split", AV1_SPLIT),
                                      ("libavcodec/bsf/evc_frame_merge", EVC)),
                  native_options=("--enable-bsf=av1_frame_merge,av1_frame_split,evc_frame_merge",))
