from bsf.subtitle_transport.build import DECODE, ENCODE, FILTERS, PGS, library
from . import Package

package = Package(feature="subtitle-transport", patch="bsf/subtitle_transport/ffmpeg.patch",
                  caller="libavcodec/bsf/eia608_to_smpte436m", roots=ENCODE, library=library,
                  additional_callers=(("libavcodec/bsf/smpte436m_to_eia608", DECODE),
                                      ("libavcodec/bsf/pgs_frame_merge", PGS)),
                  native_options=("--enable-bsf=" + ",".join(FILTERS),))
