from avfilter.audio_frames.build import FILTERS, ROOTS, library
from . import Package

package = Package(feature="audio-frames", patch="avfilter/audio_frames/ffmpeg.patch",
                  caller="libavfilter/af_asetnsamples", roots=ROOTS["size"], library=library,
                  native_options=(FILTERS,),
                  additional_callers=(("libavfilter/af_asetrate", ROOTS["rate"]),
                                      ("libavfilter/af_apad", ROOTS["pad"]),
                                      ("libavfilter/af_aformat", ROOTS["format"]),
                                      ("libavfilter/af_acopy", ROOTS["copy"])))
