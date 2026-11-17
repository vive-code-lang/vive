from h26x.avc_mvpred.build import PROVIDER, ROOTS
from . import Package, external_archive

package = Package("avc-mvpred", "h26x/avc_mvpred/ffmpeg.patch", "libavcodec/h264_cabac", ROOTS,
                  external_archive(PROVIDER.build), ("--enable-decoder=h264", "--enable-parser=h264",
                                                    "--enable-demuxer=h264"),
                  additional_callers=(("libavcodec/h264_cavlc", ROOTS),))
