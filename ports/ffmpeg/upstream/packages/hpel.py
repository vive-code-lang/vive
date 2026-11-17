"""Registered half-pixel motion-compensation tables used by MPEG and VP video decoders."""
from hpel.build import LIBRARY, ROOTS
from . import Package, external_archive

package = Package("hpel", "hpel/ffmpeg.patch", "libavcodec/hpeldsp", ROOTS,
                  external_archive(LIBRARY.build),
                  ("--enable-decoder=vp5,vp6,vp3,theora,mpeg4,mpeg2video",))
