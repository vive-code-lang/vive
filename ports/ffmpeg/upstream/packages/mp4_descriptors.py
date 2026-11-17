from mov.descriptors.build import DESCRIPTORS, ESDS, library
from . import Package


package = Package("mp4-descriptors", "mov/descriptors/ffmpeg.patch", "libavformat/isom", DESCRIPTORS,
                  library, ("--enable-demuxer=mov,caf",),
                  additional_callers=(("libavformat/mov_esds", ESDS),))
