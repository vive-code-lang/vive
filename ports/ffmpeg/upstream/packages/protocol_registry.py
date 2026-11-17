from avformat.protocols.registry.build import LIBRARY, ROOTS, library
from . import Package


package=Package('url-registry','avformat/protocols/registry/ffmpeg.patch','libavformat/protocols',ROOTS,library,
                  co_compiled=(("libavformat/protocols", LIBRARY),))
