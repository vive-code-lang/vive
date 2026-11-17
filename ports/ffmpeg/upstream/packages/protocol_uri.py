from avformat.protocols.uri.build import ROOTS, library
from . import Package


package=Package('url-uri','avformat/protocols/uri/ffmpeg.patch','libavformat/url',ROOTS,library)
