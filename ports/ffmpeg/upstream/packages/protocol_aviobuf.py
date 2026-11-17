from avformat.protocols.aviobuf.build import ROOTS, library
from . import Package

package = Package('aviobuf','avformat/protocols/aviobuf/ffmpeg.patch','libavformat/aviobuf',ROOTS,library)
