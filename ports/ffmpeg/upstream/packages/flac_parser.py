from flac.parser.build import FLAGS, NAMES, library
from . import Package, external_archive


package = Package("flac-parser", "flac/parser/ffmpeg.patch", "libavcodec/flac_parser",
                  NAMES, external_archive(library), FLAGS)
