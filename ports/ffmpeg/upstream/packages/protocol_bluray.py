from avformat.protocols.bluray.build import ROOTS, library
from . import Package


package = Package('url-bluray','avformat/protocols/bluray/ffmpeg.patch','libavformat/bluray',ROOTS,library,
                  ('--enable-protocol=bluray',),caller_conditions=(('libavformat/bluray','CONFIG_BLURAY_PROTOCOL'),))
