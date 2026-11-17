from avformat.protocols.zmq.build import ROOTS, library
from . import Package


package = Package('url-zmq','avformat/protocols/zmq/ffmpeg.patch','libavformat/libzmq',ROOTS,library,
                  ('--enable-protocol=libzmq',),caller_conditions=(('libavformat/libzmq','CONFIG_LIBZMQ_PROTOCOL'),))
