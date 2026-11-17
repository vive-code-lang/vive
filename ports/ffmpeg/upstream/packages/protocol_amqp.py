from avformat.protocols.amqp.build import ROOTS, library
from . import Package


package = Package(
    feature='url-amqp', patch='avformat/protocols/amqp/ffmpeg.patch', caller='libavformat/libamqp',
    roots=ROOTS, library=library, caller_conditions=(('libavformat/libamqp', 'CONFIG_LIBAMQP_PROTOCOL'),),
)
