from avformat.protocols.rtmp.build import SESSION_ROOTS, TUNNEL_ROOTS, library
from . import Package


package = Package(
    feature='url-rtmp', patch='avformat/protocols/rtmp/ffmpeg.patch', caller='libavformat/rtmphttp',
    roots=TUNNEL_ROOTS, library=library, native_options=('--enable-network', '--enable-protocol=rtmp,rtmpt,rtmps,rtmpts'),
    additional_callers=(('libavformat/rtmpproto', SESSION_ROOTS),),
    caller_conditions=(('libavformat/rtmphttp', 'CONFIG_FFRTMPHTTP_PROTOCOL'),),
)
