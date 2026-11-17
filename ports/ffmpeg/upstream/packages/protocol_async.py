from avformat.protocols.async_url.build import ROOTS, library
from . import Package


package = Package(
    feature='url-async', patch='avformat/protocols/async_url/ffmpeg.patch', caller='libavformat/async',
    roots=ROOTS, library=library, native_options=('--enable-protocol=async,file,pipe,data',),
    caller_conditions=(('libavformat/async', 'CONFIG_ASYNC_PROTOCOL'),),
)
