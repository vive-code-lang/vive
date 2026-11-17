from avformat.protocols.network.build import GOPHER, UNIX, library
from . import Package


package = Package(
    feature='url-network', patch='avformat/protocols/network/ffmpeg.patch', caller='libavformat/gopher',
    roots=GOPHER, library=library, native_options=('--enable-protocol=unix,gopher,gophers',),
    additional_callers=(('libavformat/unix', UNIX),),
)
