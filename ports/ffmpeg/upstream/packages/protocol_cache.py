from avformat.protocols.cache.build import ROOTS, library
from . import Package


package = Package(
    feature='url-cache', patch='avformat/protocols/cache/ffmpeg.patch', caller='libavformat/cache',
    roots=ROOTS, library=library, native_options=('--enable-protocol=cache,file,pipe,data',),
)
