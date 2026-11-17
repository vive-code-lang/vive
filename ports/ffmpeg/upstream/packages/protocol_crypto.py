from avformat.protocols.crypto.build import MODULES, library
from . import Package


package = Package(
    feature='url-crypto', patch='avformat/protocols/crypto/ffmpeg.patch', caller='libavformat/crypto',
    roots=tuple(root for group in MODULES.values() for root in group), library=library,
    native_options=('--enable-protocol=crypto,file',),
)
