from avformat.protocols.network.build import GOPHER, SOCKET, TCP, UNIX, library
from . import Package


package = Package(
    feature='url-network', patch='avformat/protocols/network/ffmpeg.patch', caller='libavformat/gopher',
    roots=GOPHER, library=library, native_options=('--enable-network', '--enable-protocol=unix,tcp,gopher,gophers'),
    additional_callers=(('libavformat/unix', UNIX + SOCKET), ('libavformat/tcp', TCP + SOCKET)),
    caller_conditions=(('libavformat/unix', 'CONFIG_UNIX_PROTOCOL'),),
)
