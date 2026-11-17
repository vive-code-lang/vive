from avformat.protocols.udp.build import FILTERS, IO, OPEN, PEER, WORKERS, library
from . import Package


package = Package(
    feature='udp', patch='avformat/protocols/udp/ffmpeg.patch', caller='libavformat/udp',
    roots=OPEN + PEER + IO, library=library, native_options=('--enable-network', '--enable-protocol=udp,udplite'),
    configured_roots=tuple((flag, root) for flag in ('HAVE_PTHREAD_CANCEL', 'HAVE_W32THREADS') for root in WORKERS),
    additional_callers=(('libavformat/ip', FILTERS),),
    caller_conditions=(('libavformat/udp', 'CONFIG_UDP_PROTOCOL'),),
)
