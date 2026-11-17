from avformat.protocols.librtmp.build import ROOTS, library
from . import Package

# Selecting librtmp replaces FFmpeg's internal RTMP registrations.
package = Package(
    feature='external-rtmp', patch='avformat/protocols/librtmp/ffmpeg.patch',
    caller='libavformat/librtmp', roots=ROOTS, library=library,
    caller_conditions=tuple(('libavformat/librtmp', f'CONFIG_LIBRTMP{suffix}_PROTOCOL')
                            for suffix in ('', 'E', 'S', 'T', 'TE')),
)
