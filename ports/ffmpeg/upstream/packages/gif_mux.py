from gif_mux.build import ROOTS, library
from . import Package

package = Package(
    feature='gif_mux', patch='gif_mux/ffmpeg.patch', caller='libavformat/gif',
    roots=ROOTS, library=library,
    native_options=('--enable-muxer=gif', '--enable-demuxer=gif',
                    '--enable-decoder=gif', '--enable-encoder=gif', '--enable-parser=gif'),
)
