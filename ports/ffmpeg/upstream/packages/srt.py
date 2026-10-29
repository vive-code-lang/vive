from srt.build import NAMES, library
from . import Package

package = Package(
    feature='srt',
    patch='srt/ffmpeg.patch',
    caller='libavformat/srtenc',
    roots=NAMES,
    library=library,
    native_options=('--enable-muxer=srt',),
)
