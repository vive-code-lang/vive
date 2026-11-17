from avformat.psx.build import FORMATS, library, roots
from . import Package

package = Package(
    feature="psx-demux",
    patch="avformat/psx/ffmpeg.patch",
    caller="libavformat/ads",
    roots=roots("ads"),
    additional_callers=tuple(("libavformat/" + name, roots(name)) for name in FORMATS[1:]),
    library=library,
    native_options=("--enable-demuxer=" + ",".join(FORMATS),
                    "--enable-decoder=adpcm_psx,pcm_s16le_planar,mp3float",
                    "--enable-parser=mpegaudio"),
)
