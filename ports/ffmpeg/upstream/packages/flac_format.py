from flac.format.build import CALLERS, PATCHES, library
from . import Package


package = Package(
    feature="flac-format",
    patch="flac/format/ffmpeg.patch",
    caller="libavformat/flacenc",
    roots=CALLERS["libavformat/flacenc"],
    library=library,
    native_options=("--enable-muxer=flac", "--enable-demuxer=flac",
                    "--enable-parser=flac", "--enable-encoder=flac", "--enable-decoder=flac"),
    additional_callers=tuple((unit, roots) for unit, roots in CALLERS.items()
                             if unit != "libavformat/flacenc"),
    native_patches=PATCHES[1:],
)
