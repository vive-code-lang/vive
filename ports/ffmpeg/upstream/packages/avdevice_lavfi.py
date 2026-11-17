from avdevice.lavfi.build import MODULES, library
from . import Package

package = Package(
    feature="lavfi", patch="avdevice/lavfi/ffmpeg.patch", caller="libavdevice/lavfi",
    roots=tuple(root for roots in MODULES.values() for root in roots), library=library,
    native_options=("--enable-indev=lavfi", "--enable-filter=anullsrc,sine,color,testsrc,asetpts,setpts,"
                    "trim,atrim,metadata,ametadata,format,aformat,aresample,scale",
                    "--enable-decoder=wrapped_avframe,pcm_s16le,pcm_u8", "--enable-encoder=rawvideo,pcm_s16le",
                    "--enable-muxer=framecrc,pcm_s16le"),
)
