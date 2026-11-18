"""Use checked storage, scheduling and reconstruction in FFmpeg's VP8 decoder."""
from vp8.native_picture.build import ROOTS, library

from . import Package


THREAD_CONTEXT = "vp8_native_thread_context"
package = Package(
    "vp8-native-picture", "vp8/native_picture/ffmpeg.patch", "libavcodec/vp8",
    tuple(name for name in ROOTS if name != THREAD_CONTEXT), library,
    ("--enable-decoder=vp8,vp7", "--enable-demuxer=ivf,matroska,avi"),
    configured_roots=(("HAVE_THREADS", THREAD_CONTEXT),),
)
