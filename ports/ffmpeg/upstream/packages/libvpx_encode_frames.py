from libvpx.encode_frames.build import ROOTS, library
from . import Package

CALLER = "libavcodec/libvpxenc"
package = Package("libvpx-encode-frames", "libvpx/encode_frames/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-encoder=libvpx_vp8,libvpx_vp9",),
                  caller_conditions=((CALLER, "CONFIG_LIBVPX_VP8_ENCODER"), (CALLER, "CONFIG_LIBVPX_VP9_ENCODER")),
                  native_pkgconfig=(("--enable-libvpx", "vpx"),))
