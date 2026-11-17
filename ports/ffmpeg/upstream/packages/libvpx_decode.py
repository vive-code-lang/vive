from libvpx.decode.build import ROOTS, library
from . import Package

CALLER = 'libavcodec/libvpxdec'
package = Package('libvpx-decode', 'libvpx/decode/ffmpeg.patch', CALLER, ROOTS, library,
                  ('--enable-decoder=libvpx_vp8,libvpx_vp9',),
                  caller_conditions=tuple((CALLER, config) for config in ('CONFIG_LIBVPX_VP8_DECODER', 'CONFIG_LIBVPX_VP9_DECODER')),
                  native_pkgconfig=(('--enable-libvpx', 'vpx'),))
