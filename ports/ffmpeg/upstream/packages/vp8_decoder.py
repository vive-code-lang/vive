from vp8.decoder.build import library

from . import Package

package = Package('vp8-decoder', 'vp8/decoder/ffmpeg.patch', 'libavcodec/vp8_vive',
                  ('vp8_live_slots', 'vp8_free_slot', 'vp8_picture_plane'), library, ('--enable-decoder=vp8_vive', '--enable-demuxer=ivf'),
                  additional_components=(("decoders", "vp8_vive"),))
