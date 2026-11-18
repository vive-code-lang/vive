from vp9.storage.build import ROOTS, library
from . import Package

package = Package('vp9-storage', 'vp9/storage/ffmpeg.patch', 'libavcodec/vp9',
                  tuple(root for root in ROOTS if root != 'vp9_inherit_frames'), library,
                  ('--enable-decoder=vp9', '--enable-demuxer=ivf,matroska'),
                  configured_roots=(('HAVE_THREADS', 'vp9_inherit_frames'),))
