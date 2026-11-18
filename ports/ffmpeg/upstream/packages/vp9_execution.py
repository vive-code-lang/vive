from vp9.execution.build import ROOTS, library
from . import Package

THREADED = ('vp9_tile_packets', 'vp9_slice_column', 'vp9_filter_worker')
package = Package('vp9-execution', 'vp9/execution/ffmpeg.patch', 'libavcodec/vp9',
                  tuple(root for root in ROOTS if root not in THREADED), library,
                  ('--enable-decoder=vp9', '--enable-demuxer=ivf,matroska'),
                  configured_roots=tuple(('HAVE_THREADS', root) for root in THREADED))
