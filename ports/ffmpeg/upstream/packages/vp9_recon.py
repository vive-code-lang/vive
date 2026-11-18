from vp9.recon.build import ROOTS, library
from . import Package

package = Package('vp9-recon', 'vp9/recon/ffmpeg.patch', 'libavcodec/vp9recon', ROOTS, library,
                  ('--enable-decoder=vp9', '--enable-demuxer=ivf,matroska'))
