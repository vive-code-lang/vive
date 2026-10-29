"""Build FFmpeg's registered checked QuickTime 8BPS decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {'decode.vive': ('eightbps_layout', 'eightbps_plane', 'eightbps_owned_plane', 'eightbps_palette', 'eightbps_frame')}
FLAGS = ['--enable-demuxer=mov', '--enable-decoder=eightbps,pcm_s16le,pcm_s16be,pcm_u8',
         '--enable-encoder=pcm_s16le,rawvideo', '--enable-muxer=framecrc,rawvideo',
         '--enable-filter=aresample,scale,format']

def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, 'eightbps.h', 'VIVE_EIGHTBPS_LOCAL')

if __name__ == '__main__':
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit='8bps', groups=ROOTS, version3=False)
