"""Build checked field and pitch reconstruction for the upstream AMR audio decoders."""
from itertools import chain
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

UNPACK = ('amr_unpack',)
NB_MODULES = {'narrowband_pitch.vive': ('amrnb_pitch',),
              'narrowband_pulses.vive': ('amrnb_sparse_low',),
              'acelp_pulses.vive': ('acelp_five_tracks', 'amrnb_eight_pulses'),
              'narrowband_gains.vive': ('amrnb_gains',)}
NB_ROOTS = UNPACK + tuple(chain.from_iterable(NB_MODULES.values()))
WB_PITCH = ('amrwb_pitch',)
FLAGS = ['--enable-demuxer=amr,amrnb,amrwb', '--enable-parser=amr',
         '--enable-decoder=amrnb,amrwb', '--enable-protocol=file,pipe']
PCM_OUTPUTS = ['--enable-muxer=pcm_s16le,pcm_f32le', '--enable-encoder=pcm_f32le',
               '--enable-filter=aresample,aformat']


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                {'reorder.vive': UNPACK, 'pitch.vive': WB_PITCH, **NB_MODULES},
                                'vive_amr_bits.h', 'VIVE_AMR_BITS_LOCAL',
                                extra_headers=(HERE / 'amr_bits_map.h',))


if __name__ == '__main__':
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, [*FLAGS, *PCM_OUTPUTS], library, version3=False)
