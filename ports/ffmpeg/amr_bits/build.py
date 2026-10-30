"""Build checked field and pitch reconstruction for the upstream AMR audio decoders."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

UNPACK = ('amr_unpack',)
NB_PITCH = ('amrnb_pitch',)
NB_PULSES = ('amrnb_sparse_low',)
ACELP_TRACKS = ('acelp_five_tracks',)
WB_PITCH = ('amrwb_pitch',)
FLAGS = ['--enable-demuxer=amr,amrnb,amrwb', '--enable-parser=amr',
         '--enable-decoder=amrnb,amrwb', '--enable-protocol=file,pipe']
PCM_OUTPUTS = ['--enable-muxer=pcm_s16le,pcm_f32le', '--enable-encoder=pcm_f32le',
               '--enable-filter=aresample,aformat']


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                {'reorder.vive': UNPACK, 'pitch.vive': WB_PITCH,
                                 'narrowband_pitch.vive': NB_PITCH, 'narrowband_pulses.vive': NB_PULSES,
                                 'acelp_pulses.vive': ACELP_TRACKS},
                                'vive_amr_bits.h', 'VIVE_AMR_BITS_LOCAL',
                                extra_headers=(HERE / 'amr_bits_map.h',))


if __name__ == '__main__':
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, [*FLAGS, *PCM_OUTPUTS], library, version3=False)
