"""Build the checked AMR probe, stream description and mux header for FFmpeg."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ENTRIES = ('amr_probe', 'amrnb_probe', 'amrwb_probe', 'amr_header', 'amr_stream_info',
           'amr_write_magic')
FLAGS = ['--enable-demuxer=amr,amrnb,amrwb', '--enable-muxer=amr', '--enable-parser=amr',
         '--enable-decoder=amrnb,amrwb', '--enable-protocol=file,pipe']


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                {'format.vive': ENTRIES}, 'vive_amr.h', 'VIVE_AMR_LOCAL')


if __name__ == '__main__':
    opts = annexb_build.options(HERE, __doc__)
    # The standalone comparison feeds a PCM stream to the AMR muxer.
    annexb_build.registered(opts, HERE, [*FLAGS, '--enable-demuxer=pcm_s16le'], library, version3=False)
