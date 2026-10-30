"""Build the registered AMR parser's checked frame and bitrate decisions."""
import sys
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from amr.build import FLAGS
from bsf import annexb_build

ENTRIES = ('amr_frame_plan', 'amr_running_rate')
GROUPS = {'parser.vive': ENTRIES}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                GROUPS, 'vive_amr_parser.h', 'VIVE_AMR_PARSER_LOCAL')


if __name__ == '__main__':
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit='amr_parser',
                            groups=GROUPS, version3=False)
    subprocess.run(['make', '-f', 'Makefile', '-f', HERE / 'client.mk', 'amr-parser-client'],
                   cwd=opts.out.resolve() / opts.mode, check=True)
