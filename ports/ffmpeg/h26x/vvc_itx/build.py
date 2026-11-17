"""Build the VVC primary and secondary inverse transforms and residual DSP."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bsf import annexb_build

LINES=("vvc_inverse_line","vvc_lfnst")
PIXELS=("vvc_add_residual","vvc_color_transform","vvc_bdpcm","vvc_joint_residual","vvc_joint_inplace")
GROUPS={"inverse.vive":LINES+PIXELS}
FLAGS=("--enable-decoder=vvc","--enable-parser=vvc","--enable-demuxer=vvc,mov,matroska",
       "--enable-muxer=framecrc,framemd5")


def library(out,core,native,cc,cflags=(),local_exports=False):
    return annexb_build.library(HERE,out,core,native,cc,cflags,local_exports,GROUPS,
        "vvc_itx.h","VIVE_VVC_ITX_LOCAL",extra_headers=(HERE/"lines.h",))


if __name__=="__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,FLAGS,library,version3=False)
