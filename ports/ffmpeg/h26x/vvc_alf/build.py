"""Build the VVC adaptive loop filter DSP callbacks."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"pixels.vive": ("vvc_alf_pixels","vvc_alf_cross"),
         "classify.vive": ("vvc_alf_classify","vvc_alf_coeff")}
FLAGS=("--enable-decoder=vvc","--enable-parser=vvc","--enable-demuxer=vvc,mov",
       "--enable-muxer=framecrc,framemd5")


def library(out,core,native,cc,cflags=(),local_exports=False):
    return annexb_build.library(HERE,out,core,native,cc,cflags,local_exports,ROOTS,
                                "vvc_alf.h","VIVE_VVC_ALF_LOCAL",
                                extra_headers=(HERE / "vvc_alf_platform.h",))


if __name__=="__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,FLAGS,library,unit="vvc/dsp",groups=ROOTS,version3=False)
