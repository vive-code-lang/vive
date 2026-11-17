"""Build VVC luma mapping and chroma scaling in the FFmpeg decoder."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bsf import annexb_build

ROOTS={"mapping.vive":("vvc_lmcs_tables","vvc_lmcs_luma","vvc_lmcs_chroma","vvc_lmcs_filter_ctu")}
FLAGS=("--enable-decoder=vvc","--enable-parser=vvc","--enable-demuxer=vvc,mov",
       "--enable-muxer=framecrc,framemd5")


def library(out,core,native,cc,cflags=(),local_exports=False):
    return annexb_build.library(HERE,out,core,native,cc,cflags,local_exports,ROOTS,
                                "vvc_lmcs.h","VIVE_VVC_LMCS_LOCAL")


if __name__=="__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,FLAGS,library,version3=False)
