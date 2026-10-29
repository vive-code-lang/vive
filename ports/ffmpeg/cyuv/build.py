"""Build the original Creative YUV and Auravision v1 decoder callbacks."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from bsf import annexb_build

GROUPS={"cyuv.vive":("cyuv_width","cyuv_layout","cyuv_plane","cyuv_disjoint","cyuv_row")}
FLAGS=["--enable-decoder=aura,cyuv","--enable-demuxer=avi","--enable-muxer=framecrc,rawvideo"]


def library(out,core,native,cc,cflags=(),local_exports=False):
    return annexb_build.library(HERE,out,core,native,cc,cflags,local_exports,GROUPS,"cyuv_vive.h","VIVE_CYUV_LOCAL")


if __name__=="__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,FLAGS,library,unit="cyuv",groups=GROUPS,version3=False)
