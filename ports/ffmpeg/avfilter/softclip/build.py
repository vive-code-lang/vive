"""Build the registered soft clipper, oversampling filters and transfer curves."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"config":("sc_config","sc_free"),"plane":("sc_plane",),"frame":("sc_frame","sc_slice")}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=asoftclip"
PCM = "pcm_f32le,pcm_f64le,pcm_s16le"
OPTIONS = (FILTERS,"--enable-filter=aformat,aresample,asetnsamples,asetpts,asendcmd,asplit,anull,anullsink",
           "--enable-demuxer="+PCM,"--enable-decoder="+PCM,"--enable-encoder="+PCM+",rawvideo",
           "--enable-muxer="+PCM+",framecrc,null")


def build_library(out,core,native,cc,flags,local):
    floats = (core / "std/ambient_f32.vive",core / "std/ambient_f64.vive")
    groups = []
    for name,roots in GROUPS.items():
        source = HERE / (name+".vive")
        modules = (HERE / "curves.vive",) if name=="plane" else ()
        groups.append((source,roots,(source,*modules,*floats)))
    return filter_library(HERE,out,native,cc,core/"runtime",groups,("softclip.h","adapter.h"),
                          ("-fno-math-errno","-fno-signed-zeros",*flags))


def library(out,native,cc,runtime):
    return build_library(out,runtime.parent,native,cc,(),False)


if __name__=="__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,OPTIONS,build_library,version3=False,programs=("ffmpeg",))
