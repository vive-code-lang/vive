"""Build the registered multi-band audio crossover and its checked filter bank."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {
    "options":("cx_init","cx_formats"),
    "frame":("cx_setup","cx_activate","cx_slice","cx_close"),
    "coefficients":("cx_storage","cx_coefficients"),
    "sections":("cx_channel","cx_gain","cx_cascade"),
}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=acrossover"
PCM = "pcm_f32le,pcm_f64le,pcm_s16le"
OPTIONS = (FILTERS,"--enable-filter=aformat,aresample,asetnsamples,asetpts,asettb,atrim,anull,anullsink",
           "--enable-demuxer="+PCM,"--enable-decoder="+PCM,"--enable-encoder="+PCM+",rawvideo",
           "--enable-muxer="+PCM+",framecrc,null")


def build_library(out,core,native,cc,flags,local):
    floats = (core/"std/ambient_f32.vive",core/"std/ambient_f64.vive")
    groups = []
    for name,roots in GROUPS.items():
        file = HERE/(name+".vive")
        stages = (HERE/"coefficients.vive",HERE.parent/"biquads/sections.vive") if name=="sections" else ()
        groups.append((file,roots,(file,*stages,*floats)))
    return filter_library(HERE,out,native,cc,core/"runtime",groups,("crossover.h","numeric_adapter.h","adapter.h"),
                          ("-fno-math-errno","-fno-signed-zeros",*flags))


def library(out,native,cc,runtime):
    return build_library(out,runtime.parent,native,cc,(),False)


if __name__=="__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,OPTIONS,build_library,version3=False,programs=("ffmpeg",))
