"""Build the registered dynamic equalizer and its two sample precisions."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"frame": ("de_formats","de_config","de_close","de_frame","de_slice"),
          "config": ("de_prepare",), "samples": ("de_plane",)}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=adynamicequalizer"
PCM = "pcm_f32le,pcm_f64le,pcm_s16le"
OPTIONS = (FILTERS,"--enable-filter=aformat,aresample,asetnsamples,asetpts,asettb,asendcmd,asplit,anull,anullsink",
           "--enable-demuxer="+PCM,"--enable-decoder="+PCM,"--enable-encoder="+PCM+",rawvideo",
           "--enable-muxer="+PCM+",framecrc,null")


def build_library(out,core,native,cc,flags,local):
    floats = (core/"std/ambient_f32.vive",core/"std/ambient_f64.vive")
    groups = []
    for name,roots in GROUPS.items():
        file = HERE/(name+".vive")
        stages = (HERE/"detector.vive",) if name=="samples" else ()
        groups.append((file,roots,(file,*stages,*floats)))
    return filter_library(HERE,out,native,cc,core/"runtime",groups,("dynamic_equalizer.h","adapter.h"),
                          ("-fno-math-errno","-fno-signed-zeros",*flags))


def library(out,native,cc,runtime):
    return build_library(out,runtime.parent,native,cc,(),False)


if __name__=="__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,OPTIONS,build_library,version3=False,programs=("ffmpeg",))
