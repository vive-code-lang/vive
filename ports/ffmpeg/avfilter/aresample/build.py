"""Build registered audio resampling, format negotiation and stream draining."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
CONFIG = ("ars_open","ars_close","ars_formats","ars_config")
ROOTS = (*CONFIG,"ars_activate")
FILTERS = "--enable-filter=aresample"
PCM = "pcm_f32le,pcm_f64le,pcm_s16le,pcm_s32le,pcm_u8"
OPTIONS = (FILTERS,"--enable-filter=aformat,asetnsamples,asetpts,asettb,anull,asplit,anullsink",
           "--enable-demuxer="+PCM,"--enable-decoder="+PCM,"--enable-encoder="+PCM+",rawvideo",
           "--enable-muxer="+PCM+",framecrc,null")


def build_library(out, core, native, cc, flags, local):
    conf, frame = HERE / "config.vive", HERE / "frame.vive"
    native_int = core / "std/native/float_to_int.vive"
    return filter_library(HERE,out,native,cc,core / "runtime",
                          ((conf,CONFIG,(conf,)),(frame,("ars_activate",),(frame,native_int))),
                          ("aresample.h","adapter.h"),flags,asm_modules={frame:(native_int,)})


def library(out,native,cc,runtime):
    return build_library(out,runtime.parent,native,cc,(),False)


if __name__=="__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,OPTIONS,build_library,version3=False,programs=("ffmpeg",))
