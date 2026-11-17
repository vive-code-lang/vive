"""Build the registered FFmpeg audio and video frame metadata filters."""
from pathlib import Path

from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
NAMES = ("metadata_init", "metadata_frame", "metadata_text")
FLAGS = "--enable-filter=metadata,ametadata"
COMPONENTS = (FLAGS, "--enable-filter=asetnsamples,aformat,aresample,anull,null,format",
              "--enable-demuxer=pcm_s16le,rawvideo", "--enable-decoder=pcm_s16le,rawvideo",
              "--enable-encoder=pcm_s16le,rawvideo", "--enable-muxer=pcm_s16le,rawvideo,framecrc,null")


def library(out, native, cc, runtime, flags=()):
    source = HERE / "metadata.vive"
    convert = runtime.parent / "std/native/float_to_int.vive"
    return filter_library(HERE, out, native, cc, runtime, [(source, NAMES, (source, convert))],
                          ("frame_metadata.h", "frame_metadata_adapter.h"), flags,
                          asm_modules={source: (convert,)})


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
