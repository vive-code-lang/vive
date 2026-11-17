"""Build the registered audio and video buffer-permission filters."""
from pathlib import Path

from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
NAMES = ("permissions_init", "permissions_frame")
FILTERS = "--enable-filter=aperms,perms"
COMPONENTS = (FILTERS, "--enable-filter=asetnsamples,asendcmd,sendcmd,aformat,volume,aresample",
              "--enable-demuxer=pcm_s16le,rawvideo,wav", "--enable-decoder=pcm_s16le,rawvideo",
              "--enable-encoder=pcm_s16le,rawvideo", "--enable-muxer=pcm_s16le,rawvideo,framecrc,md5",
              "--enable-protocol=md5")


def library(out, native, cc, runtime, flags=()):
    source = HERE / "permissions.vive"
    return filter_library(HERE, out, native, cc, runtime, [(source, NAMES, (source,))],
                          ("frame_permissions.h", "frame_permissions_adapter.h"), flags)


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
