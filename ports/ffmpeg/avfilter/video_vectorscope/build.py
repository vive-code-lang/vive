"""Build the checked FFmpeg video vectorscope."""
from pathlib import Path
from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {
    "flow": ("vectorscope_formats", "vectorscope_config", "vectorscope_frame"),
    "project": ("vectorscope_fill", "vectorscope_project", "vectorscope_finish"),
    "envelope": ("vectorscope_envelope",),
    "graticule": ("vectorscope_graticule",),
}
ROOTS = tuple(root for group in GROUPS.values() for root in group)
FILTER = "--enable-filter=vectorscope"
OPTIONS = (FILTER, "--enable-demuxer=image2,rawvideo", "--enable-decoder=pgmyuv,rawvideo",
           "--enable-muxer=rawvideo,framecrc", "--enable-filter=sendcmd,vflip")


def build_library(out, core, native, cc, flags, local):
    groups = [(HERE / f"{name}.vive", roots, (HERE / f"{name}.vive",)) for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups, ("video_vectorscope.h", "adapter.h"), flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, feature="video-vectorscope",
                           version3=False, programs=("ffmpeg",))
