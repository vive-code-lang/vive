"""Build the checked video data scope and its shared pixel readers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {
    "pixels": ("datascope_samples", "datascope_reverse", "oscilloscope_store"),
    "oscilloscope": ("oscilloscope_geometry", "oscilloscope_capacity", "oscilloscope_frame"),
    "pixscope": ("pixscope_region", "pixscope_frame"),
    "data": ("datascope_pick", "datascope_flip", "datascope_text", "datascope_layout", "datascope_slice"),
}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTER = "--enable-filter=datascope,pixscope,oscilloscope"
OPTIONS = (FILTER, "--enable-demuxer=rawvideo", "--enable-decoder=rawvideo", "--enable-muxer=rawvideo,framecrc",
           "--enable-filter=sendcmd,vflip")


def build_library(out, core, native, cc, flags, local):
    groups = [(HERE / f"{name}.vive", roots, (HERE / f"{name}.vive",)) for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("video_datascope.h", "common.h", "data_adapter.h", "pix_adapter.h", "osc_adapter.h"), flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, feature="video-datascope",
                           version3=False, programs=("ffmpeg",))
