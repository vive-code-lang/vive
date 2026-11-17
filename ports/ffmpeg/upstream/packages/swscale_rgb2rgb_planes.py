"""Register libswscale chroma byte-plane packing and 2x interpolation."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/rgb2rgb/planes"
DISJOINT = ("sws_interleave_bytes", "sws_deinterleave_bytes")
ORDERED = ("sws_lane_join", "sws_lane_split")
ROOTS = (*DISJOINT, *ORDERED, "sws_planar2x")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_rgb_planes.h"
    for name in (header, "swscale_rgb_planes_adapter.h"):
        copyfile(DIRECTORY / name, out / name)
    copyfile(DIRECTORY / "split_view.h", out / "swscale_rgb_split_view.h")
    copyfile(DIRECTORY.parents[2] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(DIRECTORY.parents[1] / "avframe_span.h", out / "swscale_avframe_span.h")
    copyfile(DIRECTORY.parents[2] / "avutil/overlap_view.h", out / "overlap_view.h")
    lanes = DIRECTORY / "lanes.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_swscale_rgb_planes.a",
                           [(DIRECTORY / "planes.vive", DISJOINT, ()), (lanes, ORDERED, ()),
                            (DIRECTORY / "upsample.vive", ("sws_planar2x",), ())],
                           procedures={"sws_planar2x": "sws_double_plane"}, asm_modules={lanes: (lanes,)})


package = Package("swscale-rgb-planes", "swscale/rgb2rgb/planes/ffmpeg.patch",
                  "libswscale/rgb2rgb", ROOTS, library, ("--enable-filter=scale,format",))
