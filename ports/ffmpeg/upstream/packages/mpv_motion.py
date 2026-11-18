"""Register shared MPEG video motion geometry, partitioning and overlap compensation."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/motion"
PREDICT = ("mpv_motion_parts", "mpv_motion_geometry", "mpv_eight_pel", "mpv_eight_tiles", "mpv_chroma_four", "mpv_prefetch")
OVERLAP = ("mpv_obmc_blend", "mpv_obmc_cache")
REDUCED = ("mpv_low_geometry", "mpv_low_tiles")
CHROMA = ("mpv_chroma_samples", "mpv_chroma_overlapping")
CHROMA_MODULE = HERE.parents[1] / "h264_mc_chroma"
LIBRARY = NativeLibrary(HERE, "vive_mpv_motion.h", "mpv_motion_adapter.h", "VIVE_MPV_MOTION_LOCAL",
                        "libvive_mpv_motion.a", ((HERE / "partitions.vive", PREDICT, ()), (HERE / "overlap.vive", OVERLAP, ()),
                                                  (HERE / "reduced.vive", REDUCED, ()),
                                                  (CHROMA_MODULE / "chroma.vive", CHROMA, ())),
                        procedures=dict(zip(CHROMA, ("h264_mc_chroma", "h264_mc_chroma_shared"))),
                        host_headers=("mpv_lowres_adapter.h",))


def library(out, compiler, cc, runtime, *, local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(CHROMA_MODULE / "h264_mc_chroma_adapter.h", out / "mpv_chroma_sampler.h")
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-motion", "mpegvideo/motion/ffmpeg.patch", "libavcodec/mpegvideo_motion", PREDICT + OVERLAP,
                  library, ("--enable-decoder=mpeg1video,mpeg2video,h261,h263,mpeg4,wmv2", "--enable-parser=mpegvideo,mpeg4video,h263"),
                  additional_callers=(("libavcodec/mpegvideo_dec", ("mpv_motion_parts",) + REDUCED + CHROMA),))
