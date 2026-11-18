"""Register shared MPEG-video prediction, transform layout and callback selection."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/reconstruct"
ROOTS = ("mpv_mark_mb", "mpv_prediction", "mpv_residual")
LIBRARY = NativeLibrary(HERE, "vive_mpv_reconstruct.h", "mpv_reconstruct_adapter.h", "VIVE_MPV_RECONSTRUCT_LOCAL",
                        "libvive_mpv_reconstruct.a", ((HERE / "blocks.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-reconstruct", "mpegvideo/reconstruct/ffmpeg.patch", "libavcodec/mpegvideo_dec", ROOTS,
                  library, ("--enable-decoder=mpeg1video,mpeg2video,h261,h263,mpeg4,wmv2",
                            "--enable-parser=mpegvideo,mpeg4video,h263", "--enable-demuxer=mpegvideo,h263,m4v"))
