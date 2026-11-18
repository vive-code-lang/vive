"""Build FFmpeg's checked frame encoder workers and ordered packet ring."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"queue.vive": ("encoder_worker", "encoder_submit"), "lifetime.vive": ("encoder_pool_init", "encoder_pool_free")}
FLAGS = ("--enable-encoder=mjpeg,huffyuv,ffvhuff,png", "--enable-decoder=rawvideo,mjpeg,huffyuv,ffvhuff,png",
         "--enable-demuxer=rawvideo,avi,image2,image_png_pipe", "--enable-muxer=framecrc,rawvideo,avi,nut,image2pipe",
         "--enable-zlib")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "vive_encoder_threads.h", "VIVE_ENCODER_THREADS_LOCAL")


if __name__ == "__main__":
    args=annexb_build.options(HERE,__doc__)
    annexb_build.registered(args,HERE,FLAGS,library,unit="frame_thread_encoder",groups=ROOTS,version3=False)
