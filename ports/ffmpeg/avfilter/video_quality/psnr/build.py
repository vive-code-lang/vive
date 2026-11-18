"""Build FFmpeg's PSNR filter and its squared-error DSP from checked Surface."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
DSP_ROOTS = ("psnr_line_bytes", "psnr_sse8", "psnr_sse16")
FRAME_ROOTS = ("psnr_open", "psnr_reference", "psnr_output_link", "psnr_slice", "psnr_event", "psnr_close")
FILTER_ROOTS = ("psnr_tile", "psnr_geometry", *FRAME_ROOTS)
FILTER = "--enable-filter=psnr"
OPTIONS = (FILTER, "--enable-filter=testsrc2,split,avgblur,format,metadata,scale,setpts,setparams,select",
           "--enable-demuxer=rawvideo", "--enable-decoder=rawvideo", "--enable-encoder=rawvideo,wrapped_avframe",
           "--enable-indev=lavfi", "--enable-avdevice", "--enable-muxer=framecrc,rawvideo,null")


def library(out, native, cc, runtime, flags=()):
    include = out / "vive_video_psnr"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("psnr.h", "adapter.h", "dsp_adapter.h", "packed_adapter.h"):
        shutil.copyfile(HERE / name, include / name)
    pixels, measure, frame, report = (HERE / (n+".vive") for n in ("pixels", "measure", "frame", "report"))
    groups = ((pixels, (*DSP_ROOTS, "psnr_packed16", "psnr_tile"), (pixels,)),
              (measure, ("psnr_geometry",), (measure,)),
              (frame, FRAME_ROOTS, (frame, measure, report)))
    return archive_exports(out, native, runtime, cc, "vive_video_psnr/psnr.h", "libvive_video_psnr.a",
                           groups, ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags))


if __name__ == "__main__":
    def build_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, feature="video-psnr", version3=False,
                           programs=("ffmpeg",))
