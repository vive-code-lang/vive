"""Build the registered SSIM video filter against checked Surface workers."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "plane": ("video_ssim_plane",),
    "filter": ("video_ssim_init", "video_ssim_config", "video_ssim_output", "video_ssim_job",
               "video_ssim_scores", "video_ssim_event", "video_ssim_release"),
}
OPTIONS = ("--enable-filter=ssim,testsrc2,format,split,avgblur,metadata,scale,setpts",
           "--enable-demuxer=rawvideo", "--enable-decoder=rawvideo,wrapped_avframe",
           "--enable-muxer=null,framecrc,rawvideo", "--enable-encoder=wrapped_avframe,rawvideo")


def build_library(out, core, native, cc, flags, local):
    include = out / "video_ssim"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("adapter.h", "video_ssim.h"):
        shutil.copyfile(HERE / name, include / name)
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"),)) for name, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "video_ssim/video_ssim.h",
                           "libvive_video_ssim.a", groups, ("-O3", "-fno-math-errno", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False,
                            feature="video-ssim", programs=("ffmpeg",))
