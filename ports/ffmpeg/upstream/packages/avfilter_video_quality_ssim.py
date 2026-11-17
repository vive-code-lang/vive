from avfilter.video_quality.ssim.build import ROOTS, library
from . import Package, roots

package = Package(
    feature="video-ssim", patch="avfilter/video_quality/ssim/ffmpeg.patch",
    caller="libavfilter/vf_ssim", roots=roots(ROOTS), library=library,
    native_options=("--enable-filter=ssim",),
)
